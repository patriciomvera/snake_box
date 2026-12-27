import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s40741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549853) (lf 1098987168514834502) (lf 57349)) (node (lf 51129237069845) (lf 1134996726765027356) (lf 51129237069845) (lf 51129237069845)) (node (lf 136902151184537) (lf 7822257256844736544822) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990851) (lf 990907373118521426) (lf 1990851) (lf 1990851))) (node (node (lf 9740061023700435124228) (lf 3440913) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953329809) (lf 14362632278) (lf 12953329809) (lf 12953329809)) (node (lf 1468229559387799623) (lf 122606687084582) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7449960491) (lf 81373255860236) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301723147) (lf 3522881) (lf 5301723147) (lf 5301723147)) (node (lf 127555698237576) (lf 95667712540696) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033618231379) (lf 860288693830090772) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242064) (lf 891803990382395428) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10268876933) (lf 3178869) (lf 10268876933) (lf 10268876933)) (node (lf 133602945163411) (lf 7822239234749645635624) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398212635) (lf 11945893938) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 1044926379995037734) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 2105583) (lf 1335431) (lf 1335431)) (node (lf 121506840682645) (lf 1134999476013858856) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001260109979) (lf 105565599039546) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443613413) (lf 630578717038575624) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3391773) (lf 1138699) (lf 1138699)) (node (lf 10773348923200854310916) (lf 9150269686876188377104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 9127583752) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 93467883945996) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 44531361882121) (lf 3342667) (lf 44531361882121) (lf 44531361882121)) (node (lf 6862972516324592599178) (lf 117657945423896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 93464864047140) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896947) (lf 14764703780) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 8855364989270316662824) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 14764703807) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 101167015591986) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483200005) (lf 8658067521) (lf 2483200005) (lf 2483200005)) (node (lf 188431) (lf 11677319203) (lf 188431) (lf 188431)) (node (lf 16980123805) (lf 117660629778496) (lf 16980123805) (lf 16980123805)) (node (lf 16577781927) (lf 1098953083654012936) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3162407) (lf 13624500363) (lf 13624500363)) (node (lf 100617059360903) (lf 102264245534736) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722061) (lf 1062954524547579912) (lf 14832722061) (lf 14832722061)) (node (lf 139104396091565) (lf 9002956940865608237068) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 130303739125901) (lf 95667980976156) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916693) (lf 120952655151140) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867093) (lf 945866977925742628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893333) (lf 878297594512916496) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1004411580500721714) (lf 14832853149) (lf 14832853149)) (node (lf 16980599003) (lf 134152767569976) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 1826967) (lf 927847087293972544) (lf 1826967) (lf 1826967)) (node (lf 1441222253865320504) (lf 131955623329876) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 136904835915945) (lf 115457848393736) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10537246859) (lf 3326259) (lf 10537246859) (lf 10537246859)) (node (lf 31338833158153) (lf 9150287705672744402968) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644899552838074382) (lf 122604942393356) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 120956211920916) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 3178857) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959233624260750) (lf 6420241649148895789096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650887) (lf 1004418176765280294) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461525) (lf 6567806593440074252326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 837759151089598488) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 9150566939844758159404) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 1004418178912763974) (lf 876647) (lf 876647)) (node (lf 14020102025499227553884) (lf 127557442535506) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 90119) (lf 1056887) (lf 1098989367538090058) (lf 90119)) (node (lf 10478164982626875818004) (lf 837761900606865448) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 67623924949035) (lf 9150449851752004452406) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 1098993765584617535) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3424531) (lf 9731907719) (lf 9731907719)) (node (lf 319523) (lf 16107044899) (lf 319523) (lf 319523)) (node (lf 14430101703) (lf 120959097626716) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 765688905285795852) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 3227973) (lf 9731956875) (lf 9731956875)) (node (lf 32438613270539) (lf 9150404799263056248856) (lf 32438613270539) (lf 32438613270539)) (node (lf 12470512453668838203410) (lf 122605479264276) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 141303419347177) (lf 1062940778772611108) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408773) (lf 3342709) (lf 14295408773) (lf 14295408773)) (node (lf 16443187379) (lf 9297978760649094119464) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357895706) (lf 12819300408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 97867943788586) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597579) (lf 2056431) (lf 1597579) (lf 1597579)) (node (lf 10537312397) (lf 864785697394393132) (lf 10537312397) (lf 10537312397)) (node (lf 12953542813) (lf 117660227125306) (lf 12953542813) (lf 12953542813)) (node (lf 7986815079) (lf 666607514057605128) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3522845) (lf 2885804043) (lf 2885804043)) (node (lf 30239321546759) (lf 85771570872336) (lf 30239321546759) (lf 30239321546759)) (node (lf 1486246156383641610) (lf 860288693024784392) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 13429734148749317144620) (lf 9002776796880513089548) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389081661512728584) (lf 3244369) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8633913991695749628042) (lf 138548666662936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 778276) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 828760191729549348) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 3359103) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 8855392010868080934952) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 15570108479) (lf 1810525) (lf 1810525)) (node (lf 17249018089) (lf 115460666966066) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 10000343173) (lf 17249050873) (lf 10000343173) (lf 10000343173)) (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16979959965) (lf 138551351017536) (lf 16979959965) (lf 16979959965)) (node (lf 66527500754985) (lf 7453232278088559411208) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 24740152582155) (lf 3375405) (lf 24740152582155) (lf 24740152582155)) (node (lf 6715398561535624495238) (lf 113259361976336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14765605004) (lf 666609717040283660) (lf 14765605004) (lf 14765605004)) (node (lf 16980484269) (lf 990873288056274964) (lf 16980484269) (lf 16980484269))) (node (node (lf 82814444134824463330082835) (lf 3244381) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61026049777679) (lf 102265050841116) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 129757338239012) (lf 16443482325) (lf 16443482325)) (node (lf 13724918087124272316500) (lf 127550328799268) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520954912905) (lf 864780748316999696) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558569) (lf 7084387488397454164012) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 1044940128856637490) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 129755660517446) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 11208351879) (lf 11208351879)) (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 17248559289) (lf 9298276022413756923988) (lf 17248559289) (lf 17248559289)) (node (lf 16712016101) (lf 134149546344456) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293082253) (lf 3522871) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940896786378440740) (lf 7084306412609045069848) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 131405532684431) (lf 1044912086343999500) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 7748461254658811691028) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 3342697) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11289668611578869858322) (lf 7600833269868454576168) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1761493) (lf 1099000915765919782) (lf 1761493) (lf 1761493)) (node (lf 2023543) (lf 101166210285606) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 1116999920173121560) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 9298276000423524368428) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 1099000917913403462) (lf 1892581) (lf 1892581)) (node (lf 139105067245789) (lf 129757136912476) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 9518673074317735018500) (lf 1007727) (lf 1098993765584617552) (lf 9518673074317735018500)) (node (lf 86322065875085) (lf 954855490918711336) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550824107) (lf 9150539923744552026166) (lf 12550824107) (lf 12550824107)) (node (lf 7852630117) (lf 1044956066809110620) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3293461) (lf 9731907717) (lf 9731907717)) (node (lf 1400995) (lf 16644595832) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 666607518017028104) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 891789696731217932) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3162439) (lf 11745222795) (lf 11745222795)) (node (lf 90068884478223274941366282) (lf 105563317338136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133604958691475) (lf 990873288258060308) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541484) (lf 990885382684229668) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677910023) (lf 3424633) (lf 1677910023) (lf 1677910023)) (node (lf 1515669) (lf 7822284270745919422504) (lf 1515669) (lf 1515669)) (node (lf 121510733439131) (lf 13556768842) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 11409162282) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1089541) (lf 2023647) (lf 1089541) (lf 1089541)) (node (lf 8117288054694580748428) (lf 11543085091) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2072763) (lf 131953878499386) (lf 2072763) (lf 2072763)) (node (lf 6912794663) (lf 747672307484622856) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3490079) (lf 9597722763) (lf 9597722763)) (node (lf 56628540137479) (lf 92368640737296) (lf 56628540137479) (lf 56628540137479)) (node (lf 15772278987) (lf 909832137216704520) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 111060070252556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 720655664502898824) (lf 3277139) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 59926403964941) (lf 6715371533333206204444) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 122607894986788) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 945857082320945188) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338296188949) (lf 3473791) (lf 31338296188949) (lf 31338296188949)) (node (lf 135802102669491) (lf 119858042454056) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 15839256684) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 134152364916786) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1006706695) (lf 17249018049) (lf 1006706695) (lf 1006706695)) (node (lf 1564833) (lf 13087719478) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 117661569302606) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 8707610875103090622472) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957921293) (lf 3408175) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 119856431841296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15839494284) (lf 1004393985764278284) (lf 15839494284) (lf 15839494284)) (node (lf 7584210991) (lf 7748380189865518874644) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 113260167282716) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 11140587558) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114419) (lf 1062964968028782628) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416393365) (lf 13087408144) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136297) (lf 8043645201829859950636) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1099000916571226162) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 129755928952906) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 13356032135) (lf 13356032135)) (node (lf 2214797329) (lf 13826023502) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 8707691939896383438856) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11610988677) (lf 3506491) (lf 11610988677) (lf 11610988677)) (node (lf 128105521160359) (lf 8855193843688383250456) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998018190) (lf 122605478903828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 8117513229723985657876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046451145187332) (lf 3211631) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12550856883) (lf 6715398561528040243240) (lf 12550856883) (lf 12550856883)) (node (lf 2040021) (lf 801734198536060970) (lf 2040021) (lf 2040021)) (node (lf 8121147447) (lf 115459861659686) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 819744752848519196) (lf 12550627475) (lf 12550627475)) (node (lf 12953526441) (lf 105564793733166) (lf 12953526441) (lf 12953526441)) (node (lf 1876131) (lf 1004423676739420234) (lf 1876131) (lf 1876131)) (node (lf 16980599005) (lf 134156257230956) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1335429) (lf 909407) (lf 9003002015344788996178) (lf 1335429)) (node (lf 121506572230797) (lf 13087604776) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856939) (lf 131953610063926) (lf 16845856939) (lf 16845856939)) (node (lf 7852564517) (lf 1062977062656868447) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268844169) (lf 3424537) (lf 10268844169) (lf 10268844169)) (node (lf 10773096719422698307588) (lf 6715299469142098378768) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630345) (lf 747672311309844488) (lf 1630345) (lf 1630345)) (node (lf 1941613) (lf 1062926485121433612) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3162443) (lf 13892968591) (lf 13892968591)) (node (lf 102816082649227) (lf 113259898847256) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 1062930883168428052) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986913395) (lf 13288128548) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 134152768077972) (lf 9150449844055423057960) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003407855819) (lf 1826896) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130805) (lf 129753781469226) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 73733) (lf 9445859000902036996286) (lf 73733) (lf 73733)) (node (lf 778273) (lf 1116987276527599660) (lf 778273) (lf 778273)) (node (lf 1581229) (lf 116561118134336) (lf 1581229) (lf 1581229)) (node (lf 15638257831) (lf 74772159692808) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3227941) (lf 11476787339) (lf 11476787339)) (node (lf 96218610196615) (lf 7084369458605781860368) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772246155) (lf 945830694914506760) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 127552744914956) (lf 15906726061) (lf 15906726061))) (node (node (lf 87970662154376) (lf 3408215) (lf 87970662154376) (lf 87970662154376)) (node (lf 1351139264859291660) (lf 6715389547731715719196) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7852433429) (lf 122609103093796) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 1098979471933243428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 734170311808974864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 9150666016837537234984) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853205) (lf 16375513183) (lf 14832853205) (lf 14832853205)) (node (lf 8255266875) (lf 115461069619256) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 1564827) (lf 12483584058) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 138552290541646) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860028456) (lf 101164197019656) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9887652997285959254020) (lf 3522863) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 57727112241189) (lf 6715317487938654404632) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806791) (lf 14966423564) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 108861583835156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 3342691) (lf 14161240211) (lf 14161240211)) (node (lf 855780147877691534) (lf 119857237147676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 1004403883113906214) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028069) (lf 1062977062656868388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416393353) (lf 756694357796782104) (lf 12416393353) (lf 12416393353)) (node (lf 66524816023577) (lf 113261241024556) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 1044940129259290680) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 15570108496) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 22541129293831) (lf 3293453) (lf 22541129293831) (lf 22541129293831)) (node (lf 10805813393) (lf 14227767331) (lf 10805813393) (lf 10805813393)) (node (lf 178127595274244) (lf 136355548954736) (lf 178127595274244) (lf 178127595274244)) (node (lf 1925227) (lf 9002956938666584981512) (lf 1925227) (lf 1925227))) (node (node (lf 1140973575) (lf 3408193) (lf 1140973575) (lf 1140973575)) (node (lf 127555698237606) (lf 7084324427007554584600) (lf 127555698237606) (lf 127555698237606)) (node (lf 184723389923344) (lf 9932890132) (lf 184723389923344) (lf 184723389923344)) (node (lf 70926084186193) (lf 9003056024455457079316) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108525670547) (lf 3457393) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308986035) (lf 9150368779262130241576) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 990885382885965866) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 134151559610406) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 927831143905607708) (lf 14698373275) (lf 14698373275)) (node (lf 16711622825) (lf 119858445107246) (lf 16711622825) (lf 16711622825)) (node (lf 1892515) (lf 1099000918181838922) (lf 1892515) (lf 1892515)) (node (lf 17249050861) (lf 8707809059874974351416) (lf 17249050861) (lf 17249050861)))))) (node (node (node (node (node (lf 90117) (lf 16980484317) (lf 8117513257211776352326) (lf 90117)) (node (lf 51129505521685) (lf 774711505823563816) (lf 51129505521685) (lf 51129505521685)) (node (lf 9150449853405433495704) (lf 102266795671606) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1990819) (lf 1044950569250971730) (lf 1990819) (lf 1990819))) (node (node (lf 9740061028098481635332) (lf 3457297) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 864779649611399312) (lf 14362894422) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1468220762757849094) (lf 1826879) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7181262891) (lf 7748299120674179547148) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239495) (lf 3547567) (lf 3154239495) (lf 3154239495)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 63227757764691) (lf 828743701672427540) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323209296) (lf 91264834125860) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312389) (lf 3195253) (lf 10537312389) (lf 10537312389)) (node (lf 8929061901273685835922) (lf 100066832859176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 12819251250) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 9002956955159259398182) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 2105567) (lf 1597575) (lf 1597575)) (node (lf 10805813389) (lf 819749701120606252) (lf 10805813389) (lf 10805813389)) (node (lf 9224227823600260169882) (lf 113262180548666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134156258181349) (lf 6124949611188743929864) (lf 134156258181349) (lf 134156258181349))) (node (node (lf 1006739467) (lf 3440925) (lf 1006739467) (lf 1006739467)) (node (lf 1368103) (lf 9297843639466133225488) (lf 1368103) (lf 1368103)) (node (lf 58829174300683) (lf 14966390792) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930605) (lf 6567806579146423091212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44532435656713) (lf 3490127) (lf 44532435656713) (lf 44532435656713)) (node (lf 8633913991695816810658) (lf 119856968712216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 122606955348004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 15570108452) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 30239992635415) (lf 9150512894450206359592) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 14765514844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 108863597101106) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 172037) (lf 8658034801) (lf 172037) (lf 172037)) (node (lf 778263) (lf 11678277678) (lf 778263) (lf 778263)) (node (lf 1417373) (lf 119859653066816) (lf 1417373) (lf 1417373)) (node (lf 15503777959) (lf 91268592222216) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127005875364007) (lf 7822284257551779889168) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463885) (lf 1062924286098661384) (lf 15906463885) (lf 15906463885)) (node (lf 16175177901) (lf 9932406804) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570207763) (lf 3440987) (lf 5570207763) (lf 5570207763)) (node (lf 15906218125) (lf 7084369465202851627036) (lf 15906218125) (lf 15906218125)) (node (lf 134705007206611) (lf 122610311200804) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329300565) (lf 1044946171204288548) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 101715094462601) (lf 819744752043212816) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 7822239236948668891180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 122607492530226) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 13288210502) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 10134560903) (lf 10134560903)) (node (lf 1564815) (lf 981890282822516800) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705568800) (lf 136353669906516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257833) (lf 120955406614536) (lf 15638257833) (lf 15638257833))) (node (node (lf 11610988683) (lf 3359031) (lf 11610988683) (lf 11610988683)) (node (lf 57728185999397) (lf 9297861658262689251352) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717255) (lf 945832893937762316) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 127553281785876) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496389) (lf 3211625) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466419) (lf 6715389554328785485864) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1004423674323501094) (lf 14430036119) (lf 14430036119)) (node (lf 16980549861) (lf 6789167522324991524902) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644179) (lf 878307490654584856) (lf 3959644179) (lf 3959644179)) (node (lf 16711622839) (lf 131952938975276) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 990900776048754758) (lf 942183) (lf 942183)) (node (lf 14020088513050675347548) (lf 129756465823826) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 155655) (lf 1056879) (lf 9002956974950468698186) (lf 155655)) (node (lf 10478164982626875817996) (lf 864783498371137576) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11585104751532957909034) (lf 9298023804341949300790) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3490067) (lf 92919001325703) (lf 92919001325703)) (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 127556167467103) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 9395535884) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 3260741) (lf 9731956871) (lf 9731956871)) (node (lf 58827831877675) (lf 9297978751853001097240) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410953392339) (lf 945860935041040404) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 11408850980) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466517) (lf 102265856147496) (lf 1466517) (lf 1466517)) (node (lf 104576584825607806998102042) (lf 14966784056) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528306077753) (lf 101166478721066) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335443) (lf 2056415) (lf 1335443) (lf 1335443)) (node (lf 121506572181645) (lf 927836092177694764) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123835) (lf 119859250413626) (lf 16980123835) (lf 16980123835)) (node (lf 7047274567) (lf 81372987424776) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033287691) (lf 3359007) (lf 5033287691) (lf 5033287691)) (node (lf 56628540153895) (lf 8855139796094808195088) (lf 56628540153895) (lf 56628540153895)) (node (lf 1486246157188947978) (lf 891817738707189768) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 13429788193594314407980) (lf 97865930522636) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79724190736521) (lf 3293521) (lf 79724190736521) (lf 79724190736521)) (node (lf 1417261) (lf 9150666008041444212760) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 1826852) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 891813885987192868) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 9150539916047970631720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 15570821224) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 120958225186866) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10000375941) (lf 17249050865) (lf 10000375941) (lf 10000375941)) (node (lf 1319067) (lf 927848737836482614) (lf 1319067) (lf 1319067)) (node (lf 1135012671697289372) (lf 9150666030031676768320) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 66528037642341) (lf 747672310303211528) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957888523) (lf 3391789) (lf 24740957888523) (lf 24740957888523)) (node (lf 8486322024707362447522) (lf 116557896908816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15839346828) (lf 1004384090159480844) (lf 15839346828) (lf 15839346828)) (node (lf 9298240007368016167084) (lf 1044916484390027284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (node (lf 11142112669538808283150) (lf 7822284264148849655836) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832803989) (lf 134155384815652) (lf 14832803989) (lf 14832803989)) (node (lf 13724936101522781798484) (lf 134148203872292) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10805780629) (lf 963859940119330832) (lf 10805780629) (lf 10805780629)) (node (lf 35737953558553) (lf 102266124582956) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135028616763703452) (lf 1044932977064927282) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846250171) (lf 134153707094086) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 13355835527) (lf 13355835527)) (node (lf 2214830105) (lf 1135012670153392192) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 119861129461846) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899561) (lf 828737103596027912) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10537279629) (lf 3359035) (lf 10537279629) (lf 10537279629)) (node (lf 10920940896786378440712) (lf 7600815246673852039192) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998051014) (lf 1062926485121916940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 9002839851673342902292) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046451145187346) (lf 3178861) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11289920815357227327522) (lf 94569274638376) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2040023) (lf 12819185706) (lf 2040023) (lf 2040023)) (node (lf 8121147507) (lf 108862791794726) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361547) (lf 1134996726496591896) (lf 10537361547) (lf 10537361547)) (node (lf 101717107875993) (lf 7822239238048180518958) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349)) (node (lf 16980599029) (lf 134155183489116) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1106053) (lf 1007711) (lf 1098999263142838352) (lf 1106053)) (node (lf 10537361557) (lf 963862690173468712) (lf 10537361557) (lf 10537361557)) (node (lf 12550824091) (lf 117659958689846) (lf 12550824091) (lf 12550824091)) (node (lf 893029) (lf 1062970471157170268) (lf 893029) (lf 893029))) (node (node (lf 92919001325701) (lf 3326229) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 105012487553032) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 909804095509135372) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3211591) (lf 13892706443) (lf 13892706443)) (node (lf 90068884532266470469812234) (lf 8855301930079440338968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 1044940126843371540) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 1044928579017981988) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3691192343) (lf 3449251) (lf 3691192343) (lf 3691192343)) (node (lf 2007225) (lf 8043645199630836695080) (lf 2007225) (lf 2007225)) (node (lf 138003542139083) (lf 14966931530) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 115460130095146) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 872488965) (lf 2023615) (lf 872488965) (lf 872488965)) (node (lf 270363) (lf 11544059948) (lf 270363) (lf 270363)) (node (lf 12550774941) (lf 138550948364346) (lf 12550774941) (lf 12550774941)) (node (lf 108203214782563847118569510) (lf 9127100424) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10403029131) (lf 3522847) (lf 10403029131) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 9150341744470226436112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 909801897895477256) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 9395896332) (lf 16175177963) (lf 16175177963))) (node (node (lf 79724123619464) (lf 3293523) (lf 79724123619464) (lf 79724123619464)) (node (lf 59926403915789) (lf 7822176177757792567324) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 108858027065380) (lf 7852499029) (lf 7852499029)) (node (lf 16846315731) (lf 990893079265738788) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 3506559) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 131952670539816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846287716436) (lf 15838576735) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2056315) (lf 108863999754296) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1543577607) (lf 17248952513) (lf 1543577607) (lf 1543577607)) (node (lf 1826977) (lf 1135007172595253302) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 119860592590926) (lf 516143) (lf 516143)) (node (lf 13282160193960349040680) (lf 93467615510536) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 24740957888517) (lf 3440943) (lf 24740957888517) (lf 24740957888517)) (node (lf 1384489) (lf 131951059927056) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 9395757068) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 9002758786880050085908) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 3162467) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971431) (lf 116558702215196) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 12819152934) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1098993765584617508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715631349897) (lf 1116982327450206224) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136281) (lf 105564659515436) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 134153975529546) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7305658333200028598407) (lf 3440907) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362346521) (lf 1080977167783411747) (lf 4362346521) (lf 4362346521)) (node (lf 21744091220) (lf 131956025983066) (lf 21744091220) (lf 21744091220)) (node (lf 16175145129) (lf 1044909887320621064) (lf 16175145129) (lf 16175145129))) (node (node (lf 11611119757) (lf 3522875) (lf 11611119757) (lf 11611119757)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 747678908379611156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 8560235087493820203028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 7600842277067709333544) (lf 12282388627) (lf 12282388627)) (node (lf 1745049) (lf 828755796300333098) (lf 1745049) (lf 1745049)) (node (lf 7986667575) (lf 120957419880486) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 878301993364799516) (lf 14698111123) (lf 14698111123)) (node (lf 12953526425) (lf 113261375242286) (lf 12953526425) (lf 12953526425)) (node (lf 1925351) (lf 1044946171204460618) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 8707755016679445807160) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 115457138689183988937637950) (lf 9003056058540317540434) (lf 1597573)) (node (lf 14832345243) (lf 1080956280485314600) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 136351656640566) (lf 16845856923) (lf 16845856923)) (node (lf 827429) (lf 1099005865245966440) (lf 827429) (lf 827429))) (node (node (lf 11342585993) (lf 3490073) (lf 11342585993) (lf 11342585993)) (node (lf 10773348923201055662114) (lf 7084234350616960499728) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15637995657) (lf 1004393985495842824) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930667) (lf 6272640659568023879692) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7600842263877932630150) (lf 3195211) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 129205167055019) (lf 116558433779736) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056162730178) (lf 1098983322371915796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255348851) (lf 13556596772) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893319) (lf 3219847) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 9298023796645367906344) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 14094426194) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130793) (lf 134151828045866) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1409392645) (lf 2105473) (lf 1409392645) (lf 1409392645)) (node (lf 221207) (lf 1135001675037114412) (lf 221207) (lf 221207)) (node (lf 1581213) (lf 8855392024062220468288) (lf 1581213) (lf 1581213)) (node (lf 16040911047) (lf 990866690986508296) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3260709) (lf 13624270987) (lf 13624270987)) (node (lf 127005338443943) (lf 7822239221555506102288) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 1004418174752014344) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 1351139264859242508) (lf 94568469331996) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12544308438262509879316) (lf 14965932068) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 1044943972181000228) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 734172510832263184) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 135801968320663) (lf 9298275998224501112872) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766869) (lf 16376389748) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255135803) (lf 120958627840056) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 4764852231) (lf 4764852231)) (node (lf 1826971) (lf 13087752250) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 117661971955796) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 108860778528776) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86321394720907) (lf 3162419) (lf 86321394720907) (lf 86321394720907)) (node (lf 31338833174537) (lf 7084252369413516525592) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 891789698409218060) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 111060607123476) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 3424615) (lf 14161436819) (lf 14161436819)) (node (lf 1071961176664260774) (lf 131951865233436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134471) (lf 1004411579695415334) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028053) (lf 1099005860212703268) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6789122479188201341064) (lf 878294296514854936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279021593) (lf 116559775957036) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 1062954527768805432) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 15838576720) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13745036271621) (lf 3326221) (lf 13745036271621) (lf 13745036271621)) (node (lf 12953329821) (lf 14228414548) (lf 12953329821) (lf 12953329821)) (node (lf 178127595274244) (lf 138554572243056) (lf 178127595274244) (lf 178127595274244)) (node (lf 7449976939) (lf 8560280116893024223240) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154255887) (lf 3440961) (lf 3154255887) (lf 3154255887)) (node (lf 127554691580040) (lf 94568200896536) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513271052884099088) (lf 14966489108) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084153425) (lf 765703198936973348) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14295408787) (lf 3482023) (lf 14295408787) (lf 14295408787)) (node (lf 16308920467) (lf 6863008542915004121128) (lf 16308920467) (lf 16308920467)) (node (lf 51133398278219) (lf 1044928579018416170) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 828753596270444582) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 10940022812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 131953073193006) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 122609640030288) (lf 1990891) (lf 1990891)) (node (lf 17249050845) (lf 9002956965054864048184) (lf 17249050845) (lf 17249050845)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 9002956972751445442630) (lf 155653)) (node (lf 51129237020685) (lf 819747502097350696) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 1062964968028889170) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061028098951421956) (lf 3490065) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1335331) (lf 14631067738) (lf 1335331) (lf 1335331)) (node (lf 1468229558850871302) (lf 122609103093823) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040960235) (lf 9002677717688710758412) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723143) (lf 3178821) (lf 5301723143) (lf 5301723143)) (node (lf 32438747504683) (lf 7822239225953552613400) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972429395) (lf 891794096455729172) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13577380161132188991568) (lf 990883183660941348) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 117108525670533) (lf 3277173) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515699) (lf 8855256902879259574312) (lf 1515699) (lf 1515699)) (node (lf 104575551798932480008470554) (lf 14966734898) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577650871) (lf 8560280133385698639910) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 2105535) (lf 1204363) (lf 1204363)) (node (lf 121506840682637) (lf 878301994438541356) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581243) (lf 8043735281518988918842) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3473693) (lf 2885787659) (lf 2885787659)) (node (lf 30239724216359) (lf 6198808649475800924176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246157188972619) (lf 860285394489851912) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788193594314408036) (lf 6789167508031340363788) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035172900632860393480) (lf 3178833) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8633859947400709554314) (lf 131951596797976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 516132) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 15838576676) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 3506557) (lf 12282159239) (lf 12282159239)) (node (lf 65424633258023) (lf 8043735271623384268840) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 14764728412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 111062620389426) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 303109) (lf 8658034753) (lf 303109) (lf 303109)) (node (lf 516111) (lf 13087653934) (lf 516111) (lf 516111)) (node (lf 2072749) (lf 131954281152576) (lf 2072749) (lf 2072749)) (node (lf 9076870068535266164902) (lf 6789149491433807593480) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3424553) (lf 1155085) (lf 1155085)) (node (lf 127005338427527) (lf 105562780467216) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906611341) (lf 1098983321566609416) (lf 15906611341) (lf 15906611341)) (node (lf 16980484325) (lf 81369229459476) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 3490139) (lf 3422740499) (lf 3422740499)) (node (lf 129753983303820) (lf 100066027552796) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510330785941) (lf 127550328922148) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 1098989367538040868) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268893321) (lf 878301992559493136) (lf 10268893321) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353237) (lf 1004418177570586674) (lf 16980353237) (lf 16980353237)) (node (lf 16846315739) (lf 120959567364166) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 1826959) (lf 12886237248) (lf 1826959) (lf 1826959)) (node (lf 1441222253865320480) (lf 138552693194836) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 136905372803301) (lf 127552476479496) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 86321394720901) (lf 3424567) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112224777) (lf 6346436649659320827928) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 1004418175020449804) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 3228009) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439284424723) (lf 6862963506918730334248) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650839) (lf 1044957720237375526) (lf 16577650839) (lf 16577650839)) (node (lf 16980549845) (lf 8707628905994274553894) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959644171) (lf 10939990040) (lf 3959644171) (lf 3959644171)) (node (lf 106115288719529) (lf 136350985551916) (lf 106115288719529) (lf 106115288719529)) (node (lf 942187) (lf 1044943972181205062) (lf 942187) (lf 942187)) (node (lf 14020102025498824900700) (lf 134154512400466) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 286727) (lf 1056863) (lf 1044950569250865232) (lf 286727)) (node (lf 10478164980977407000588) (lf 878307491728326696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957909018) (lf 113261912113206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 860261) (lf 1099000918718709842) (lf 860261) (lf 860261))) (node (node (lf 10268778631) (lf 3178773) (lf 10268778631) (lf 10268778631)) (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 129755190755423) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 801717702841630732) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745239183) (lf 3293509) (lf 11745239183) (lf 11745239183)) (node (lf 32438747488267) (lf 102264782405656) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361361107) (lf 945837291984273428) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 828755793682972708) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 2007219) (lf 9150422822457658785832) (lf 2007219) (lf 2007219)) (node (lf 121510733439179) (lf 13288333382) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 108863060230186) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1597587) (lf 2056383) (lf 1597587) (lf 1597587)) (node (lf 14832345237) (lf 963864889196724268) (lf 14832345237) (lf 14832345237)) (node (lf 1532077) (lf 8855419042361449857082) (lf 1532077) (lf 1532077)) (node (lf 7047274535) (lf 7748299118475156291592) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3408159) (lf 5033517067) (lf 5033517067)) (node (lf 30239724199943) (lf 6346436645261274316816) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694858) (lf 891787499385962504) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13429788191944845590572) (lf 101164465455116) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417976457) (lf 3342673) (lf 88520417976457) (lf 88520417976457)) (node (lf 24741897609229) (lf 9298275989428408090648) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852433491) (lf 122607492284452) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 909828284765110308) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 9298113868637915480104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 15570108511) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018041) (lf 127555295051826) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 81373256810629) (lf 17249050817) (lf 81373256810629) (lf 81373256810629)) (node (lf 1319063) (lf 981884785264377910) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 116562057658446) (lf 532543) (lf 532543)) (node (lf 66527500738601) (lf 8117315064743311228936) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 15944059559941) (lf 3457325) (lf 15944059559941) (lf 15944059559941)) (node (lf 8486285992611741450374) (lf 9298113855443775946768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682572) (lf 76972189581324) (lf 129757137682572) (lf 129757137682572)) (node (lf 1957999) (lf 1098959680723779604) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (node (lf 11142328850567594852366) (lf 105563585773596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443416725) (lf 765703202493775910) (lf 16443416725) (lf 16443416725)) (node (lf 13724936103172250566740) (lf 990907372917112868) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 101715094446217) (lf 981874338628845584) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023607) (lf 7822284272944942678060) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1062947375842844722) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 120959835799626) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 11208417415) (lf 11208417415)) (node (lf 2214830097) (lf 981897979403911246) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 8117396129536604045320) (lf 15638241449) (lf 15638241449))) (node (node (lf 11611021453) (lf 3391803) (lf 11611021453) (lf 11611021453)) (node (lf 10920940896786378424328) (lf 7822176175558769311768) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 999912930287337614) (lf 1099000914021089292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 9002902902068126203924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981044251920580612) (lf 3244397) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11289920813158002606098) (lf 9150359772062875484200) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761433) (lf 11409285162) (lf 1761433) (lf 1761433)) (node (lf 8121147495) (lf 111061815083046) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550643867) (lf 756694358065217564) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297257) (lf 7822257252446690033710) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 139105067180253) (lf 129757942218856) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1138821) (lf 974959) (lf 1099005860212703312) (lf 1138821)) (node (lf 121506572230805) (lf 981877088682983464) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845856947) (lf 8855401025763917086774) (lf 16845856947) (lf 16845856947)) (node (lf 7315693605) (lf 1062970465587028060) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3375385) (lf 10268778629) (lf 10268778629)) (node (lf 24741763391493) (lf 16913031292) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486466157489704943750) (lf 74773166325768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 945832893064970252) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3227975) (lf 11745222791) (lf 11745222791)) (node (lf 96218878664843) (lf 9150449835259330035736) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953375891) (lf 1044916484390510612) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663525096) (lf 11945787428) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5838675991) (lf 3506553) (lf 5838675991) (lf 5838675991)) (node (lf 16443187349) (lf 105564391079976) (lf 16443187349) (lf 16443187349)) (node (lf 121510733373595) (lf 655423) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 120957688315946) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1409359877) (lf 1958111) (lf 1409359877) (lf 1409359877)) (node (lf 270359) (lf 13087637548) (lf 270359) (lf 270359)) (node (lf 16980074669) (lf 113262583201856) (lf 16980074669) (lf 16980074669)) (node (lf 16040927463) (lf 828737101985251336) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3178789) (lf 11476770955) (lf 11476770955)) (node (lf 88859811120685952352403462) (lf 94567664025616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772377291) (lf 1004413776705437704) (lf 15772377291) (lf 15772377291)) (node (lf 132507057873069) (lf 115458116829196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87970662170764) (lf 3424597) (lf 87970662170764) (lf 87970662170764)) (node (lf 1351104630041640972) (lf 92369446043676) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6241820693) (lf 122608834625572) (lf 6241820693) (lf 6241820693)) (node (lf 16846315699) (lf 1044936275599491108) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330320810210796666888) (lf 3539327) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135802102669479) (lf 136350717116456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567303803656110108) (lf 15839518828) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8389615707) (lf 111063023042616) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2617319431) (lf 1157563659344281792) (lf 2617319431) (lf 2617319431)) (node (lf 1269911) (lf 864793393975787578) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 131955220676686) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004648) (lf 6789167505832317108232) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887580933094851559428) (lf 3457327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31338833174565) (lf 136349106503696) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 12818939916) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 93468420816916) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 3260771) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971407) (lf 8855392004271011168284) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 14966636582) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549875) (lf 1044956066809085988) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805780617) (lf 1134996725959720976) (lf 10805780617) (lf 10805780617)) (node (lf 35737953443865) (lf 8855301941074556616748) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 70926889558125) (lf 14093533264) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 4362346513) (lf 1135020366734786638) (lf 4362346513) (lf 4362346513)) (node (lf 21743960068) (lf 136354072559706) (lf 21743960068) (lf 21743960068)) (node (lf 16712016041) (lf 1062924286098538504) (lf 16712016041) (lf 16712016041))) (node (node (lf 6346382602072256233604) (lf 3350935) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128105521160329) (lf 9297915701458217795608) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 765693306889125908) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 9002956945263654748180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268876947) (lf 3375473) (lf 10268876947) (lf 10268876947)) (node (lf 16308953267) (lf 95668786282536) (lf 16308953267) (lf 16308953267)) (node (lf 2039961) (lf 909820589593149482) (lf 2039961) (lf 2039961)) (node (lf 16712130803) (lf 127554489745446) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 837759151358033948) (lf 12550627467) (lf 12550627467)) (node (lf 16711688377) (lf 116559910174766) (lf 16711688377) (lf 16711688377)) (node (lf 1990887) (lf 1062960569982378058) (lf 1990887) (lf 1990887)) (node (lf 141304224719069) (lf 1044936275599687736) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138823) (lf 2105595) (lf 1138823) (lf 1138823)) (node (lf 88521223348365) (lf 1116985077504344104) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 138550679928886) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 1099008066416705644) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342651529) (lf 3522841) (lf 11342651529) (lf 11342651529)) (node (lf 88255274378863047984037892) (lf 83572547584016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1908873) (lf 860280996443275272) (lf 1908873) (lf 1908873)) (node (lf 62129722712109) (lf 91268860657676) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (node (lf 129204361715851) (lf 9150539907251877609496) (lf 129204361715851) (lf 129204361715851)) (node (lf 8043744303020015894674) (lf 1099000914557960212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 655396) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282175639) (lf 3375485) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 7896134297435675148328) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 14093639762) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 6789203553321033809962) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483134469) (lf 8658067577) (lf 2483134469) (lf 2483134469)) (node (lf 221199) (lf 878301994572759086) (lf 221199) (lf 221199)) (node (lf 2072769) (lf 9150539929242110165056) (lf 2072769) (lf 2072769)) (node (lf 16040911015) (lf 1044909887320260616) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3309861) (lf 11476885643) (lf 11476885643)) (node (lf 100616656707719) (lf 9150404794865009737744) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 990866691188293640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 134149814779916) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 3490135) (lf 1543675923) (lf 1543675923)) (node (lf 11611234445) (lf 9150359765465805717532) (lf 11611234445) (lf 11611234445)) (node (lf 14832804051) (lf 115455096930340) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867123) (lf 1062958370958917668) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330428900450345582600) (lf 756694357259911184) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7010591510958326464662) (lf 95669054717996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733455517) (lf 860288695843356722) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599027) (lf 127555697705016) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 1237135) (lf 1135009371618508858) (lf 1237135) (lf 1237135)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 111059801817096) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743115) (lf 3277107) (lf 95117487743115) (lf 95117487743115)) (node (lf 57728185999399) (lf 85772107743256) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 909804096918732812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 9932767252) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 3506535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664260750) (lf 136349911810076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650899) (lf 1004413778718703654) (lf 16577650899) (lf 16577650899)) (node (lf 16980582645) (lf 1099008059235991588) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 774708756306296856) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 117659287601196) (lf 12953526455) (lf 12953526455)) (node (lf 876645) (lf 909835982755938374) (lf 876645) (lf 876645)) (node (lf 14020102025499227619436) (lf 16375513168) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 22541666230281) (lf 3375377) (lf 22541666230281) (lf 22541666230281)) (node (lf 10805780625) (lf 14228676692) (lf 10805780625) (lf 10805780625)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9003001974662858768392) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3473729) (lf 5301739535) (lf 5301739535)) (node (lf 1044936279962468488) (lf 8855211858086892765208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184725470322704) (lf 860285395295158292) (lf 184725470322704) (lf 184725470322704)) (node (lf 13577380161132323242088) (lf 11140382756) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657349) (lf 3506545) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816619585683) (lf 7084369471799921393704) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278171) (lf 1062942977796333610) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880279) (lf 8560118003799113007142) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 13087506460) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 136351119769646) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925315) (lf 134155384815696) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 8560280143281303289912) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 286725) (lf 1056891) (lf 9003002008747719229510) (lf 286725)) (node (lf 10477894764999764770828) (lf 878301994170105896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1062972121699680338) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454791) (lf 3522833) (lf 92918464454791) (lf 92918464454791)) (node (lf 303139) (lf 14631329882) (lf 303139) (lf 303139)) (node (lf 1468229559387742214) (lf 115461539487826) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16846266603) (lf 747674506507878412) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301985295) (lf 3195205) (lf 5301985295) (lf 5301985295)) (node (lf 58827026571307) (lf 100065759117336) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470512451469814947858) (lf 909808494965243924) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507192107241) (lf 1044926379994693668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295474325) (lf 3309941) (lf 14295474325) (lf 14295474325)) (node (lf 12416606357) (lf 9150404808059149271080) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 12348547128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 9003001991155533185062) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1335435) (lf 2056439) (lf 1335435) (lf 1335435)) (node (lf 14832378013) (lf 837764099630121004) (lf 14832378013) (lf 14832378013)) (node (lf 12953542829) (lf 116560715481146) (lf 12953542829) (lf 12953542829)) (node (lf 7449944167) (lf 8559919828922833928200) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033271307) (lf 3490077) (lf 5033271307) (lf 5033271307)) (node (lf 56628003282983) (lf 7895909104260166680592) (lf 56628003282983) (lf 56628003282983)) (node (lf 1486237360290619402) (lf 1004400582565707784) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 110016824881924623630630956) (lf 8707628891700623392780) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10035389081661512728588) (lf 3211601) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8633913990596238000266) (lf 136349643374616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6241820755) (lf 1564708) (lf 6241820755) (lf 6241820755)) (node (lf 16577896691) (lf 16375513124) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 65424633159703) (lf 116559507521576) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 14967079004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114361) (lf 11946033202) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9463472261) (lf 8657969217) (lf 9463472261) (lf 9463472261)) (node (lf 778255) (lf 837769597188259894) (lf 778255) (lf 778255)) (node (lf 2072733) (lf 136352327729216) (lf 2072733) (lf 2072733)) (node (lf 1908841) (lf 7305658325498614562824) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3309867) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875298439) (lf 9150449830861283524624) (lf 127005875298439) (lf 127005875298439)) (node (lf 15839494346) (lf 1099000913752653832) (lf 15839494346) (lf 15839494346)) (node (lf 15906676909) (lf 945837291111481364) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570453523) (lf 3539291) (lf 5570453523) (lf 5570453523)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 129749620613156) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250681428) (lf 120952453726244) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12416393367) (lf 837759150552727568) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 9150404810258172526636) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 1004423675128807474) (lf 14832803997) (lf 14832803997)) (node (lf 16846315707) (lf 127556637229126) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 13355786375) (lf 13355786375)) (node (lf 8191210140627507527822) (lf 13087801408) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12953526433) (lf 9298239993616737894484) (lf 12953526433) (lf 12953526433)) (node (lf 16175145189) (lf 129751499767816) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940485) (lf 3506487) (lf 9731940485) (lf 9731940485)) (node (lf 57728185999369) (lf 6715371531134182948888) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 990868890211549196) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 134150351650836) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 3309929) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 63225878470707) (lf 7084324435803647606824) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 1062972118746890278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513108) (lf 97867675353126) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107389979) (lf 13087473688) (lf 6107389979) (lf 6107389979)) (node (lf 106115288719513) (lf 138550008840236) (lf 106115288719513) (lf 106115288719513)) (node (lf 13060808272824844976162) (lf 1062958370959122502) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139105067245805) (lf 127558113624156) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 155659) (lf 1007735) (lf 1062964968028782672) (lf 155659)) (node (lf 10478164982626875768844) (lf 927848736896958504) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11585104751532957843482) (lf 116560447045686) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258149) (lf 1044956072647655516) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520455) (lf 3277077) (lf 11342520455) (lf 11342520455)) (node (lf 1368227) (lf 16644333688) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 630578720997998600) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 828739301008506892) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 3342661) (lf 13892722831) (lf 13892722831)) (node (lf 58827831894059) (lf 9150422813661565763608) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410819158163) (lf 1004418175557320724) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507124990184) (lf 945849385739436068) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677910035) (lf 3408249) (lf 1677910035) (lf 1677910035)) (node (lf 16443138197) (lf 7600923341861002149928) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 14966898758) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 111062083518506) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 7158066364012550996100) (lf 2023663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14832345229) (lf 981879287706239020) (lf 14832345229) (lf 14832345229)) (node (lf 1532061) (lf 9150566947541339553850) (lf 1532061) (lf 1532061)) (node (lf 7449927719) (lf 9002677715489687502856) (lf 7449927719) (lf 7449927719))) (node (node (lf 80396297311661228071944203) (lf 3440927) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 56628540203047) (lf 6715371526736136437776) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 1004411577682149384) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314358828) (lf 108861046964236) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 720655664502898824) (lf 3162451) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 59926403964965) (lf 6346436651858344083484) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933397) (lf 105015708942372) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 101160438923300) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 3441023) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 117659019165736) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 15571083368) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712016057) (lf 129754318340146) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1105927) (lf 17249018097) (lf 1105927) (lf 1105927)) (node (lf 1319055) (lf 12215148598) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 9298113889528636407886) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 8560036922513145774088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740152582149) (lf 3359023) (lf 24740152582149) (lf 24740152582149)) (node (lf 8486322021408760414342) (lf 117657408552976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137682572) (lf 122604942032908) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584211023) (lf 91269397528596) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206549) (lf 1004396186532397094) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 1044950569250865188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876937) (lf 10939924496) (lf 10268876937) (lf 10268876937)) (node (lf 31339772715033) (lf 7896071249239915102252) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 1062972119552196658) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 127556905664586) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 13355901063) (lf 13355901063)) (node (lf 4362346525) (lf 13825761358) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 8560117987306438590472) (lf 16712081641) (lf 16712081641))) (node (node (lf 10537246853) (lf 3440955) (lf 10537246853) (lf 10537246853)) (node (lf 101716168335497) (lf 92369177608216) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998050958) (lf 81370236092436) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 1098959680724140052) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 3309933) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11289920815357025861650) (lf 9297933724652820332584) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711868569) (lf 14966669354) (lf 16711868569) (lf 16711868569)) (node (lf 8121147479) (lf 11140726822) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 774708756574732316) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297241) (lf 102266258800686) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876163) (lf 990902975072010314) (lf 1876163) (lf 1876163)) (node (lf 16980599021) (lf 134155988795496) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1204357) (lf 974943) (lf 1099008059235991632) (lf 1204357)) (node (lf 10537361549) (lf 11275624488) (lf 10537361549) (lf 10537361549)) (node (lf 12550758555) (lf 119858981978166) (lf 12550758555) (lf 12550758555)) (node (lf 958565) (lf 1098999268176199772) (lf 958565) (lf 958565))) (node (node (lf 11342520453) (lf 3408153) (lf 11342520453) (lf 11342520453)) (node (lf 55528357437477) (lf 5756068777307456864272) (lf 55528357437477) (lf 55528357437477)) (node (lf 1908935) (lf 122604673597448) (lf 1908935) (lf 1908935)) (node (lf 9224444023324234301610) (lf 1044912086343516172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 3293511) (lf 13892706439) (lf 13892706439)) (node (lf 129204361732267) (lf 9298023787849274884120) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092909203) (lf 1062954525352886292) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 12348489764) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 3539321) (lf 5838921751) (lf 5838921751)) (node (lf 2007189) (lf 8855301938875533361192) (lf 2007189) (lf 2007189)) (node (lf 138003542139035) (lf 778320) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 127554758180906) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483101701) (lf 1958079) (lf 2483101701) (lf 2483101701)) (node (lf 270351) (lf 1080958479508570156) (lf 270351) (lf 270351)) (node (lf 16980074653) (lf 8043735284817523802176) (lf 16980074653) (lf 16980074653)) (node (lf 16577798375) (lf 909801896485879816) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3195173) (lf 13624254603) (lf 13624254603)) (node (lf 100617059377319) (lf 95667175669776) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698504331) (lf 105012487913480) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 120955675049996) (lf 16980484331) (lf 16980484331))) (node (node (lf 87970662170760) (lf 3359063) (lf 87970662170760) (lf 87970662170760)) (node (lf 1351139264859291684) (lf 9150341751067296202780) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 64327672045589) (lf 111057050353700) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 1062950674377408548) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345598996) (lf 1597475) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 16376127604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615675) (lf 12348686392) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764803079) (lf 3162371) (lf 4764803079) (lf 4764803079)) (node (lf 1269903) (lf 963872585778118714) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 136353267253326) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044840) (lf 97865662087176) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9887652990688889487364) (lf 3506479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 22542605918217) (lf 138548129792016) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806795) (lf 9396019212) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449731119) (lf 101165002326036) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 3309923) (lf 12013756563) (lf 12013756563)) (node (lf 131403384938639) (lf 117658213859356) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 1004400584578973734) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443662549) (lf 1098999263142838308) (lf 16443662549) (lf 16443662549))) (node (node (lf 12416458905) (lf 734172511369134104) (lf 12416458905) (lf 12416458905)) (node (lf 66524816023593) (lf 9150449846254446313516) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 990896933730746424) (lf 1827031) (lf 1827031)) (node (lf 70926889558109) (lf 14764703824) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 13745036271623) (lf 3244301) (lf 13745036271623) (lf 13745036271623)) (node (lf 10805813401) (lf 1135020368882270286) (lf 10805813401) (lf 10805813401)) (node (lf 21744091140) (lf 138553095848026) (lf 21744091140) (lf 21744091140)) (node (lf 9150666052579048063144) (lf 8117513223126915891208) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 101166412513416) (lf 6715389545532692463640) (lf 101166412513416) (lf 101166412513416)) (node (lf 184725470322766) (lf 12819005460) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129722695761) (lf 9003001981259928535060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312403) (lf 3408241) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 8855220874082240544808) (lf 12550824083) (lf 12550824083)) (node (lf 136353804877976) (lf 1004418177033715754) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712130791) (lf 129753513033766) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 864780749122306076) (lf 14698111115) (lf 14698111115)) (node (lf 12416524441) (lf 117659421818926) (lf 12416524441) (lf 12416524441)) (node (lf 1892547) (lf 1098989372571549770) (lf 1892547) (lf 1892547)) (node (lf 17249050869) (lf 8117513249515194957880) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 1204359) (lf 2105591) (lf 1204359) (lf 1204359)) (node (lf 10805813397) (lf 1116999921246863400) (lf 10805813397) (lf 10805813397)) (node (lf 138001260109995) (lf 9298276005921082507318) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 5460866824533992112136) (lf 16443580645) (lf 16443580645))) (node (node (lf 6198790635083801870468) (lf 3375389) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10773348921001831055364) (lf 8855121781696298680336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15570878600) (lf 12818907144) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930661) (lf 8560036924712169029644) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9346855575561) (lf 3293515) (lf 9346855575561) (lf 9346855575561)) (node (lf 129205167022219) (lf 9298113859841822457880) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929188018558074372242) (lf 122606686879780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 14093533220) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659287) (lf 3391869) (lf 14429659287) (lf 14429659287)) (node (lf 31339772796951) (lf 113260972589096) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 14966997074) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130745) (lf 8707691958588081111082) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 106501) (lf 8658067569) (lf 106501) (lf 106501)) (node (lf 778267) (lf 927848737299611694) (lf 778267) (lf 778267)) (node (lf 12953428125) (lf 9298113881832055013440) (lf 12953428125) (lf 12953428125)) (node (lf 16577781959) (lf 1062924286098178056) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3326245) (lf 13624369291) (lf 13624369291)) (node (lf 127005875314855) (lf 8043618164838932889616) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611403) (lf 1044909887320743944) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 8707691942095406694412) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 3359067) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 7600842270470639566876) (lf 15906218155) (lf 15906218155)) (node (lf 16443416787) (lf 122609640030244) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867109) (lf 1098987168514752548) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84122774184073) (lf 774708755769425936) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 6863008545114027376684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 1004403883919212594) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 129754720993336) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4765048839) (lf 3260675) (lf 4765048839) (lf 4765048839)) (node (lf 1564823) (lf 1135014320964337722) (lf 1564823) (lf 1564823)) (node (lf 1441187619047669792) (lf 8855419056655101018196) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16712016103) (lf 9127460872) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731940491) (lf 3309875) (lf 9731940491) (lf 9731940491)) (node (lf 57727112241161) (lf 8855139800492854706200) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 76972189941772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 115458653700116) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (node (lf 1071961176664227982) (lf 138548935098396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134423) (lf 122606687223846) (lf 14430134423) (lf 14430134423)) (node (lf 16712114405) (lf 93469628776486) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 878296495538143256) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 119858310889516) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 945864779774967878) (lf 942181) (lf 942181)) (node (lf 14020102025499227619420) (lf 120960372670546) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 9739988966106397196292) (lf 3408145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953329817) (lf 981902379597906006) (lf 12953329817) (lf 12953329817)) (node (lf 47834057990151) (lf 9298276037806919712880) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 666609713080860684) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154239499) (lf 3506497) (lf 3154239499) (lf 3154239499)) (node (lf 1044936279962468488) (lf 9150359763266782461976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 801722103908155412) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 828753594659684388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537345173) (lf 3539313) (lf 10537345173) (lf 10537345173)) (node (lf 133603213631667) (lf 7600878305864728363048) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 1099000916034355242) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880247) (lf 8707691956389057855526) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944730714125) (lf 1080953531236483100) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184553) (lf 138550143057966) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925283) (lf 990907379560972370) (lf 1925283) (lf 1925283)) (node (lf 16980549869) (lf 9003002001051137835064) (lf 16980549869) (lf 16980549869)))))))
set_option maxRecDepth 524288 in
private def p40741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9e1488326a04702e4811452388e2148a28ec4710a390b2614782c88acf175c2b343bd88b20ef21e0c459078140a6088902887070a4c1c1432985220ca224ac46d092914862388520a05f1b7c81745a78baa169a2d1c5d50b4516862ea85a08b4b17542d2512588da449287ec47121f943ae14890ea9233116448c46ab851e1aaa8a6c6e10e25452e0a0836d219205ba8a4c137228f01a41664899932622628a2c3051e153ce629c8f3886bb0b24167863d06b9450e1ac8115021a027a456c8ad049145060218478a27f2e1c0b748c59326231249ec951127923964c988e4a27b01a4133513b8dc21c3289cc07d1cb144de086913584fa04da899c749226311e4897c90d130d3b4e0a08f829da33b44769512d9122261a895c06922460b32894c6410c721ec2893c83906ae099a892c0710c861252891c115022200ba890c5f700460b3288fcae90e15147e238851e9da314b429c8ed0a23b116c0869056a23709bc88cc1df041122a648188a8a22f079c3dd85010b0d445604c8b0384fa076a574c6dd0db61812506c459033a0ef24c8c9931321278e4f18a0d15d20f345734a0d87b20f4c5be49e387b60f441eb8b0293b7278c4ed83d91419278e1ed83d713c5444e31c8676a2230194024809ea21f04e4482510d9dee14bc80c4f83808605b45c3ce7d08f1147e39b851e95e72e1c5794ed39da614bc7c14d1d9a3a14bc7064a699dce14bc7f2451f82b6147a50fc84b212a43ec30249e9943e29a41ea89e88b0b07842808584981311bc34a86049733092c12a81da970f2e641ea83cb170d2e665cc83cf18112c26129826103b52bce5848af307922c52885c1510a41442600d8023013d441e87d90fea20b01240c59103803e027a880c5d70aed43fe03282cea1fb17542eb851aa1f7190431e883886db0a341b650f984ee076a87bc47102a2147a764d0f71d8e149c76450f78a6a14bc7a650959096425287ac4710a3d43ce4b3886f929e21ba878cfcb1fa613547ee50ef851e18e416550ed81f60d3a875c69501820c9a1afc45b06bd43a63068654a1cf0d6c872c6e90dca1812871ce5902423ab248fc83f0fbd0c4e341891f0625438601f847a86270a2c056831288f7184c23d490d929e2432448c94f1121437e10290dda0d2424473ec90f112723d44494e779cee14b473e50dba1b614dc2958e78a1b739dc2988e7ca1b317cc2fa87cea1af17ac2f687cea063190c818482d8c3a18e43de42c5905a20a41628360a1ab1b4422980fb069925de4cf89a112ed434e0868134a1a31b443518700a19f210423150cd8c2611da865c0a520fd432609c888ca18f1ef4424883891b711b42ec85d709291eae3ce87ab10710c4605683108273266446d41338272093c09950c5821e04c2861c6130c2e405a860c15b0a450eae22883aaa17f00e423b807f217b21ac48350bb807211da85cc46d00d6046424a50b7875e40c285ac02f206e0e041e050b391ee233e4d588cea16309441318130a15f3b0c16b8ece9143268445047bd8f7e1ef430250ad850242ae0868136a1533c747b782d71cbd0b3614782cca0630a3c818446b88aa21441f4846aa14f115423550a588da0a0409b806b021e1252851c1e10b1113be2ec811909dd42863e2850d0b45427e0868132a13b114415286d1069e09041d6509b8096414401750998f76079c206509788ae1f2c84ac6db1071424e2ea84570f9a20e2848c539028205ba847c60f053d4236318805f090d422e45b886b933621aa844c6e10e21421e4258804a10b25b445c5083850e0b9414f5081926e26ac44a507f8066048406b507d90b2241283dc7d90a6e1d2a835c287007a41aa83cc6f70cfa1aa283bc67f06621aa283ac0f5042208741335073882e099a838c4770d5a41be484896d931625b2836c223025a03d2430c861130a1d2a835c333054124663c281a907810a7648c89991209072601f828b065a186c14e41bf839206fc13350698c2e010c29c847aa0cf1c243838838a0cb14c40a1816ea0c71864150488f91761e864b9888e8f2f1e5c3d08838a0c306543b7905f83761e4c82ec89b12a2265282dc6df0e214166345860500520c9a82bc6e106bd415622881930ee20eb43c9905391c626ac4c650478f82168a38ac0b501e91abe3cd87a910711aae31c82f1076601b416745dd8d5e1774355470f8e1e208438a4007800e00148235051829a052c133504f91b626644c044ef8dd613ba826c45b06b9412e2ec86eb09e54126037802ea073000c81c50478e3e0db2822c19d07c2076a821c5d909dd245e4a789169223266448c485990b22442820c91113322582489c913123540fe0cf826692632184498503d800240ee315848492c7195442ec85d12c5237643088dc9227217448950398cfa12a248fc4a9118f2194463435988b60d62432c865123d23064cc88c0910725ec44141a78346069c0175037834a0684017419b83360664017503581f604a2819c7110c3a1c4a818c071059d40be2ea84af09dd0916122823d0f6e103c3f0902d91d626ac4ce4465889a1192815c0d1024940a64128821062a0d72813cea106663e62812ce8b1e4a0cc47855023851e0d44190502186663af280fc5330a4e3fea80ec287053939fe034806d04cd387e80e8e1f006600dc73f4e1fa03a38a401e8e1ea03b00d401d80411c41) (q (ReplayFast.packedGroup 6 0x485a0c7c191031e0db446e885e83d707a40f5802ea46707c41335231832606ea917c84123a948b63be8838a4571b5c26e47318e6220e2914c6d70699489e32a885d116d489645a871f1161488e43288aaa4432104232521f81f6049a90ec1df0f6e103a90dc68b0645483e370810d0e26483c09b503f8bae40fa90cc8412429485e4298712a42b1194909c7e1242325c447c417d82fa05cc017520f85e6415a8bfc84b22fd4836182840ea41724ec2ac520983de46720c2c0ef030a08c2903c673211d473e42391cea40b0d641af86e5064d480e35f91caa4033c748ffc61b23fb01148fdc47323f30a7c8fbc8bf121d47d607d8305024e43548f9c8cf10f947c612e81daa3df118c8f6d169037547ae81b83c2a3d31f342d351e78dc219cc38951e584fe0ff485351e3813642b28f0c165036d477e3b981970ab14776361870ea3b709f409751d9833a0f028bcc6cf22f1475e07d91d588ca461409351d3821604da8e8c6d1239f46244bf8700a39b1b0c8e5c6730e1d47263f088a99152269a8e3c09b026541d63399074a38b043c09b51c383ce1eec20751c185ae04928dfc303068946f60ce83c2a377026489a51b9891618128dbc065059946d602f863108ee41f424251b3864a108a8d8c6df021e416c09a84c3208546be1978f5ea35b1b3438851ab8c720b328d4d18508c9469e0ca81baa34b07bc2d251a384ae04c28d0c1e10b5e16263da8588a33f0304264470381fa1b3c09482e50e05467625785a4a3371854199906b2333421435651978966030a8cac4af09dd459e3db89b30da20c144ba88cf11d6459c1a6519381d604d2122c7b70fc209144ce88cf06994646257918f83f21f342d2518d891213b28c5c1650411227644e89468e0b0c0c82646ff8e0a202c37f518984de461e4238464a30b221447f5183821a41328c0c6c50ec220128bfc6bf20b545f60f0820aa2f704348b2517981fa13728bbc9730e0545d60ef820aa2e744bc3a651718f8216928b7c80708c925fe480897ea2db215c482516b87aa117a8b4c89b11fd459e11e840ea2cb1b8482651638dd641328b0c6d7069d457e29c8e2a910f04a44438702a2bb24c4485515b92be217a8acc7b50b0d25de4bb87e0a2af25c44ad515585be3c8a8a9c71d1e3d45460758230a29f2434455512b892a127a893c27b214d445e030806304cd441e43188aaa1db187433b50e784fe429a86fc24912b143460938701110f221c4bf50cf8dbe13c2865c04701ea42d600e809ea147185c899509592be179a848c61d2225423e36f870a92f71ed44bd507b81fa04a283ac6df0e2541b630b8f26a0c7010c89950598dc20d6a82ac9710fc940d63ef86110fc1287e1478a1ea057116c8934af3809641d24f4c45921690d76147835c93c7116c87349db851e441a4dac28f225516162e78584936720fc86849b1852241624d7c61120f526b61e99054935709b481549a98b9e445a3dfc7bf21290c4e05683129343276c4f4499f88a643b24cdc9e315e520b6147882c9333113486749938086437a188c6830621262e19890ca930b214c388497b8b9e428a4bcc04120c52546143908e929f011c8364945808642421b4c28d06d10a661438298869b114c1a6490384ea40d21d6c45107590ace14482b2856b0a2415a434f88a60d3a1a5c45306950ea622883a88817113c205429f850e0a7a14dc28705350a8614382a086df0a341b7436b851a0daa231c44d08c51186226846088bf113422f45898b9e162226ec5d309b9222e481888a9203240c48048f3920623ca474c90311d1236648188d8913b240c44e48879206221a124c951049105264a88148914f2544453492392a2248a47ac951128922164a888849137254444d401191ea004245fc8f5117d21ee47a887a90e323d443848e191ea2382431c94f10c524ae4a7892a90f3253c43c4933929e24ca4b9c97b12f123564bd88d4919b25ec46649539326254a433c99310cd24d64c989349277264c49d49719342267a4a0c9a1128123b64d088ec91972684465495593562552439c9ab10e524fe4d5893e926f26ac49b48eb935623aa471c9ab11c5257e4b98984929725cc4a5494993162522494c98b125124764c5891c90ef262c43b46d993361b62493c99b124d22c64cc88b090af266442b492f933224ba40dc9b1103525764da881a92b726b440d49599366206a4abc9af103525564d4881a8db325c436c463392be18ca4a9c95b0c6522ce4ae86328bcf25542f348b192a6179a457c9590bcd22ae4ab85e6849322c4124488b91660922444c8af049121ce45582488293222c0a4486791120522057c873015d0046433801090c7218c008485f90be004242dc85b0021215e42b8010881b113c206440f889e103a2c5c5cf0b15161e2e785868aaf17442ab45598ba21562270c5d309c1137e2e984dea08f175482350ff851e43fa604c2911811442e238910aa16f190c85b50d38502434a162c1150589430639b90c0a0d718548355099889e4262850c5d52141415e22d905686b7116c1ad436188b60d82279c5d909e50c861488320864b0a44192432385220c8a2cfc5d50b3d12f623784bc89db176427644eb8bb213aa278c5d909e10efe22c83be878711641e143c588b20f1228dc4710a35108e22b8422859f0a3c16742cb851e0b2a168c28f05a1) (ReplayFast.packedGroup 6 0x40f60228c9d05b24caa6a9c0a70af612aa14dc969117e0a6a660c62b0dee194a65bc32f1ad532c604090f30ca5327664e8cb119aa354c19593551a4e0cb46b54cb1a73a349c9c9860f05424e746584c9d993a4e7469393930c1e32dc1729305207932de64e939d1a4e4e4c3078d53196240741699311193d32c669393930c1e4ca264ed39d1aa6327498882d31a4e4e4c655c60f265532769ce8d5306564d5469393930c1e4d6423b890512224e846558c9d065e33042618cb1196e4e8e056868309aa12a29d0c90f117e4e746939393273f0b944a8539d808a349a81ecd27006e11da489c4d52072244c81e539b8c56194a9ccc91309514e5e4cd8d88a7274e4c6d553958e5643d29c9cd270c3611646a9845b21de0bcc9c982d326594e4e022803919254e461cc93458c3e20049a2538f807211e485e8080a71b4ca480e538b835a3e0a9c4c91711554e1e4388082a70b0f4c1ec8bc0a6ab115c22c845b06464d541905383a0ba06da9c0c3c918211ff631087fd0ecd4dfe38f937d92be1d229bdc58d0a354de629c8ed2a6e301149b8829ea6ef015c0415375808206cc17092f6a6e71cac0a8854721e94dc645b885d26394d8622b845908b60b24165801f26c14dbe02b81b301054db629f8766a6d722f448690baa6d31a540608328926724cc2835367806e25429b2c67f1161489e30782e3244d4d8e34184a8a6c317d41c1535f8c1e489e9138950a6bb218445d535b8c320a7a845d08b01052a6e2e9810704912a6654c83cd153524ce49988bca6b3116422d93578c8601c416853558be600741685353916a22f445c891110f225b425480d709ea1aa29a4c61b008a4d229a8d23904114d3e91b82a0a69b18ac240534b815a1a0c2555349a6520a829a3c1fd0fa2112a9a2c7a526871cac3b35341907a26b299fc45708b24cf60ad8737070546fe06291bea65f0a6499780d6a67723644ae533988ae116c992533797ae0f2c5e3533588ae116c90d53338e3e0504999836d11be04e4448898102da0f643a45333879a0f2c998c16d225a1d22997c87711714cb6994829ea6572544994c8bd264f243423b5325816a0c82991c20502dd4c8602b8486a63f050c30c804102da223c14f531d8c5643a298dc55b21ed4c6639281470a0d4c5e1508749262b257c45d53138e3e1d22988c45908b64c3e03282c8a61b113c3db8954a617238c47b5309908e475613a91d4a60f01142399305a3ee4072981c291051e0d6a398c7350e614c063db87e0a5ff0dec0ae872b0731499e017912324cd48ae083922aa5fb207c417870ca5f702ec05884caa5f300dc170861925ef020c97ad08b053d412613392cf20914bce23e8647093d4bc60fc87cd0b454bbe084810b005d46164d5918508c54bb60ef87b708194bae3c183c4a5d31dcc0cb83aca59b0c1490e50d38502043486992cd21594b9e0ca876f0aad4b961708f22a5c7186c23c52e187ea214485352dd9e4a0b8c7f651e39cb23ef41728f16a1a70a0408690d3016a4b741a9829123c60f7408a90a7103e109421c83270bfa039c96fd037005e0dcc1e052dd884a10e490251e3a3c6434c05a810d084a10e490283270be643fc856509b816a0a4484d52db8b5e16b463252d987a6064c3b883aca5af3ae41998f22a5ab3ab41998f16a5a706a42b350219e4e40847f852d18ede1e3a967c15902aa099a966d04d06b2208437490a707e20f7487f52cb87e6076a964c45703da099a921c1170dbe490a963c1ef096a1692962c5c701de1342961c81d0f8e1f2c8198604a583171c0c28179005d4afe0758132a57b31e456a84f518ad4aee375811909e11d1630b8477225e1d1295cc32d1a4d465e0899196a56f0c148e152b5881e4ac423252b3881e4ac647688f8a55f02d4956525da4ba11da956c68b06494aae36883050672232446688cf11fa0d3411b9186a55342cc1a652a7860a0ce446488cd119e23f41a6880b08c94a960e782fca547034474552a18f7649ba8dcc5c50f8212bc8ce91810b3e131c12b850d0d6e46e4276529f9dc208a475b4115822a0b041af529d808e03d2943c6eb250d4a6e1ac825d07894a663498326a52f1ed43f05271a4e208220bcc1e902f208c294ac19504914a4e474895ca523148c2a8528f85724812122c30504894a361819162a517448c1af528988e211bc2d0528782320d7a937c30521aa49bc2075285860a4352941c4ef21d6458a940c4b703ee169293fc4af24f149b693681baa4fb20fc13686a301a2434293dc1970ee6437a93cc81d104249de2d2927584ae410a939c8a9041549c645388f0a4df23b446851c983be1edc8e4820aa4db2264444526b8c1a11da934c04b01e9499e18a904ca4cb113c4758873081a06341b183c0a4c707842c3522384ae169226fc2b706b60d64417926289bb137c26e862b244612aa931c25d0785458e08c9162a4c3035c43d890ea4bf18b492ec65524b7217448352598546191c17f525781820c9292ac049222e00ba929c48909d5494688b809ea49f12bc264524d84ae04da925c89911f6118a8cec7c12339492624684eca48f228410552458476082a921c48d09e149067398e3905b2392a91fd0eb098d48f603e8128a47711941059239914e23fa91bd1f708f11b0642586c1211148d63238075093d217e38880b50db60c920c8c6730dbe))) (q (ReplayFast.packedGroup 6 0x176c23b4dd38bae17646e991251ab14d9e1729366a7eb0bbc87f53eb85b20b9464d53d98bae17649f5454799f61ab46d7854727ea34fc66784c3098a34e46a1860d0a4e4f6423953fb816a0c929fbc7a727ed4fe62ea85d918a54fde0e8854d22014fd69fa8daf0c1e4ea22a3c54720794fd667d8daf05c60e546c553f38baa17649eec0b709794f161328253026d4d964b08859211948de0e793c4930f0a2c3049364917314fc70b46ad8d5a34aa2a1c5431c2d1ab635693a111720cb46b748b9807a36bc30788b9121e11da45ccdaf117e4f72356d3af19f634ac45c803d1b5e183c6c98db5066641ac33e80a70d5a149491b48b98a9617544c3487989aa23ca356c5d5117a22e443c896d01b21ab40fe87d10b95153e11685d50a9e4e429f8c78b25794fbe3458326a7db151481e53eb8c5a18ac68f91251a694fa60e893c4a7cf22540dd53e588fa127a9f1c5d70bb235a48928de8a7c30e5c67d53df8d161b2a9eec60f007a0a829edc57b27954f662bd8905125e4f2c9ebc38f1a59383e23a8e0f121d251e3c689439322255a479c05f0c62121246dc51d21fa007c2fa88da8e471c7485140598e3e224c30b894502821d2c3a4826b03c21c8c1b7836d0b5e161c0c98943128e2394479888b25b2016490e48898bae17342ea85d918d6314c0cb92e7020224ec44453d58a8240f29e9c71f0e954f162a59100a0c30f6c8304169912605a2430c86112154d4e9a9816ca75f031426453a78bf6148a838c61320e14e862ea85d9273b030434a84bca72320042e553538f42242c23a4105803a03d2080c101020a215a898c52d22614d1e2eb85d51c1544b60b6912d0e954c161c98804a5a70f041e1837525530afc302525b95ba48ee59185af165148a630b8f82a42b041c9144877820e1b5c954486d98a213d456740d580fe035443b886ca34745dc2315199908e11828bbd17711f9441e90887dea1934c9c4b3503d8bae17547094e1b8a5a339270bc72b21f9384e0a8851c9c1f224c0b74e0b88e243024c3c803045a172a003c6171302261c09c890d000e11e26ffc8410f6a48526fbc67d0c264eba391c7230f6e0dba200c27f0802429a6edc1410e3e05b4864836e9baf11cc6e4d25b0ca536f6967853f21e9346e12591a29a2f10141934d13866625e2685c5e50a113406053867d26a533f620890ea998b1f042cf4cb7864a17cc1664c01835a15da194c345085a0ca25f6c0a701ad2fae0eb81c704cd24ce172871d028e24cc9b34bbf8c56015c2424b398f0a4b4a185d15d08f10c262c6910a8557011497142a98552349c155861b008a149491b861b27410aae66a8d270c36011415485251c1632741858cf716720aac6e493a706112ce61c98db702820d0c64e871f16720b6416b8dab274e327a185c5251b620c2c30d8045246e32dc1504b7d8c321c7c14f836d027222d259cc0410c322fac14f42a99a4e382c1548cd48d4f488443988f68553360c154861b008a32745f686a7167214d429985271a26346c685861f0e561e943b383930fa21ffc6808d1705aa0cbc33f9199053d2ce61548bed0d4e327422b845908aa33dc297853916fa385c7078dff0c3e1cac3d28767088a0e4c22387ff1bae384c1ce832f177e2f0459c8bc7080e09bc422923a96fb14e40a08bed0c36011464e828916fa0a7c45a8c011c360e649d38cc500aa215c05684c11bed300629783931b564e446cd4b7d993a0b5460046a799ee050429a85390d4e08bc6d146a7993a0b6430d8045053e22e44b688b50272115c22c845516fa112c3e88db7072620043ff8dd71c260e74197867f0d4e2efc5e08b390dea101c652c26f24752df63238837104a0d0c3868b7d180336241c98db696fb3274151845908aa0f1c1ce82f906d22df45988b85080e09bc423923a85530aa45f6c30b1ad52fae22b8455117a22ec448895f02de4d1c3a54bc38c3601149e2430b867a4ce2154c2a91b050c2665282d723f50aae30d9304855333dc1548beb1b6d0aa60a0861b008a3274144845708b61c7c91b8979053e0cac5e182a905560a945f683090616441a451c20b0f2626444514beb97d633f430d8045278a32745e1839d072634025f5c61b008a327422b8455279e36f40a0939d17860e741c98ddb0ffe40f25e1c45708b2116c6008beb060a2f0a9cec3431b6136f630d8045193a0e4c9ce8dbca797051c9e553d18c36011415053cf865e4f3630d934f808a4d3a9e5c7250a114f2654d8958a78f186c0228476a78b0cac9a753c38cfe1ab29e0c901132d4efe1b788e1115d4ef61398462a77721149dcc78f132e240423153b7908a118a81ed03d089544c6898874a80b30a24054805900214ed62f593b18bf61d9a9d6c57b0a1148be13a922ea757127417c533f8bc60db281ec1fd227d382e693861b071640f467b8dab27621e2499f8e0b0a7241a4485895f27561d22705c045267e382c23c890f117e4eb49d053b38cfe1aa29d0c04527420a7a705c52f0f4a382a9d8d33f2762149429785350a72382c6ff861f0e5a20043b353b1870a47f49d0d3a119394ebe23c906f0d514eb61c48db6a7571c746cd52f780aa0b5c97b53a9808a4cb29d3c2f508b211540ec87af08054e9602a938ea7430b546c4539d85aa47ea9c9c52d0e914cae3c58748a60b011464e82d9246e254244ec89d0375) (q (ReplayFast.packedGroup 6 0xdba9f1c03f1b93372423b53d78c5a194a92ec141190107a60f4815c9b7b183492e48b9917236f28c2c2752309499e9819266a58720a496149e98c0227a2995c60b265547e602291f8a7ab18348fe53ad807e11da983c61b260d4dc63069370a7234b5c7f651d1908e47428ebc27523ad276e98889da9aff18d46bf536f80820a7a4c3c52b130d450630691409a270a1c6894cc18c12330283cc60920f12a6e2298a9aa59709fc96541858b8e06128c0c5c5230145ae138916a8b0b16b42c2536b90a6429a6b1c1a51ac54c6e2a0931aa58f1704963522184de48828cec5bf233948262e0920886230a2c1884979850e25e2957c341255d359608790ce801b00346b2534f87e2112a996c24b04ae04d20f6c1ed08454c8e30690baa5e7186c29a934ea5cb185c23c51fb8966044c2764caf8c1a011465751338c6a18dc41c50fd8ee20eaa860c0b501624132841c1ef0b4537c641788290e722ba26e3c7c51b8d374612a824d0461371e0f785130b82168a6e2c68d097935fe342861d0c0935a62e385c10a41359e03582669ac70af41e14d6185ce4b926afc1070dae13826aec2790216099a64fcc9d05ae327a6acc5d9021e099a6abc273036d354e137827504e62a5a6a7c5d118dd350e37186049a771cb43b34d1d816a0c9a685c82110522012200c851080133460cd81da998f09bc8ba4cb5879a0f2c5934ca79bf24e846bf4c818e3e0db24c3c143275924de11480b5067a49a22bdc143028237122a7c00b1f05151e82682cc890f15242e5405980b2191c2a384870af6016430684a30086050c23c890f112622fc14f89368a8f33ec2a3854f09a1121e24382e30af601643068647199e1ab401d84a3028611e44878893126f05bc2ea81fd126e15249c84937999e08146a14917926e263202cc0590af722e46cf4059a7c2016430684a3008611e4482890f125e22fc6da84c3098a15ec14f8d391a864f6c1c68d2c8af734ac17184878726362a02cc39300b2362c1718d2a80b34f6402c860d23fa1834239890710ba330469d4059a7b21494251852719f601642ea8039008a325c6a1923704564ff202cc5270c1a239c02c857b10b2121c4588287051a4f5a243c5270c1a239c2818725090e015c1c78ca71a5a371c91b878926e115ee482847680b3183433c867d27e634e46f89371053e1e249b59237196900364738647001a1ab467d8cd11a3e4f54143860f1ac201642bd93f71ab20b8c1c78d570e4a331c2a3829f1ace22d49f188b08af714b46b4405980b2003467d8d1f0c1e4fdc6ac82e3198e47ea02cc00d19f6347c30793d91ad20e446ac82e30f164dc2006c0591ad200342518cc70c1a11e448788931a3a17547c1816f035a07f42bd910127fa358a2bdc0590af635a202cc00d0946331c30684791216257c02c8d611a3a1c747c18749035a4fd2006c00d1ace128c9ec8cc70c1a11e44828c811ac601646b085491ad21c744c38d5d122204e441a8265098a33446af80a709aa12a433c86831a9e0cfc48b835f0645245e68e840508220dbc6ab400d80b2358425193d9198e183423c89051902358c2a48d690e3a261c6ae885911ce19f4458800d122e40ea4c3c8e7274212fc6a789871acd320602c815f0b5215442bdc4a327b2331c3068479120a24bc48880591ac234746408d5d0af614242f289170949320625180591ac2331c3068479120a243c4498c8111ce4e842618d4f1ace261c392838d1aad320668e932319a130062bd8d0b1aa501662eb8d1d0946183466380591c2e43f46b4871722663e0c3c48c0080b311e4485895f121e224c48281390bae175423890c11aae0a3427f8d1d1902173429e853f1ac635a438f80589a3b175c2ea8143028235847058d56998f011468f491789aa357a251d3d925e614942518e17122e0104307852f177e3754171932c977f175c3d381d90aed128e48b80410c1e14940af93d911ce175c2ea85d90a7234746b484712182147487e8dd10276009400f85f50e2e17ec25e8df9264e0db41cd82cf05a64dc43c485770946027466344a38c1e0a1c02b9083116a216442b88b109462efa993d32711bd245e48b85391a95245e29785251c2e34fa444c9171179080e01a936e8403009425e4059928a44cc7c1836d0402080c02c888891b7175c2ea88daa7eb1e2488053e38cf219f49f98d5ca7b3363c2ec85d7224a35526f0c22924d1374e48284789b831c7430680430a5e44ca6adc5310e91345e09c828d11620dbc33c8d1699370f8c2bb48e78c5618b4a0188e70a4a14e429793e31c2e3782473d4030c5618b46e983c70c52176c2f185d70bb24f649f187a71ab6449424c8c9b11ce0e246ab4d5ba806010c2ed8dd30c5618b49ec93e30f4e11e44828139078e18a42f186251ab6501c9fa8c9b11ce0e246e048e7808611e4482892f0272175c0a08f8306da06b40d783ad0aee239c29f893d1bc21564283540787360ebc6e0814106d94f66a01804323f24f62a02c04308f2241409c814106da4b647c151f98bb6178c8fc54038c5618b46e985db0bc633ec9ec93d527ee01146f093e30a5a47e689984790c9247e298ad315053d5006020816ca7ff24244b686a4a7fb1d742e54de18bae17646b091251bc132be171829e9937175c2ec8caf224a326a6e9c62d0c56374c9ec82e3008a176c14f88bd121a) (ReplayFast.packedGroup 6 0x462e2d8918aaaf717443b790deaa2b545490e55798912159aab6c8452ad955de18083b305f555d69e092d0aad70274aa15555aad600ba89ec837106a555489e82d0aae7088c141538d82b61482563c17f21f12af62e584c695731dc41e6943c9543186c9c64a9995422a641ec83d315712a865638aa107962af2ab8d0a7049a0f0aab7c3750e71528e414882f29452b6656d83cd15b155b641e8c48aad720dc41a815328d555a64238462aacf0f0417783c4aacb17e42ff86eca9cb11b4a72556382a2062aab0c55b093d557e31d8494a527174494954e588de5394aaec10f09d9556e4228c44aab3186ca06543d908a50f2039c10b00e5555e00f8494a87f2114a1f555580da549aaa9c46d105e0bdcaa880712a4d30563b78771182955466b192deaa9f00b4302412f849a04baaa6c10b034a01caa9ec5e92a79552e010801d00260af481b8072aa93358c4f454e7849a539aaa3cb1104d62d32aa2c2910689550e1fb8300aa8303b4099553f8c6a18f417d553d8bd61bb2a9dc84118f954e63b88c128ec31d8468555378c265032a9ac829105e180439c8511005d53962fb94e4aa4f20dc41488351042549aa99c837106a54c605980b104cd51de41b883506a60d54a3b5073906e20d4a8894a520e554be0098015023554b63478324aa57127c2b68494aa5302f41335527a1f60b42a7fc19b29fe00baa92c63d05fd534e3b794d2aa47012c0995521804a062aa8fc18701d609e49968230aa3b152429e8df0a49b092c926551b85220a4c531944514a953b612694ecaa331274387551787b253caa8ad02d260154360fc950caa270fc4a0d55118d1e0c8a92bc68f24ad4e0e9c18792aa1f018c0d551e184d647828abc7b522ad54362dc90a0a51f180c300837b06f24a3c017550b870a0c02a84c7550e71541e884849ea5370a4414782932535541641781a92a062ce423690e5051e0a4c1e255038dca1ba44178471297a439414783c4aa030dd4a775411a5de44d2829d053282153fe0ba81daa9fb0a3c17b480987c22022a7dc5130e7153e6137899927825312a7bc4c50e1d53d62fa85fb0dd95176135945d08c553ce0b282730b622664a2ec8fb11fe2264453945ca9e3077c54d54ef87820efc0d282cc82f303ac2e38133026a4cb40bc823100924bbaa76c25d026953ae414882f06fe538ea7183c4a93716c4a4d54e98d7e1c3aa73c25d026d53962fe86eca9c7095421154e187ea506aa6fc50d095e167aa6ec1652925536e34286caa9b318ec24f54d7851e0a4c1df54d58d1e4feaa2ed45d036d534e98687b729a326743ef54cf8c6a19daa66c8ff114e446aa65c821298d532604d8300a98f0f74a0d4d438dce350a762ce3903663b12a62c83d0e821e3aa61c1f908955306025818aa70b208441783f90ea21ec299bd385266d52fe2628132a97b0a4c23887370c0952ee1f890a693bf27744ef8604946b28cc51a8604a9730dd41e0480986ea47622c3c7bb03ce161a3cac291051e502a3c8c79510121e42a5bc3930e7152d61bf8738a96707bc11854b18f6e52be3a087dea95b046c13354ab8b7e1692a54c071093d529e04c8132a94b02e419254a38b4e09542b3549b8fbe22a64548208a0ab20f41399055293552860ca91eea93f4b340ef88ed11595276a3d82fa88171edc205549b87b226629f2c07527c952663339490a5271edc94954978cce1c3a8a4d1b7229152560f785c10b49170e2e191a4931f263c3c75493a7061e3aa48c6bd0e1d523e1b88918a91b06a41e2548ba36e510c24f5489832e155aa0fd41f2409521e1f487b0a90b09c455854838ede2f72a40c38307314a4e228877325264ba28c9c2792325420684081baa8ff0adc87ec3df05f121ae0c990fc90b721ac42d547d8b4a167c0f990f48ab31dbc2ac498f92e2263a84ad0950e9551ee892849ea8f3127c2b59124a8ef509c13350f380ae43cc9cd547587320ddc2255473a0a206aaa38c0e7206d107620e8266a8df1dc41e98792a8db1224376546b82ae099a82ad05511f1417682e81ba99a317c42f78cd0a8d306ec82e878ea8cf06a41e15465808a0a7a9c6c0452719518e0bf9268a8c309bc4cc545f928223e297ac1e124e64a5a11ac03700aa083e97a8080841b10441cc41bd841a08cc10741b9837a08d40dc545d84760822a2dc5392799516689290b906b1515e06084caa8ab21148f74b1387b62c4aa29c06d059d51465788b9707962e12a27d069289b0504a25d10f190147be13991eea86b02cca1a5449845e131aa23c5bf100951160fc8422a88701c41664085a17a0212a18c06d2861510602a940ca83f0444a0f530b908a09cc985543f84e650f6231943ba7821e4aa13c257284e0d62a1cc7710326437aa1bc06500c60f12082c013020950d610b80f4a86741bc23d542da85a502aa18c3b3059d50be01c9070a85b105c902542b80ae4e3a985d2d92616118aa14c3cd15ed509e20b80bd2409509620b8326a8470f4c1ed8b62a843043c89a541f816a0d62a0ecb6316da0f4c572412f84ba04ba879d0f30101506e14090a6a833015ca065417804a03d2a0ac5c51009504e9678522a8231dc43c9540f8286215aa06c039010242f485d494392861e4aa05c10d06b150261a986eca80f0434a01c279026d4ff6021853927ef1c7c85153f5a1d6132a9f9c71f0282)))) (q (q (ReplayFast.packedGroup 6 0x428a4c3c837249a539c09b8d59021a5394a6c454f8a9e39ac26284c301ce03ac342913d023a20a4125824d050209f42d290db29ca5364373955d092e51b44c387650eba563a4c3c82f130e52f41e291f92a9f1504ab151f9a0da54241cc84030f1215c428d871723f2398c7198e691c56011429b90a2a3f341b48aa91f91e423b0c7938535006a428a8fcc235006e4d7c7b98ecf1ef214d48fc4987a0da2084417898707221ec41e1899b1e2e396411a8f68930f41b4a848551130e1e24ac755099cca3c8c11a8f74a9b31a14a7a86ed2aca35fca6c50db849e037cad9454f898a037c342913d105220d4410882f0c7a54b42a7924d29ce40ac8a4454f8c7a039c0758e6b227a047413e854f28863fee3758ffa8a9f18f424f86770f121d742b887af0a9e1c8ea5e95630731153e31e828f0a9e0e2c0c595a92a9d153e836854f1c6639a47158e6121b60114391506d8c3641b22a7d5091d863b242a78f16aa1300dcae982e11dae3ee471787231f813fee31e828f105220bc2369459206243942ad83752a1139ae2228e6a9c5f14e42978ffa9c5b57a4716852d1c5d57a629c852f1cf1579e2978f52846b0b5c11a55db8dee399aa9ed53d093d153e01c8479121e21c40d9854eaa7b0474a739115078240c44cd8f691cb23ef47df805505be54da735c82110521d8c3628805088e56ecaed953d0cd220bc2a594e71cd609f4aeb95e58ace15daa9ed5db0d8a20844148763100a39ac13495e52a7a1304aae55e5ab76191c2f584311a3a20844148763100a10f430387d10dd61304adf95e3abc63c7478c8ec31e363c9c26a85391899578e02295df2bc214e423c890f121622fc4af829f0e9a1d2c38c95ad187157860228ee51db63b5433e95dcabbf01147f88f9b0cfe57761979070abb71b1424b95baabb30cbc76a454f8a9e01faaebc04b0a8a558a9d2d1551cca4e947195155abae455477e55d785ca0b5c7ba55d59cca0b8c719542ba8563c62ae9c29f041e22f402b890d1db23f1429a8478aba314e45344987930e4e9471982df1df94e9617282d91c85261e4c38e331dfa3b249d24987808a0a7c9af88b50bc618b44978f6d1d9e3dcc4c38f70ab9f1c743a555cd853a12a2ae5ce671c660cbc72955c19f7e3da472c8f1729530b5ca544df780820cbc29c8df6ab5b0f5ca1e53cfa79e394aad5cf691cb20b5c78b55859c8638cc16a8e58aaab3f6c1978f90aaa7193cac050c39f02430a920c2e5041d3dee9e68f229cd7539c9268837026e3564086953c9c971d8c7254a1f906e20a441a882f2242287a725c75515d138e67358f7b1c9638e27bdc2db05c23c0a735cf7b1e5e0b5c7354ff59fea3dec16f8e6a9f033e049204e4b85aa392a7c0cf8105be0b947814f819e920b5c7c0553f8d1e10c419154a980aa52a289ec445227954b61a9952ca9531854107c037041d021685d8039010952061499554a27b026c099809b22795066021853921454a3e02b80551ed544f607380df2b5644f43ca810d251e19d4ad580df01ce44f43ca810d251e125cadf882f249a539c89a85770cda159c23895aca51f1b94add928ea27b54fc07380df01d656acadf8829104220bca549419051e0bc4aa995850ce21d74402843109825394926955d2aa253d4a93913d003e09f40c59480ab0b0a3c06f80e72b5652a417895532a7e03acadf8829104220bc339866d29ca4934a7395512a4e44f400f827d031615dc2b395c1100a131c3aa9584ab8316fcae187370a415066ad594a905a6047424b94192b92570471955c9ab920114ae255c9917a24349e354199f92399c792861b283152a617d830107be52a4a9355c78e6e4e3298fc531263d4cbe052832d265d571630a829eab8720041cc539f80724c8c8fb939eab83184c01c90bb2a6e243c02b8055117e0a7c78055bf90522084a0ac765282956f678e83331d6556ee3b18622ab1b3c8c7cb832f1fd9551e78c832f1f195106ac69546a66f4cdc57c53059052208498250c39cbe430ca208f6eab7323ac95b5177908e45dc8c455b7919e4852a14c1df19492d1e99b942915fd2b6656c8b46ab032114ac08462ab6b20dc41a9589a59e147256cc3d915b132d665a958907b22c1aad9c431240956be2968ef0ab5756ac08687950d8a1b2435f88212a261a1434c86cd013604cc09b924d29ce037c0738269251e191cad695af14cd56b687287550862481415c82f12b594a3e37586e9105220bc24f846d21ca1d5494784310e7234742ad9458ab634b3c39c55afab262a32ad6c829105e4394017928f0e72054497f55ab8d7e1a1404d95ab2a7e1bb2ad5c82f0d0a1afca7286c50136539c96981330986043c276848d2a4e125c17d55a9905220bca8455398ede54e2ad3ceb90f163af21d4c771075156964238700ab4714b476f55a1829e062aacfc28f05f9567631e8604ab37211c37e5599904220bcacbc75d0f61565625784ecab27211c37e897f230d5646ab18738a77321143c48771196a4ee2ac7c49f28da15daa38c0df28e14b4e1ef94d725a54aa61ef94d70352519ca5c92a8862b169429140dd862a03741a2558d84e609bc56e558b8f6e077c454c8a90fc12d1e5a383cb15c1562665a8c1aa8db18eca365587813a0bfaac2c68d0c09560e2dd8804ab034f043c8557f8d865512abec05f056541760ca905d25a1) (q (ReplayFast.packedGroup 6 0x11c401780df289e51b457d8be316762f4ca9e8bdaa89f3b947d7944f1fe1070e0e18266abbf276ca0555d19fba389c76e55a3a79a3c729eac2d927a94ea687584c8a64f06ec8b4845ea0370194af5494992922422782c0bf0b3607ea003c43d000d3be630d93a89d9b406c2978ef89d8f5724af54e319c62579c7664e318a5a14e476340078a9e076489e882f000e38c41c4c75d071138c63648e309c4f185c02185391c4d29a6ae895a314d138c6af093270f12001c2a78e310932127478255dd9d720b6474e4f05a0da1f442188803070a0e44a8895df1e0a54cc0228479121e242c45f895f27a21d34aee55e1800e153c718809103b244f43649143086243ac40184c8a64f001c2a78e3129da076489e95c0800f153c71884990112076489e8829106a208414789db0c7a57ac1d7839b07c60d4cae488030d0a1f4483683911e0a4c9ca9995e10aa211c4003803d0d8a181438b8477279a242c196895f0e963e6a003ceab1d7a1c7c003874aabc30e448368f050d0a542423887d10d8a181438b93272a6657847408ed5065a4f32af0c04108ee4bcc485895f0e9657767cd832d1d7954ce29a85331dcd4c9e7d58eb71fd63b840a08c81007a4c9aa16cf1d1fb20b647b74e31a27a153c095812d087a022424c8e31093a076441495dd0f121d742b5857107c650b412a81ab0296054c0aa8803088e168caf0542d888a153c0969533025657742b8856b0eba1e2489e843d01121264718849d008e20a4a1694e52902200c223839109865574a7a8ffb28fa5786aef95e12bc637047f78ee31f5a3c8c020871f1dd5370616c8f271d86370478f55e39eea3de47678dc11ee1578659a8ba70b5a2ec2aefcf731fce3c847e282d926e150b62a7812d2a6620dc0958835285a099aaeed13d0a9e04ac096843d0112126471881d9105e100c1c484312b8209540d081a90aee11142a7812b1052507c261955d29ea200c1c883150aa138c602381d9105220d4410828f13b618f4a1895eb075e54cc1f18e30ab931d8c3aa87652a0a15da718c8030ffe0e443628e3108e21544a84545da8ba3afaae0d5c108052c9e1eb8b26ab8320bc902c38507893e161e68b809cdf48141e483d7183539367268e6f05ca0b5c7c255b38c7a0b2aad8cc07079e2c42ad2c193032a304a1c4c7650712522aacec3c3297256728b6d16d2ad1563e0c4804caa7b211c7cf55098806525e59c8576a917100ca468576a81318f4a04545d9e1a0cc47474f9f82ca51727bfcb6716da0f345b14f0996ce2b941ec8b6c9ce33e2c78b8ead0cfe466a728c3532a7d38fe7288f371e1238fa728ce711e120b547284e719ce20b5c7bf4f0985c20b6c7844ebf9e6e3afc1968f9ea8db40941979026a8433fb4a08ce6705ca3c929fbc55b02b94d8e8b69186a40b311c1e88c06a2e72e545c183cd176945b64bf95a4a22b02b49b1408185ae0202861c5330a4e39e2726ce4d1c760b6473d4ffb906e20d496790f49eb73a2c76182051e413c167458f151d863c9c4c98f208a9f153c0994e9f9d2e0b5c74f4eeb8a66428a713d17308ed388e71182d91c4d3ba674b82df1d0d39be7aa82df1e0939ae30b8f5a9c9f1ebc24f454f81da153a50fceeb0a5a3ba22a7c54f1c9e1c3c337913d29ce10f408e882f143e39acae083c3133606b488a8497072e39ba7bec3d707a22f02737d06d1cde4f1c022890f117e0a7c16a8f3585c2390a735ca1f0a9e393c387866f227a539c21e86e129aa047498284c110021f44417906d070a0e441e28403092e06b473795df2bc239ac29c871f279a3ebc783c32f1f1139be719928f217d287e89e854f1c9e525ca73870f0dc253543e88829104220bc1478a1f224257ac8778e4b0e2e0dd402794b90722201483684c11cd638cc78a8ec31e363c2c85d8039051a0504056916c9cd7577caf085390e96257c48593c69c9f1afc2a7c0ed0a9d39160a1852f1f0538f601c93f69c6b20a4417863d059e57acab790e49c6320dc4148835105e00bcad890e49bef37dc7228e3d1c620b7471a4e459c8a0b8c16a8e4e9c8b39147374df79e6a0b9c16d82e11e0d153e7be88011efa130407380df01d6153cadf8e6b227a1f4408e84311ff637dc31a8677092e1ebcaae920529aa1bb483695c10cf2430c7218e671c660b54ae450c3a51e54f4a0682db1df937de735913d0a9e56fc07580df01ce3df42608ffb023a20844178df70f121ec41c8946c9bef127c2368e6b227a153cadf80eb01be039c7be84c11ff610f408e882f29165354a1090c31bee0e441c583bf2b82266c0ba94109bef41b4a8495b31cd2399c7198e531c56397437b8df6a91710c4902c10d24093fee21e913d0fa220bc31e952d1ff6191c33b84970f5e15d4aae906d29ce5104a4595e2a79f399c9e78e32aa7b00dcaf48f8b2bba3efaa45c38b03160f0400f82ce9ff718f424f8ffb29153df62a78e6b227a20a4410882f100a4c1421e838d072e1d74a67953c9e6b3df477f82df1e693df617282d71ef950862ff80212842563a7acc6130c1a3d62af6c10d229157ae31e82ccabd30b84107546da18641b4a8495b31c8651b471955d385b201149af55b3a2aa2ecc5d386f72b533fc429c8ee4a843127c31d94212a55261e02293f68a9f153c4c354d990b221e2722c2d91c8951b6022862d23f30b649af50db8072) (ReplayFast.packedGroup 6 0x17c42f785d30b9e1734b25802f1c2202842538df3017e02ec29985b5037e07f4aa74d7b9032174c2e78239048e20344bc832b0dfa25f4442812513560cb406489451af6129c6e5841121d637cab25c5f10bde17b42e985cf009215140a8910b005e163405084a71be54576296915c9a8b593c6a25631823a58c402780670ba61744b1984f9124a21642418d32ac6304742f685d30ba2594c29c852d2c6258cc27c8925124e216448390cd0002120c6998cef263634f2b18c11d0c0e174cb25963108ed594e08e86072c99457623c915d0a09594670a8ceb098237d2282c5cf0ba21c74282564b808a592cb27c61d1a8d59362e984f92c2e11cab25c043007e00c42f885ef0b9a322c6748d15025a04ac82880df005d591e05b802eac87173c2e8852d0e3a590c23d4d01808a17b4303964719b60ccc9e893cd1a02149429985391bba378c1848d04ac8f173cb23847b120a242c488894b2c7e37742608de32c931f642d956478a6614e46f18d052c8b073ca0f5643a2ba1412b20c0b1016e410ab1fc5d30b9e19f4252534d8ba617449a6563d85c64dbab1dc0a7094d58e637b84f6ac6f0544017563580ae120ab19c5d3278e58c6b0b84f8ac43174cb10562f8e4a0db2255c67d09555446a889369208558b622c877b10714186138807d20c11996332865b0c0939fe73f82d0a6bb4d7414f529988324a62b11c6e120ae588c1ad53178c324c5a938c1df24e24872b15c01d02220b3c82b56298e661cbc41c56278efa20e43998566ac4b14cc7a6c52d1e99588e0888326ac434f1cb0fd61709ed587631c82cea05b40b4207561b907a1edc90e902d0fbd586627e961792522422b0ac7290e4e20e2abac8452aea118ab09c26d01a2082aa6fc7c529bd58463da85ab0fb5583e0bb8183224558364279088a2c3041c8b0560b8dae0a944cf56098412228447c845e8eeb1ddc3ba8604ac0f19cc90b56058cea0fe4180560390a20fd489347018d9e13d4380488784ea03f442386cf09ea221ab00c76f0f2515660ca8558abff2144a0d5169a2d255a2afec65f0cd21ef2afdc849100957e624492baabef08c406282a8a27b14642d34ec79d8e44f417182dd1df957d634484bcabe718fc41c55f19f763efc3ec8fc0abdf4c0c017912300ca0d7aaf4c28f06c1579e13a9362abc709d4232533b8ba6114c36b933b069d57860ce81daabbf010414f888f911e059aaebc2752b014bfe30092fea35309d48d48124a5ff180c97f802ea76318849d886caaba31cac28d55c99fae14d476e55c1aa663fac29c8ee0ab7f17a42f986caab7713d49844ec79f7a3b1c78b559d8b561d0488655999fc214bc77155659fbe14bc770555b84da034497a553f8d0e1b2aa9ec829103a1c32a84c65d0cce1ef295ac829103a1c4211bc305108e1b44a84834d046e08f495a550991a2233c47688f7081e08cc8c35505a42a48ac49188d680b301646d754e58ce205c6427871282d705c4002816a8f5718742f986870f5619daa5cc3d507922c1aa45c3532035519e6398c7b0b5e2d6aa27c32d1f2d510e30693aca8131a3ca044f598c363d62a0fc22b2bad4fd6421955aa77f1dfca5c486b87a621aa404c77f1011170e3e085c2a71b1e14a3353058c86510a963c7c9258d41262369048a3ef0a349df418f8326063a89ecf7505aa3c8a813c7ff07313b1e16c8f689ce353b41e14e5187aa0f5c58e49a19f7e3ab478b8613134247dc8354e3586663c324d0c477278e00fc74747238d4a153e8378472800f1c8c2a7849d000e4c1404c843d227a20bc9c6899b1342535ca4583c28e47153c0448099227a3b1c89e854f0112394424e8499000e4c140488099087a20a44108805088e57ac37283530c7a0a3c3e895bb1ce2268471a853d0e4539c67df8e710982409a728c6c90d7e153c00393051ca244f42a78007260a1d8ca6787650112026421e882f1d8e15dca33899b271b3ef478b93f51ed14c1624e95989ca344f4728863521d939462a78499260a44f4342809101120264003843d105e53b49c6852510061324362846f1ca2266ca6b959c9ca3001c7de8f171d5a4f3477c82d9065a3da47288f8aa71b20a441785770ace11c440184472ac60e64149873702b64e34940802ea60b153c89e86850122022404c8007087a20bc24c84c301be10c4193902713362684a6b92dea04f3ecc78b8f8b1f6e3ed49e38683015a1354ae64007a04e001ca8c854ea04f1afc0035025a04a51b4813832d1d75370616c8f76871316440fd4007888a153c24e80071b821bac89e854f20360264417843d0711001e89e8dc10dd6001c21e953f0a9e406c04c930507221f4424c955d098253b4ae08789283e5394ae886f728da2f8a6e0c4451b814fd616c8ef89b83111c6e04ec78eba20a441a88211d8e276a6e0c0070a9e12741c89305227a1f4441488351042513c3c4875d0ad615c41f189db086254149fa94f5283e574437b8bb30b7e146c6e095e2a83f3fbc7138ee2a7eb20a4410883513b6507c9fa8829104220d4aef5505800e513c3ae878907221f44a72541f821a507aa72cee51c4e3fc2a27c54f0132513ca72843d2aca44f42a7901b08065704a45d47129d9513e003854f093a56ec24c80910112026498285a907220f1c89e882f21a6100c1cd95c9070a56fc2bb948b2a12541428b828f1ca2))) (q (ReplayFast.packedGroup 6 0x5460a885250ba214742c685bf099631c4a0f85750e8231ba14ec60b0ba211cc4828859125e4d342828de71c0a156c31982eb10d5000e00184c3098a36442e98db90c160a742398907124e13dc377890b1296241448880af0b9e324425289290cf233ac3658d790fa216ca14ec60b0a6614e42968def1a22380464880c9269a378c98d85fb093233ac65e8d7921760a7449440c98ba6173c15a40039b72182c2e985cf19421324064888119664d3448a8859123a241423b8003007e129c66e48819b72182c2968cc30ba611f42ad88810dde13dc493890708ee42ec01f8c8c910336e4305852d198614e429280af1b2232446478cc9110205442fd851d0b7e1b2a661cce3191e37aa064cca11b72182c239890510b24d346598cd708e6241c4938905122212640644cb399b6323c6ee4ca19b72182c6598473120a21649a68d8d1b72335c305964d024212646504cb3897e182c2998ce7007e11dc482890710b2249c9a68cb30932378a659cce7198632f2064ccc3019232ca661c5d3198533ae2e985cf1a3a4fec8c784ef18a533a634386890b3d333634486049987048427c4c9589425942648c60b19220d0464a8477120a24444948d6c992b01146944c918c16335c647c03f01920a7423b4c8d99b61264647495399ba37bc6f58cb32c8a341a494c5d30b9e02b434184ac9237174c2e785d118d6122462948b38ab6146a451c5d32c7e13dc184c9271235052600f818a815f36e40578149061121ae26384af0391219e2e996388613181c2e985cf0a8a2414487890710b2244445f8927269a13dc18484a1094e129400180a1015a1794694886b10ce3632435c32b27a1219e303915d1b3a17ac2ad8633231e0c9c6bc85331df2193c85146338b9e17446354545a78e11cc2998d40861336343038d910a8a18ccb1283091a7918ce022915d1b3915162e785d10ab60dae0e484af18d507262e985d118a105260578db90bda181c0e48149007e457423b890510b224449a680c91a7a34cc69b858d0ab614f428d41499b72181c0a4852d06131414498890b08e505260e48ccd098a052215ac91510b2247448284a7000611da0a4cdb9015e072466685a90ba6174415a934d029214e48348907124e13dc37b8e051bce156c175c53d18b50ad630385d30b9e245442c8929123a241427b84770dee000c2539650829317b42e9814909ee1bdc7028d192636379a0a4c5ed0c0e174c2e78925124e244448384770006129c0a484c11bd64c6c6ee41c9815e191c31181c9098a335a0e4c607008a11dc4828911019212fc6c840c98ba6173cb1d40af9b7217b40648dad0c3a0bac482890f056a244445f80af19863254b1f80452c8632cc65c858d098215146478d13192102be4838927120a24442e98db32c7e13e427b8121015e33342608d36815f02bc03c8ef88293130468340af921e22fc2d488930c0e205c11f8239101a02bc4bc93751df21a8c03e8e27114621aa057c5d1120a21642e98483023a2444b1f86070072457448788bf10e217b4433895325f2020c16982d7015e1c7c0e48c8d27a20cac1848c8b016e02d46ba40af91de174442c85d3090622fc14381390c0e206440b8813047e090c05793d1065e1a7420788b106d618cc47483ac815f174442c85d3090622fc488963f0c0e45749e882871032205c11f8243048e0cbc34e80af1162215c0a488b290cf0474433895380fa3be2433c5d110b2174c2418287122258fc303803922ba22fc43885ed1032205c11f824325f2020c16982d712a64f44195869d11621c7c433801101423234645830999c60c2466e4c8d9a0a340c67f90b719e5322e11592689103338c664931b19b5072648788bf039121ae29c816a86d71c7c1b542eb8c0e42ec6618c95008a433215ac90b12960bac6618cbd0a660ad2175c90510b217b430385d30ba200e48ae82eb0a6614e47008d11263658d46f142eb9216252c6d982b51b4906fe2e985cf0b1a37cc85d8905122258fc2538e19014e131467440c99b7236b406485ed0c0e174c2e882eb009e019c4358473120a242c42c8911125e252c241963f0a0a0ad46ef8ddd1bc60c240df45458a8a442a435c2eb00ce013c06485d30ba214cc29c852d10d6241442c84831a6634046ef486ba78e43346a08cef1a7a00fc0e7941f19990bae064963110d624149e390cd20d200c41758cee90d758c40df804905d7073c17543098a8a0c22175c66d013d06fe0df8d28856b173cb2441bf819258ccb108045278e243c45f890b1296257c44988c100ea181c40c85cf047e08e412381bf024a220443e887f118a239446788a103920d3464586a31df233e429c8e270b661d2c10585e30e3e05bc0b5886b00160f6c15a82ea99174f1c48788bf12f233e20e4c32f27a106fe6898cf8819358c403a86071032174c2e78239048e20346a2804522ba58cc9e39621120a243c4888893117e2164645861d1c0a34540df8d1912f20cac37e897d110a04944d580c9065a25142538d7d1b9a33f46fa41bf991a17c42f785d30b9e17340248151005e02842538df5016e02fc06080bb19d635f40df81c905a6027a68ac5d30ba2013c03384831bcd322e6a293c7120a216448788bf1126244403a85d30ba235ec68a8c8b009e019c2418de49917181c022915d1c0605440248c8b278e242c4a589051222) (q (ReplayFast.packedGroup 6 0x169c4358bf716ae095c614902f18da586c48f8305134e2f7448092210872310264cc26309e1226e2e785d109ce31ac00185bf0b9e174463587c10a4a12bca3e872b1135228e2e884e711462d5c6a780030eba31c42d885d100061d74638873b102608fc40687df134a26744d388a711d624049108c41087210945ee8c292c264b3456790d317ed228e27385d11a9e2a0454185cf18d6228c0014c95a41231aa494c6f71b59228e3af87511a862a0454184af241213ac245891c89cf139c45185cf0ad631d2451c5cf1146139c244810f15a215b429280030e76205c2e78239048620345918c95182e0f4ca34949300fa05945d893b912522d6264ac73b1672571c48c83c707be51a403e8bb0990f2a14543873b0c3e127c2b68075164651a41e983c707b6305c5d88785012e4b7a590c6210c3e1c2a273c4e7095e494a273c56b105e228c12e84e90ace1454001872b08e2139c49881170226095c29287fd233a2c843b3802f0c3e132c023849e9147228c2449594964317c4301876691474634643852500061cec40b85cf0472090c406846f0ada15ac2448b21150a31d459184f12b8e350c30f849f00ea228ca344c918c3e1d9a646c2150315321e001873b102e173c11c8243101a1cac590c56d0ad612245918c752576433c59c8bf918e6305c1e994930f1e05944c6899716b2233c4718901213a2ec4ab4892998860fc4893491b88de1884666474389161b9c319c4af09d516ee0f9802e8b6712d42df86b7098d141612b84e50b4d032613c90c4815f484c2314003800636e42e985cf0ba203242dd80af18d6314c319855b09d61b7c639856d0ad62c8c63a87410a0a16cc63b46338192174c2e780af18a61744635891b05d713ac276882f037f09742b340af8192000c6dc8633015e0bac27584ed1052095c2d340af8c6603240df84eb019218cc0df89310b7e02ba0dfc5bb000636e424b8499197e185c29981bf1c2102be23886330b76032400180af1b7217446438a8118e2350c3a087431a9e2c8424b89290a663842590c5d109de55742768acf04ba045c6d685d10aea2c845fb87af093a19d49df8baf2bd6304c03e82a51931321e23885130ad6350c5478741152524c627584ed1052488a44dc59f0b4220a493a46338b7636e42e985d118a218cc62c8741113521ae0fc91e88c6716ec06480030ba6170c5a885d118a215b42e885d318a22c640b2856b18ae18cc39fc3d9087a30d22ddc0c90ba6174439f893110d631446268c590a1616ec662486b92621cfc06485d110d62a0c5408c5b18e216ec93c91b892a716fc2cf486b815e03244354931819202bc2e785d110d631aa39fc0c9015e1cfc435c5d30b9e15a46268a7b18ba29f424484932946144c6a1473f8192000c0578db90ba6173c2e88a8318d631445408c5b0ae231bc39f886b1052350c28682eb0b4e095c276486b8ba2316c54085d318a2173c6358a830192000c0578db9208613ac12b848b05d624a4435850d0b4a1a1c3024929800636e424b849905d606fc65f449389d6410c2ad849304ae24742d34925a94613aa48ec7c50f9218121b5c6df208503262e985d106d612bc62880c906d612bc2e9889b8ad6315a064c36b095e03240018db9113638442e985690a66313244dc36b095e12d42378003015e36e42e98a6f02a215a42b68c4d163214e431983db07a62e7c9548c0c8c67205c11c8243101a4e0a1b5c0c900060dac70885cf0c6636e42b4853318b90dae2e7863306d61512433c4c302650dae2e7836b18ea2a14064863308de000c6dc874118ee15b459188670d7e212ca84880490cf173c63985050b6710f46214505902e08e440683d90f264f04ab44483821e13c21b5c56b0c6503262e785d101920daa175c499092e32fc70180390c2e4572064c56d05d6219c28284c11b72185c00185d30b9e174459180c900ea42ec68d890515a2246c42c8077090616ca064c5cf05d62c8c433850504aa000c6dc823904862034064853d02b231742908539036a226c4ca856b18ea2494a3783c7277e305a064c2eb0192219c28280bf097a095c12a891c90cf0bac2e985cf049a093c6298867123b247448d84f0924b205c11c8243101a417a48ec82f09c6159a433c2eb0ba6173c629824f0ab613c46dc853d0ada15ac2e78c5d18ea1d0463b85c9000e10f4141450585d6141429e95c70b5236e42e782390486317429c856d0ad62c8c63a874118ee17245ac8867036e228e1e3888187a6246460b4867847e08e444b88a1041116ce6f28cdb093a048465645058a0a0bac064846f000602bc6dc85d30b9e173426085b30a5a380c6438ce3150a314c0a884b310ce159c0d38049025e32e40908ad090cf158c27282668b67152c2e78c5c8a0b36e430b84c10b6614b42828931121641a423c803f199116ce1758db90b9e343429c85458ad23172175c0c9000602bc6dc85930b1a11bc2e985cd0b7e12bc2dc8a6f189a316429c852d0e82380c6438d0d18ae05441c587a90e7244cc30242b5803200ac0c5429d802a54820a8c6370efa1812064c4b50ba6173c2588c52800736e400186f70c16219c4518925124e2164483934d20d211cc86690bb0a6614b401f8c8d12a613042a240039b72182c001829d0a6614e42968e151a3238140a8855b1bce4d3442c80c9120a37d423b803f1929) (ReplayFast.packedGroup 6 0x1d3e3a787590c0937be127904c9bd7172c2684de78ef60f126f2c84f037d378e21787149b671a2c6d94ddf8c2e4de26eec71f06dd373601f8dcb8c1a18b46e44db9903e20bc3894db3a7de0c8c05c835e9b5b1a2c1a086ca9b4b4b7477c4d9d9cfa05aa6c8c0430a6a44fa6c6c195210215626bec6df2abd35ee086835e9af3043c1b54d758d160d0468e4d6d909e19bc8a64d4f8d7e212c89d4d47833a514a5c3cb8702d535163c2948c9a831634ae34d3d9fe23af41988f9a9a6f0b3c8778069209934ce2d792f49a430c8408995109a330cb49a44d15807e184c994906a856304e4144871f028222c442b82b11901344e2fd85209a2309fc0ec90a69a1b175c9164d079096341635f90889a0704348c94d018986169267fc731070533e627a936299eb1c740a1933099e70124b1b488b88a2064c4454cef98c2313427a8aca99d721040f085af1949339e07e95ba99c71dfc1ba83c499bb46240ef92b299b7232c468440d901e103266bd5bf21d9334614091b0999b01941ae4cc990a6506a661c09b2a8132fe02a860d271d32f6ad990ef0e2532e619080b92a5132ce1ee938c995b0b5416b8e5899433cd47b44c958b1e146a50fce2f143d321eae38b3898d706e4139924a98af051cb17466b905e406c1e146618cc219ac3024c55a8e6099a628c4c92bea1342440c881266d312e3518dfe981b18347354b1387ae2c4a595cb2b07aa312a5a3c5f30bd619da590c4d50a1125262fc85f10ced250614895e8925311640d0946b124b1dec1e048a386e60ef2440c45d168d205e13982751539204e1e482a51ed12036316839d05ba19544b088c102720acc005836c8e7f0a2c05288568b77498485d4509ab9a4f1a282c619262a573a25dc71d0a110b162d589a8848f16b49314243849a429a11fc941127108e622d86e9107106fe5748712800706fc2e985d118a215ac2e885d3037e314411f8b510976000c40b82390486203462b8505189a0b1439d872d0ada2c6412394dc8a8b16fc940450b83ee16ea282c5d10ba606fc2b48c5089cf011cb2342c58ba2174c628873b102e08e4121880d0ad215ac2b68c4d0ece315c58c81650e7e524a123c3c707a62464606423f837e174c2e78c530b82091c0df85d309a208fc2178c22847f17442e981bf18a229bc00185cf18a62c8425d8a71258e18143c081ef102608fc11c880d072e0b12240c4e70fb90b1634c873b0462374413b827b0ffe2c6461a8c590fba26744d388eb120210342318363078e0f2c1e08c0c848f06fc2e985cf03fa204c11f8239048e031407980eb17b22b241628699098e120430a832f085e308c875840f1af223c4114888519ea049429a90bb129216d2240c1fd0b9e35041148cef0a6a010c2da894908f50b162e981bf14de000c2e78c53164212ec53892c70c0a12042e980f317b203bc07085cf18a64b1c0f78a7114de17446288d47098646942d0918f0a2a308c193802f1a420b141828bf28903031400181bf0ba6173c6298b2103de12ec5388a6f0ba2314411c8247258e038407980ef0c0a2f6424084c30b8646942d0918f0a16145461183270ece00bcb0182c5186a4a9c5f94481837e18942e885d318a24f1c24789051bce216424044bb800618846d980030c3e24a40df80030c42187c2e9870f18a9124e427884b0ecd06fe0df85050926208440e8003102e17443d1927f095e48243fa854909d6410c25d8767049e0974089855b2636316c5ab857718de31c487a8499002e334496583c729f231020dfc4930a8a228c2e785d118d60f1c410881f091215a42b681bf1646571c44048a38a8a1e2428284931042000c39d88170b9e08e4121880d0ba231ac244856909e2044c08b878f190e265c3b3890108c6213462145458926000c2e787a318e9141628280030e56124c410881f0b9e17446358489037d1416001872b0926208440e84af0975139e9088464897713ac2829042837f06fc2784493800612ec249872b09ce122417544e78006124c27385cf095e1d5c62e44938a8a12ec2738003114624942a48a7b192a350c2578492992b139c00185450a92228c310861f211e318425780030c4216a439d8813047e08e42e085bf09962d4c6598c64991f193c7bd492588e211bc23689249147151427380030b9e152462e45458976228c2e784e70a89228e25d889b895e122449847fd895e49da25dc7fd09ce174462d8a811506173c63580031136537c25784c70c42350c93a84ba9137173c2e88c6b095e173c2e88c6b091624c225dc91d0c0a12ec2d247fd8ba2139c62d85cf0b7231aa3edc3cd29f1139e451878909ce149400185cf0ba231ac44d87db0ffa2d5c59087670c42322625784c696431ca439590828ffb174463885250b9a16c464487fd0dbe585459087668ffb17442e78c6b102608fc11c8c6d18e21cec25793af19591f6e27385d1113631c42e78c6b11461e2429280030e76205c4098239101a16a465086990ffa1f6c394872b1346264464a8b57095e169c4358257185240bc8e4958b18da14bc3c68deb0c96323a64ac7290b9e174464a4ca189ce174444d8c710b9e31ac001873b102608fc11c8ca10c3e423c63685a9095e17042658b5719670314656d273123d32862d488a30f121494001889b09ce174463885cf18d61cec40987670e521cac25791950b82))))) (q (q (q (ReplayFast.packedGroup 6 0xb12805c16114fa11b42388b3910ea2a4479f883d0f6e18042f78161048e1d9c227846f0e822a0c4db8a87058a140447a900b200a256426d946d14e24cdc5464f3f848e2a5229dc247152a07f40b092730a7624d24d3c5d3279124d60b08a7c8a7707f430085ef02c2091c3b3802d003611c429d818b14d114ee0b086010bde091c3b38a910a7620f43db87410fbe269c4808935078e0fcca308a66926b1d0441e87b70fbe267442dc8eb25da0d8c1cc453b82c218042f782470ece077c3db8a91107a1d04b0d87df133a23ac97689a5114e268c4c8893502be526c29d81bd223609b40a38e6b14ce0fcc0e7803f014a06b4145846d235a4cbc7208f3f00ae216c03f51ad95220b4c8908df70c8e26dc3c64ee98ba2534a4a9c64f2879091e4a98246998f0f644bac2732ad11c0642283d91f3d091e5438247152226dc35f87bb0b9e212c202844f08de131c26585a90b9203147748845198e227c8d68954848f2a3454392b3089e2a440b0846d08e2173c3dd89b714fa51b44aa8959103625d447a88d5259647845288b39150614041238700a3c3173c959946d152226dc4ac893d12aa25d444a816114fa4cc454187010ada279c1e9819323c11c06a3289fd14e211bc9b184c713a21a6438053318a025222965c6010bde17f42fb846d08de11c4931934d148a274486a8305146a1b2417584c7150616a44d452c988da4cc2777c52d1ddd05860b08a90a46b001c6bd51e5909a47928a7c60d228218ac8a7416182c215a454141618ae605844f3522387b25152893c19528a905860b09235113223ec8939223108a4ef2944c84507b2118a91ac1610eca065423891272446355c0af918ca4473ba40b0512787b23ba282acf8b1e2e0cbc7df4a7f88de11c44aa930d0f6a52324bdcf8b1e2e0cb4756457d8872299a0b0c57302c227f42be8a870b7a492a2bec9e7152205844fe897b151a41542e789b7030e2a5441e92cd292611bc23885c70aa21cec2648a7f01d62744a3582710ad22a0c3c78995127a09242be92e6a0ab0f1c1ec8a6717db214c8934a7f88de131c34c9055244525ee0b089fd0dde171c4bd49b788da11c43b78771259525ee0b089fd030e2a34a368a95152220f4a4989e708e2492c2a88569150e1cec54188750f6a1dbc4ab8991295a1e3a43ac5d10b9e29fa0b0ca9513ce2a4491a89d102c229149a68a71020e1b5c9644161a46a274441e826b259a26dc236846f08e2498c7358a7107b254442e9945511f623fc47b88f900ea226445388f511d625c46ab816102c65484546946d259208f4080887512f62a1c43585b90b3e296c9448827261a09542b3876f150525ee2d7897b252e082c3518becaa4307f4237847122f60c0c099921d018a296c435927522fa2a1a91ad2cd08da51ac964881528da2a3499b8a710dae291473583d9287e48d4a2a551187b25182964c83d04d64b34a49846d08de11c49648a870b724a242cf81dd04aa209c3d985672af62a0a964c83d04d64b34a49846d08e2173c3da81e1049250e44ac8a510ede4b22a35c0fd01f651aaa6fc3050d463e62a6ec86b14bd534603e81baa9674f3471d53c98dae4f22a56c3d9244533e63678cf8998f27f46638a5aa9472a8478b4197832e21caa49c44d08a639ac522548d950e51ce4358a5aa8db1b3c368946b94e2498c52254658b9227f29a8d3512bc54f6e16b8e56841309bc0f08208a7831ed442087dea7730b848ff52b1a5624bb29c9c0d119494c6612d88388617011430d830b27b540e630d94649313185c38f8c5711c226249c9496f8ef60efa490c8c1270512b643084728023004449084ac88ff051c23a8905122224bc42b84a908fe4c624b5c6130cfa1aa44b5896f1222243481c8476a75f184c85d53838c6255f29bac69928d94d8e4a980290b9203ac628534d88da11bcaae533788da11bc9294e6b9cd6434c5335275a4ea2a52998c09b093d4ca62e284c6a63703d4812523d84e248f2735ce6b14ce10ec4fe52238876299a8bac3b5059d39ae5339223087245d21f3c27f07ce067473583c0a62b20bc1ad5175a2ea18042f785fd0bee28d297ac27f07e64daa8bac1fd0052006c07a89d104da16a4931846d08de034453880fd1d623abc26a8127084a21fc52d88a122e93ba621e8a669d3f3ba41728e9ea59b11b42388193032a4b2e52892c996722a0a911ca670876488a959ca9110862a3293cc5690f0d488e53380290036488c21c80f4a4ef3e24755832d1e2949d64fe85af150d49ce4fe85b114f921a642b88690105254e23784710f82254a931c6eb08da11bc08c84f2a4c319bc24f52538dbe13aa925c1ef2511412e08c904aa4671a64263522d86e22492911c46f09910fa61f4877b0782093423551298ef60efc89494ee927f24fca6852138e66146a908d031250d47a613b92c8a39309dca5951b99ad208c28d8c017002a086c0fd518d8b8a15428aec8390b32427289dc6211c314316b0b84faa13b58a4290508f817e12f2840c58f0f9d41ae2cc8550a0bf1a143438838a05f54c4a564f7b8d8e1ae43024f358b96314273ec35124664fba735c81f214d386687286050d16413220ec3b708393856310872b0925384640e87389c0b07ac13c8267026a036c81b4e038b1a172a700c6850d16460a6fad29908d220e218ec31d0dca460a6f9c72b0a41) (q (ReplayFast.packedGroup 6 0x211c8d1401b805a299c00d80d50ae215d401180290c0217bc2fe85f7146a279c9668a7d04e655a447d88991aae059422189fc805b006c30085ef0bfa17dc21c8a34803715bc011802901aa06ec00d83f507c6299c528827322d21de200dc1bb01aa136454185d10ae229f4011946d292615bc19586ef005217bc2fe846d08e2006c3ae86cb152a20fc3518ff91fe615542978a7f112a06e200dc1bb01aa15c453e856f035a008c014802d003611c450f8e2f0316580c533884718d506ee06a857114fa15bc96681ad004600a4016801b08e21a9c0dd87a5143e38bc0c5960314ce15f613991691aad06ee35381bb143201d42be46a781aa01d42368e4e8afb00a48f1456f8afa279a0ddc1bb01a9090e1678f808047035401181bb8cea0b4c1fc802901aa1e242368fbd1f664dc478b40238d4e286443a8243151a008c53389d101aa213ca704023804617dc167846d0ade359488e8a51148a0a940dd4779805248c22b7c0d50cde11b42be9506837700a406a846d08e229c48b088d3113223949748a830ade1de42b389e7031a09cc0dd46a7823a1a9c2be910890eb01d4353c6a71519136e47e845e848703541f1824315190fa619e92988487090c06a8d6d0cde44847638a188487090c2be8a8d07d2136c06a43e993a221d413a802900ea279c96693268487035453388511cd60fa4890824302c10fa61f4867501a90fa618080d514ce21443bd849d0f620e341f449358ee64cc243ac0d508da24d2014c0290afb15d406a40298052279a123c0c5068900a643a80d500520f1caff857d01aa11b45338935048d21d643a80d50cea26dc73583d5143126de014857d01aa0f1c89094e702c121d62be846d093d1a9e06a846d24c115f601483c701aa57fc53383d50136286226fc4d51e8513662b580d488df2124acb424787960f545034029848e00a421c8a6707aa0354b028a18848f00a42be8247035a4424014849d01aa0f1c236846f09be1dec87e82a309b213b4275825d104224941c687b089b327440d6910900ea291453886d709b213d48e68a8c89bf442401185f705a20be2123c1ad2212127473583cb28fe2942014c247035a0f1c01485fd064e21d488486a71cd6137c1e58a50934703444abc3051d411a9e06a81ad10ea442433a86a7048e00a42fe83270c0217bc2fb8957146a296c1828a4492af03543c4846d1f1a3c2c9b88f9690eb03542368875126b19d424f487594321a9e0d683c701aa00a400d82d307aa0f3c8848e6b14ce448442890a7049a09ec0b080f5138a27cc51292a309e732b465044d9920647cc4cf424789b20f2c528824709b20f1c13980d5086248b40c6847108de21ac2368b3910ea2a1c54a82eb085e27f2175c44d03c21a9a123c4d907aa0f2c1e380d5048e498c17580fd1496283c15b837112dd0bae26c83cb07aa03541758a07138a19d496442eb89b20f2c1ea8247078e03541b8896f056e2862123c3c7048e0bac07b80d5005217f4236846f01f603f451f922d06e213ca26dc67125910bae12380f7078e035401485fd08da11bc26d89c1245a0dc417584f384aa13cc414842d2365136e9a68a4505d7041c5384247947a03ec08389c5269a292a0b0c77b078503561238a5b08622a544ab893515221d0441e82eb0ba6035430085ef02c21d9c123846d08de11c452d9493136e21ac54396112002267453f84db2011255e23789570b5248ca4abc93515221d0441e82eb0ba6091c237847114b6524c4db886b150e1ed43ef89a3133a264453f94c50dae0f1c5228e6b079a0f641eb8a5113ce28641b882b7141924fe21785ca8a0347642bb42eb926a035430085ef02c21d9c23885012022149c29790131dde29c40b0846d08de11c427684eb05d6095c12e88290aee169c0e781d1158e172a280c957126903560b080d514f913662128a6681ab136406a900a89b3035479f86010bde05843b38247152200a4236846f08e2136426a893f0a021d04296853914be29dc77884c92aba10b4934450181aa18042f781610ece24fc2388501203124fe123816108de11c493a927329b9140630085ef02c21d9c293893e89b311b423884d90a6614b480144d988da11c48028527200d035606a8a95249618042f781610ece2a442378471150e1324114959c81ab091c54880d50e8210bc52f40d58c0217bc0b0876701aa057c2388a6881ab11b430085ef02c21d9c2388501200a38240fe85c11e7e11bc77a822b1d82132c053803f0d3213640d681cf1cf2048402b80d48a03170479f86010bde05843b3852f0a0211b426a822d1dd91406543850114e211b4237847105d62a0a805c161048e11bc23894730b953cfe30085ef02c21d9c23789571fa513660018a9102c211b423784710aee0bac54a883d136e2a1c53884d922ae58424abca910e822a523c7c771079a1e3a49fc4710b133fac2968fde8a770f5caa944d7800e1c42123c2470a7627f2119c2332059091e79f816109ae492c53e8a870b56091a26bc16114fa16a42e082479e7e2a443a0911b20161edc30085ef02c2091c3b3844f08da26dc5438a510b9e079c49f858912ae2a3499b8a71235a136c26b9000a35b20f43db844f12aa2674a584957936e20f4a368957132215b4a6283d313cd24fe3a0883d0f6e24fa88dd00b1e7e2a4449a8a83136e2a1c5289331047e) (ReplayFast.packedGroup 6 0x1b5c42082eb11ee06344aa8769148648c45114a199432273a8b3d16714b125f61d2921f23ea221452e897d1365096612c82512bed12e626484d109721b2a8a8c5c103de4542961c61d0d954b062e080e1096e13226b3c06f1acd4ace334865f0c094aa62d7955aa3ab03448ea5157a2ae08c2950c1eb04614a6e06086950649454613c9150a517045c01751478846099c1a89146a4eb13d455840018002002c0b6508b808a0b848459038a0c74e242424de5a5e2130443549358c2e418a32cc82f10421ec232bc0df0261176e32c85db0cad18ee31d95f2847f08fc49a401b8036379270cc01b1c31381600d8e04a277006c89d474f80361d3a7bdc01b1ef549ce00d928a99e7006c679466180361982273c01b09cd247600d891c82a3006c0a8511f8036447a285c01b0a1506fe00d81bea4cf006caf741eb803607aa931c01b2bf91dd600d8774a4c3006cb0751eb803647aa92ac01b2a11199600d8664a497006ca404e4b8036392a919c01b28e148c600d92d2a45b006c95451f78036552a8f0c01b2aa146ce00d94fe9a87006c6a151ad803654720bcc01b02f137c600d8df09aff006c6bf51a38036499a8ccc01b25dd462e00d92de82fb006c0be516980364b0284dc01b2135439600d90e4a2c3006c9615157803649524dac01b13692ba600d8ae893c7006c4f1482d803620b2863c01b218d1ef600d87bca06f006c81b419b8036066a0d3c01b034d00be00d802e8c0b006c30243ab91f623dc47288eb0755450e99680c2a243450c79385e7051e3b1c29c91208bcf179c46e512187223b0a46ec28f1d8e23741c8912091bb0a3c76383911d9d179e8a1828f274a0e941498285052212642f382a51dfa3dd47b38f5f1ef23dac38f93cd060e453a2f3d1430526455c2f38f231e2a2374793515785260a3c7ba8f671ef2237692e910f2281179e89e914320da0e941498285054e0b647d68fef0e3e49749e688dd060e179a8a1c28f07263b1a89ec28f0522448e7cb82d91ebd448676182d91dc5446e21e8a3a93d7277c2228a53220e27aa4efc6030be217fc2fc8a23220e277a4b7c293051e0f8c4b7510785260a3c1f08a0ca0e70e941828a47220e10bc06a842513e229348398a48a213184c85f5107948e10c452950fd82821c7c8fb5007874a0d1c149828f0bf20a44803507384de16bc67583311bfd40b61399326a0330a44a2e5007877a53bc12a88270845400e49384fa81d303a42e3951e81d3401c8018293051e03a4809cd450aed03a60759007200603a4169843b05224046201899b12f5402e2e384d09897312c26550098b463142803c42f01d2401c1d2828f052229641f18305149e0a947af50078cde0a3c763500590521c4a801c099257d400612c93189bcf0a4c1478de69ff309d4231430b8a4e0c2a7f9c841260133464298cd09f1b1f04ac14f81a8ee382267cc60319f127a630189e892f307c44bc4f3f87c648b264ac7331929327e64f8d269e071f04a554c0d8c363032778c85321113bbe307963c9ddb09d4ab448a38342228a74fc1f322790fa605a83e89b2f000c6cb4cdf8006337a73cc01b068e0e948914e6b88a250e2727c6032a69063e146818e9c5f00f49974ad988ba2b62711c26b2315382634790729aaf0cf4a6a4d5387b250fa67cc77f2a9122e639588b893d31dfc4f44cdb87964c2a656d16328b1312e26885c109792a56182842f14b12a462798efd1e2e0b6c7194a8daaaa3c72543c29113a327447c84a83830e08c2074c0e914652a0621d8a2894ff184c3524a7d83ce4a8253bc2911e1529c6087904294cf0a4c1478193032a28146a28a1293cb0a4c1478d45150206340ca83bd07c2279252fc3df05f9296e859834e94a329540ef89f684671edc420930104664862525c9fb0b5e2a12522c7b30f6a1edca8d4a4391ee233c47f845301f609d44cf83a7874e092251fc5ad0411289642095e3244226ea4e0c9f501a2271a4a0c0c51381221e410824f214d102619580270522006498d43a5948625045378887142e28fc54586cf0ba60a4c14782910f2a4c0c1ac89cf144a20bc410882901ee095c127929b0846293c52c83a5297629921d2c45105260a3c148884704ea3e9c7c88f6f080e10241d183a521bd28fe147829120b1221e521828f052241644434a3d9082578a443ca430f2a0b4c4a0828f052200645378a8b139e28948548f1d1ede50b403a914305b22524200888714c928964e78a431282286627a8a6e8e07211caf188fd12e623fc4428275051e13d4367907b0e0645dc16f8f0292ff566c4bf919883db0a4c14881ec941f2a144fd85ad14f5281e4f68a1b1416280c5108a1504de312a4fec0d119d527ce74f8e231c41279e13a8cf8928304643758940847f08fc4d449d19d660cb478e49c58d3213424e0c6992a8903a6074957e936f16bc9e0440d907e1a8c3ee43ab881a0eaa06ac1f901a9090e16982428fcb210423047e38fca201c3f1497986fa108a48bc61b0469223e31c82f321fd21d686a8cdb06711de6b0089170ab11a9e3cc87a3107118062f093fe8bfb18b430782d90ca917de30d860d1e4517be4bc8041111d15be3bb864489b32104883846088e3006c3e387cb0cc911b633f942e837716b42d88c76837309bc1368ac481ab0a4c14887cd084500b6137826d139100a66a9845e8047))) (q (ReplayFast.packedGroup 6 0x28cc1d3843114b203440f183a7088e009c00c80f5074a0a444ab440984ea09b44fb43a7819e2a4a19bc34d1016578a122c3a5060a235c478834d102248320f1c0cf0b01064688d8a2881ab110c54040cf939e01dc06791cd1516033c2168a59019e03542218337032223fc8c38a648323110c19b83a50da203ec532918714b6110c19b87b7107e0e9436880fb08a6461c48089fb03be102c0018249074e10fa06ac439019f01dc067843b0322035421281e3107e2a2a0f1c1e315160e9436886a3048a29620eec6d10d46091206ac027003203d43e881270be217fc2d48a4b095e49fc26690750d95033e03b87d1024e10240ee80cf0896035452540cf885e16a41d28a3314ca296406782751082119493f88f72b722a120eec0770812049c0ee86d701aa170493f92090f661d6c3818a288eb7049c13a92190d32416a381c3a5052229541828ef91e211b5e5328a8504ea210423288f711d60e9430185f10bfe17e42178a59256e28d20eec12713f61f4422580d505260a4436b88070f6629143da8423145e07749c946d78fa2112c0f18a65066e0a4c148884124324e4c34c81dd0846207490344098fa217c42ff82910d96078c8128409018a2a2c1d286a3152a21d20f1c6030be217fc2fc8a34832f1edc03dc1df24dd01de0cb807b00ee28820cbc19714060e94149828f052206b48838a0503c627b4217817f14120c1476a8f0b1ebe3e240a0839d2bbe3e2c30c83931f35078e8838a0500f628840cb8a03137a0e941498027051e0a4400c81fd01a203d436b842507e628241828ea31d360e74752407b832e280c4de83a5004e0a4400c8431088e282407a89a313d901de4de89d904e2299c0108019013e065c50183a501f6114c14282910e0627b421d842f141628246cb8a3d060a23fc47c8e531f223c2c12488cb024201dc03d81e503c60ce443188bd2b891c0e4de827114ce065c50183a501f6114c013801903fa034407a8cdf0dae1094a4f8a088daf07f43e88a0b089633ac06a8a14832f0e944de80fb08a6110c2228439085a27b45108a0b141200b491081df11ee065c4ec8a670ba7365c4394197874a114c883856d140a284c2e881968b870e944de82a5138506460c88126874f0e9c4ae44498f82511a21ac293051e288c50689dc8867277403e8a0288534c1c78e440b9516273c21a8a64866f09b44fd41ed895e1332093c12703da2a2a093c433024e10c4222844714de28cc52c8a65139e09d41d28429060a201c90a88d111da48340ef89fa824f10cc093842f08862a4c2248a6e819f0e9418280fb147a23dc467834d0da61b5436688eb081623e44b888cb0f6e210413a828505a619cc3858699254e0cdc3ee80cf0c3248949ad4449939e29945198a5904ea2104214412793f62a4c4e78433024e112406a842d0b8623fc512843314c9170e13688a70b8628a453180d10b5e45f22e1d1f501a233ac5424449a39a112a093ca6f13f6049c549444182ca31aa093c9cf04da049c2168a65074a289447f88f7119e296450b81df2c162a6c21fc9e5149d049e4e78127004e006407a8a33087e112c06a89fb004e17fc25e83a501f6000c1498021051e17e4148826d01a23a847558e9d1d62135475784951a8a41cc15283a3141628841758a14887f112c06a8a2b13f229d453089fd14d910ce21c80270876006407a8425139e0e941488a3314b2268c4fd4429874a0c1443b846483db2864093c3a503da1b444e780fb0866049c5328a932bce4c2434c86a3018a551451941278866049c0f683a5152627ec21f842922ce28ca219c127086611044fd4433939e07b409383a501f61b441488a6513f6579c98484490d3203148128a32824f273c21981ed04da049c2e180d112f9170e2e18a32824f07b421985c30ba609b41d280fb0dae049c43e88cf21aa10f4514830514a91b5e0688a328ba70e9407d884723aa28ca2e1c43914ca07b421ac3a501f61b44af38941261110ce2168a3303da10cc21a83a501f603449848431084a29aa21ac1fd074a009c148801913aa10d421580f5137e27249ba91d0886703540f685c3085a10ca2e1c7d1080a0e940f686d101f649f421684370b5e03540fe86ef145610948fa8a290e06281a219c83f074a27344df87b50b5e1a8c4bb89b283db10cc0f6842d14b107b64e7843303da2a2c2e183a501f628cc52c89fb14ca034406a826d23aa487c542883b1082211443f81e115262a3c45087c304161afc2d48a0f0eb620122e1c9cf086607b41d28a3314b227ec06880d5085609b490f8a85152621fc0f08a4b1142584a21bca2701aa28ba219c9cf086e10cc2c0c445152510ce545843714de07b44fd843914ca077c1d286d70ba62894219884111ee290c9864437939e07b41d28a6f146627ec182826d01a248548f9921e83db10ec54589cf074a07b45498a6f086e112452c8a33060a541490a84a111a2170c47692b7150907b60f68433874a0a3c53288412bc623fc442890300ea42a41478a4f00ea285c3398a5e83db0e942298a6514de21042e986d723ae578c47f88f711f2221449188cf12e2240c91592152c1601d450b92c914b210cc0f680d514661ecc542833112aa4a5c2c08a42a5930a3c9868771151e19c417d51f5889603541d280fb08a617c42ff8a2f13de28ec5158a290b9e1ed40f0826d2442) (q (ReplayFast.packedGroup 6 0x2784152910720e5040e7458e9d1d020b541c8897a81ff034c06380cf0022009c1478291003203fc21780f51d163a7475e82d5072625ea07fc3a5051e29544f09107148e204c15283931ef103560a08011074a009c142828f00321c7c1b788df11c2224406a80f5045e07f40b3816b052a14dc79040d59d163a7414b82a7115d034e06380cf00220e944e782d3052600841478291003206b403e809f1ca6395c7198e43060e13cc14b82a707260e4473490fd1c55031e06783a5139e03ec016812709a60a4c1488a3b144e10dc21784250b9e27bc2048a2919d616bc0f08841144a0bac06380cd26a223fc47c88f512e246848ac89b7062614c438e8f89031e376a067c011074a273c01682d3004e0a3c1488019080a034c06781fd089603d44d180d500ea01f421989df07e60a942798efc81ab0a441d28011139e033c01380d3003207f407a89a3005a101422582d300420a3c06a82a51c86027c1f984011ed20f4451c40d585220e9400889cf019e009c069801903fa03d44d1802d080a112c1698021051e277c51181ad07ba027cac240cf81a600441d289cf05a600841478291003203fc06780d5060a3d7c7858e53054a0b5404f8f8b220e0fcc52440d581aa27ba067c011139e034c07f83a501f609d408180c5024a220c44288fd066e28f406740ff874a0a4403a807d01fe0a9416b914513bd03fe1d28293051e0a447af8f671dfa32841828393072203fc4ef410381a600b4202845d089600441d282d30526008414782910032040c7af8f671dfa390c182809f035a05fc4ef8ecf10260d941c985ef1ef1040e0698011074a0b4c010829100320a940818f0b1c660c1404f81ad13bd040e00883a5054a273c13a80d3005a0b4c14980210522006416a845f11fe23dc4758145013e394c72b8305080e040a0a2c40508ba112c1d28291035a441c0bf89df14a60c149ba92b7046629342d491c881a700441d289cf01f600b41958439088610240698a0113ee289447d88ff11ee231444288cf028a049406295450d321b0c4ff86d12b260d3c32382d9224105161d28293051e455403e864713ae441c4f88813054a0f241c9839105d23d9c07fcf791d9e0d942f740d381a610e453240d3939e10e4221840900220e9406995450d3203fc3db92190b62179c32386c315161b44ac940ff805a2a4a069c9cf0872110c204802d152603140ef8011074a273c07d8453050a2104512922f194a23fc47b80030b62229c44288eb10e6081c092921d25da051401a805300fa0c340b68857111900b6222802d00220b4c1d28021051e0a4400c8431088e27bc4fa83051ebe3c2c15282d701fe27c203bd107013d00b60088027051e00640fe8445087a10c407a802d00ee077c52889c7144e270406992a31d3a220c16a84da80ef004416983a500420a3c1488019088a10c403b89bf138e0c147af8f0b0b860b5c07fd107013e394a03bc7d1088a10f42188077110a009c0fe801901ea004416983a500420a3c14880fb01a6268c07f81911dfa0a944ef81ad00fa078e04f8e32832311143e880cf11ee233c1d280fb051e040c1a5899f061e1b448cd8a370d7e3dda081c3a501f622142298293051e0a9416b89df144604a46a28003252a28b207fce8b23823a72069c3a501f6009c0fe801901ea00441478a2713824a8c4d582d71d3901de01381fd003203d400883a5051e23fc03b80fb019e4a8c06882451d3a295416a845e819f06448b5845f079227aa03bc8ff11e20e944df89c900ee271a008c3a5019e078c4ea843d0862111c22289c9138e26ec4df826f03be004447888ff00ef45bc906401183c6033c4ea8431138e0a4c14788a7127a01dc0088365028e270c6a2910712de272c4dc92e713a501de0f180cf13aa11144df83a50862271c182829305223e22008c28503c6033c4ea8445137e111c4dd82910526009c00c80f5087a272413783a50862271c18281df069a040c07f801100ee034c43188df1186215c45a828f04160e7c9ad829f0bbe0db41d08ebf073a3d921d0c1e3019e275422289bf074a10c44e3830505221ffc7cd439f83c6033c4ea8445137e0e9421889c7060a29da105c28f05221a641998efb20320e7499f82b280ef3a24751820702be01040a0902710ae3a9c45a95c480230e941a680ff020609040f180cf13aa10f422289bf088e26ec21889c703be0c144e4826f004e006407a8077050a0a441e3839307be117c4e188f90756232c1b2836700223a2410582071d520ce4020915b135d00460f180cf13aa10c44e38445137e111c4dd81df074a10f44e4826f078e117c47b88eb241a1ee495b89cd00ee0f7c4e1834d04820eac1b280ff02060c1409384d3050a0a440698011095e3e3a1a6c1e3019e275421e8445137e111c4dd8431138e077c1d28305139209bc03b8453048a0e7c1e383f707be117c4dc89c311ee064c467824910320d321cfc1e3019e275422389bb0862271c0ef843d088a26fc12283a5060a2724137845305260a3c14883a713860e7c7b08d711f3a0e84124439f874a114c1478291081609241d1839f1ec5102e14782911a9a0e746b943a783c6033c4ea8447137610c44e381df087a11144df8245139209bc1d2845305260a3c6a283bd139606342e8824883c70e9c0f1844713f50cde18280fb11ae23fc19b41e383c6) (ReplayFast.packedGroup 6 0x19da295c00d1b4e34fc9f68cf0897300dc9af420b8bae17546dd84b90e3e1c741054529806e4bda283cdaf11ce0b949af44f392c6260a26dc00d1b4e150c2a487a71b3e44040a1852f2715133635987108973428c6dd44338b8e15da1d3c3331541078e31083a6801b10cc6d78d2b001a0b8c30781e30a4a47f221fd3471b7d10de01b82e10a0910ce69581e30a4a186c8fe800d05c212746514409a0d2241409c81410811102e0d9922888131c7c92e861720d248a448583d326f90e7e19793c2801b00346c542538e2e0062006c3930019074e1028d90801b074c2eb85d9001a4494129849e84cb4e9c25e425384a6078c2d48551268e15c4006883504ca17542ec82f10c720e7c2648c51274200742a3439f8c72191c14785a9073e131c876816b0e2e34ac6dd8cfb054618640f1852520d25064482890b0272257c6c2925d0e964de43eb89ac873f20d441185d50bb202dc25e84c30e222d1a129c1d303c615c400685a9106a208c2ea85d90a9a1504129839f05e21c4426384d1168e4f721cfc00d03a6175c2ec947a84a7175c2ec9125093e0a3c415883105e218e4876839f02d5074e00682a3093a01640f185a903a61544177857322220124032828f04ca094c09a80df054d074e00682a3093a36bc9ec805900ca0bbc0f18573051e16a441a82650baa17649a3854119f61024023809f01be03b4017813b03a6131c9d084bd209a17cc8db41d391ce078c29284c303a634ac1438dbb1b0a364c834871f120a453c68b86831add10262d4826504a617542ec8c51002a04d404f440780862e1a006c39300190eae0218e0e874f1a2c3ff833f0d950e8e09085ba874315041cfc3870e710036006849d1aaa34ac65182d703c6149483691fd1a550d9630c93d2854f05ec01742618e3a1c7c1308d3e852f175c2ea8dcf1c16381a130d3471a5900360068daf03a6078c2928d2b05b247f2105c20b1b0909162b885730805078e0f18261177e0a5c02c82a31b5e0a9c17d824484c3078c14b8059054636bc6c582dd048a098495281e3052e01641308daf1b160b74122809d161109860f182610bae1d742bb434d85b234aa189c6630c090c1e1eb9380852f078c1c981e3072e0a5a122c245174d0a9e15193eb05be325a122c1e3048a14ac9f0424583c6385c29a83971a1d078e13085a91056208c2eb85d50bb220140f195f5004a147412285330a4e3832122c245104620ac2d48261100a1afc36481e30bb2130c5a9826504a631345ed8307024a0a9a183c26504a6338406882a7826a2b2a130c245054e098463242a78baa06ec15385ab16bd0a9e2ea828583762d620f1c24503c60a141538313060d0cde2d585ad16be1afc5ad4307860e16b49fc42a79bf214a4153431389aa149c18942a79bda40f415343138a66383446d8de8860f17645a84285850a37ec81e8dfd054f14dc67d42858a5237f20f1c245050a2d4c1308c650d7e1b2434c85d518ba31845ed857f0bb23134367883504ca10f42188c39184e08dc8e78cdd17ea135418181e2850b09141308c650d7e1b2441a82650bae17342ea85d9190a2f6c21e843116a6313462e8c5b18c230e461381e10d9e462442387bb19ba23fc47b8237060623d44aa8bf50b1615540f14261848a2d4c2ea85af18b9014e029886884b703f436786a321a109162d4825b04a6091411880ef01d600440708261050a0e3470b815d005e0e4c14b8daf19f6016447382a70f120bac1308831078234b469f8d310a560e7460742eb808247e2153c26104a6440404681da852f098412987a5220212740ed4285848a33ec02182a7052e07f441185d7106217548348617121e2e1c44981ad02de41942bb813b050a14741c287b11baa12740d98cba854f0a9c3d0890b00860a5c23a42a7854e0a5c0fe804302dd0a9e2eb85d50276050c28e8e0c852f091429a8cfa852b023401742858bae175409d851d0af50916122832b0452111c1c8817f072e0a142d485d70baa17642bb866f0cd212e46284285904620c43d89100848b091414285ab0886111c5f342858baa110c5ef424588862f6a119c4f51899082e7058d9e83c70d8415193d883a7182c3078d4a8387164c835419187ae193c4bf418f8ee652220b5c6b30d7a18120b3c5d5000e1d7442487c1100a20e40a2c6b70d8a1dd2093c015003a02f404f81d30385049627a8c608207011c92840ff8ebe1d4430240d5a9ca19c49c28ae881a711544299628819f0f1c664899a818f0cf4111871480ef06cc67a402d828614bc28340278c36011489840198c2e14cc3ec886108f5004600883a5139e00b4149828f019e006421c842d0886297452a89f51082488447b88cf004e291c40982a507260e447b38efd133e3de476786190daa1b4c87e402785260a3c6a2910714ae27840ca807d07aa47ba00cc0cf0022273c013828f0522006406380d301aa01dc212843b13c227d407a89c107e64a8c74e82d512f5035606980c700220a4c14782911ebe3c2c7c482d5052e3e2c1c983911f364de476a4077818e00441d289cf05a60084147801900ee03141968efd054a41cc54391070242078a03bc0c700ee0e9418380d3019e03fc06a810280ef00441d282d30526008414780191ece3c5415293db00ee41ca081c0d3018e033c00883a5004e0a3c1488019020603d4114842f1d9e)))) (q (q (ReplayFast.packedGroup 6 0x32c24d6c1c503aa09824d5c6752991260e07f86588ccb07ac130414f829e00ba1bec6bd0d66199400d431f86fa0c7c017497dab7a3f6a4bbc50b0b45255e3f78580928b007c2914941800e12ea49ac25104c604d2494d199018600ba48ac81f105e1c42481c1530355239eaa38fc891c33c847ca832f1fd1237e30c936e91b74b547df48d792da2452468c0df005d133636d84cc9187428425e48af9be21c42455ca83089516762ce889d8d2212f2238c45708e2099a448c4b70b41223609a932d02ba4662441c1f503e200ba43fc1a102b921f682d8877898635e243ac24f23e121ce0ba81811cf121a613e810d04c1219603e827107aa47b477647e187c22b1a39fcc090d16132a253c5b1027d0db6036806904c1010629c804125ca242c4af89050272050438f883506ca4d041b6436f85ca47fa055c1410e3e185c8349229120a243c48581391222224c4af925d06de44544a293130e96064c0ef921d04d620f44788d33049202ac253405b8c2e00fc38f81410a7241a46ef90dd120a242c13590a303fe04e44af925d06de1d2c0c987b7107a1f84a8a89710e7e016c456402d8e3a00b21d1c0390745218e031808900c213e241cd2eb0342148a41ac61b1da520c629c91fe9057084413048239046149c2998ef4904756bc77b48198eae44ea409c119219d204622a83b507661b5c05e826090171deca4348079e4e3fbc1728e688fbb0f7c8f040018002451a069c00101a51f5e0008d668f7f000492841038002040a31dc0010c75049e00081268f7300048ab46a780021a9a3d5c0011cf91e5e000902e8eb7000482f474980024572398c00121391c0e00091e88daf00046fa441d8002107236ac0011c091b4e0008c548d5f000435746ad80022faa338c0011971182e0008cfe8473000411c45ef800224a22ecc0012b11175e00096268bab0004a9845cf800258a22e6c0012c29170e0008e7e8b7700043d545ad800258b22c5c0011ab9160600091328aff0004398457b800241222aac0012135151e00092ce8a57000488b4507800240aa27cc00115e513de00087be89e7000487d44db8002276a25dc001218d12a6000879689470004833443f8002425a1a6c00120a1099e000883884c30004133420b9ac257520bcc27902f104fe41e94ae81af0004b149412800b003c00280d68197000414787e70fe61adc87d860480f3182c279874880bb04fc0ff816e80b34a6c8c7400d8bc212a2000c001001a032c356400d800201e40068da700ba082c66593ed1c3633b491b80cb0f1236bc02c88e72ba6333a105c0cb09f214940008d9900f200346d38daf19f6183411584c5041653040a782611a7214ac6a48d2d0e4a12642838d3484c3000467d8daf1df20b8c1c88d8a8417000467d81cf00f1017666c80cb1b5e01749ea8059008a098403c800d1b4e10fc1054261800233ea02ec05d0c2600346d384c51a91017627c80011b3201e40068da7069a33ec69c8473120a242c42c891112be01749ec805909aa352c1308749087f1e2491b405d9b3211cc482885909f234e403c887900b90d3603c849b09f2011c0008d99106a0d3444782f3073634d469c8cf10a5611cc26a89050272244462b91151a5a348c0a780b524cd0d3603c849b1a3e34d427c8d991a7211cc14bd07d10f109862f285e309520024242400180f2127426d8043001a369c6d7926b121225b400093a1097e13e413082d90c1a36646918ccf052e3522130c00109f200346d384bf094236640218daf24d624244b6860d00b2098470e8ced194e0a5e37b907684c336bc2518261008636bc935890b12be1e2c995871d052d098600084f9001a369c25f93a1008636bc935890912da136c03c8261052e0d340d681d91bbe10fc6ea4297801a369c00084bf1b32010c6d7926b120e217430688e70ca224d437b871f052d0d36306800d1b4e1e2432791010a7a33946bb90771c0d098600084a1008636bc935890b12be243c4498905125e183403c807502861c7483284bb2b9e3914016826b2342065444e405d893234d2000cd93000236bc26d834d1b32010c6d7926b120e249c26d93d900b213546a582612832193c27b40019b32010c6d7926b121e224c482891110b2239c26d82e305b24f6425184d5090a0024005805d00b6000425383ab04d6078403c80750b9a320c9364543807e428a179c06505e646aa283c67d09aa01e441a88230bb212746d7870b11ce1bdc53988ab20c6219400484a88197127403cc0791945009e38e802680f301e469582e11df101e66958d8b194601e42a385070aaa186c01b8287001a369c24b8d8f00ae150c29285490a7a4b8c9e68905121e0ccc4498cfb0afe15ec70380cb281d15fe0068da70a7a12fc6c98d9f014e503a2a1d101035a15fc2a18d088aff048485f407980f23362283c0370f121ebc283457b9c0e419470e407980f236622aac00d27d2369a2a1c00d1b4e39146fd8543268e37f46ef8dc28a8f4e7c6d7407980f2364c27cc00d0982369a03cc5d70bb201e424f9125274a136e77c8d2a80f3328c24b8d8f1b164f1427c8d2b278e243c45f93d10656224c48288591df201e403e861b007200346d384d5090a1784284800f0142322c67d816d09b614e46dd44f98a8e13e424b8d8e8a8f00346d384c51b6913e69d78907124e135427c45378bda) (q (ReplayFast.packedGroup 6 0x397ca548f6ea09302d414880c5008e04b4095849b01123c747b78fc3005e0a1c9e386150c6210446d3890511623e9c3928fd4a07f037c0cd9233080540f61409148a0571a0c815502f88960e146bb47238c2614cc3ec8722a05702b426a939910f1406626a90c5278d401681b8ce08d231a443e750039326016a7cec4590c0a29542bf94ee9f1f13544f54f658d26099a593cb2716213afe24e81329d4b1e6c4278291267211c435786931a3936c666a8db10666349a71acebf1d4a0cc471a4ea59d1e0cbc7524f6186e20f126e4c6370f0d2c0e13e8dc9160502f605e8327064a07c4370926690ef21dc8e542eb8c5a0baa6b5c32b266a35aa77bc6b10d761ef46844d5d8136471c77b917b065619cc0758d5c96431a0c5904f5d9df23c5a26bc84b09ad3c4642580070e253bee42586bb037d35ae6b592b919a93bde14891cb238e4abc6ba911d01363bdc1788a2522393bde04d867306013bd60218ec29ddb0f0474d881f105e40ca769d1fd1e393b061388aa89d5317546f04ea7853a3782557c3db07a62aba751c42527dd3a6e52a83c09d0b29548ec4e83893a21d273fc3f70731387631b86391c3939f612f85769c3b08e41f490589c0f011c85a8e069c3702f4a1246d788b61b5c00a801d004a58749394e17864e588c31c962a9c1f09748b24e0d83fa03bc1d5813b1369381e4a781029c0b0c6c2088e0394aa0f1253bc5392451097e2e68a7684a31a5c30241db84a2097c0ed4dcf9b9e0bda5c3cb87089537f613c844a92af255c66b4dfb8c3a36124abc95721d937e604491d29beb18148cc80d302b937be5c587b7176d37b689a810b0212372443a4dc3a112539c40f884b1b8534ae07586bf0896187432e8d93161202246954de98afe0e626f1c8430f25376e41e8c7a9bab185c30d86131eb91f2e21187c70f95373e31c85c29b9306048d94dc3878236fe1b8844a9b770d4c17b4db5821245a26d7c385072205726d3ccf30552151a6cfc45704ce2bce21f8af29b331a5c0a84d9381ce2c242ff49afa09e26ba517ca2f0ce1363e9568a35266a04241304d8b9bc20aa22cbc41b0b2e46c26c2c75b0d9530661e98c189aef1f34a224d738996134425a85ca8e1b212c386473f8bf617cc39f4127a55a1a2ca5281268207011ca1a81029ae31b1435b8a54977f4abc2ffc0df01d600bc22581f1177d17c62ff85f10d95359e22c825504ba53b436a92af1acd28ee00e8a3a9adf173c87a4d678846112a6b0c4b3208535763878133249a4abc35f8d551aba542c2114d5d88964d3c6644d55903a40126a6d1510f9d202e428880a9a970f941804d4986da0b2269fcd2305f534e613c82309a6b21541334d31904e10541e24d2d89e6170a4bcccff12f11f6e3b887da9a5749342114d23a6ae127a531c7f114c5345e9aa824f1a2d347e1ef83009a2f52942f985c29a1f170486b4d0994aa099a67fc827082a0f02000c371000133ee1f180ff0f6133d622d835b209a01a46504cf180d20b3a676c007089533961618347074a116c2088319082e40dc00049ed803a27b2072c0e513dd337e66f849e99c348141e14cdf8ad6557a66cc77b07c611ba667d1930895332e1a383a508b6099c1af8a550c820b3a65dc5510aed32e63708347074a116c427877504cd32c61f091d8994f0f2c5c44ca3885e09e46ba8134994313cc1674c9784ce13cc52a82ce98ab213c40f86bd00ca0d1c1d28091005e31541e090ff0bea322c1cc815d0a7e124a645ccf302f6579262ac347074a0e44201815d05863152642c3b504cd320e141840307660982411c535104531ae411853922193156543816a97d705740174bbf86ee108a5c3c38508452c263438af38f8e18124f6c01313d91e0668687810c092a6e41e92a8952b0e5cac84a8f8b56310a545cde31ae928666038a19188d2a1e28885170aed2a16077804c9507157c1304a81a506449253bc5cf0aa129d63a786588f971f2c3024a73923a53ea537c58d273929b629785391d8129ae2a390f494cb3a142968e8294c71fec1334a61aac215da52fc22705052976117871494b7105c10b844a94b3380c2654a579bde429a52ac7830efe1812529c91d14a3142c2d245618ac24492527c69104cd29361a383a508220c6c07f8398949317ac68e4a479b660d6a522c17b0731290e31589bc947700940d54a3984ce108c2bf8786946f10641334a35882e02f49f74a2f882e0982516c25704ba39e49fb90b8945710c48754a298fde1fe41334a278f3e1eb41334a2587222772511c45b033621a250cc3d3162121ce127825d10e6076a131c25104c604da50ac0b90235283694d84ca940f213c07f8a018eea1ec24ffc1c1039609824fec563093d02ce05980f493f714e438f914e93f345849f749f78c8245d24fac2a3193a15fc1dc875b0c0927c606f87dc93df0b3c0f5903704c127b600f926693d7184c4f2d0c521752786413881d0f610866112821904c1277e2b4929093bb130c277924d29ce037c073849f00e24494017855b06ee05724ebc0b513ae49a24edc0b50d2a43ac6f284bc93af02d427c821d00da15524eac1ab04c1274e13b903e939f241c26a9002939b1dd425d49cb8fe617324e4c62b137d271e671840293870bbc8db49c19372127a4dfc60d1b9126f630693e293770a0409a49b987be4d5a4d9c0550c5a) (ReplayFast.packedGroup 6 0x30925cec54b1739033e04086bd1aba033c44682971aaa49341318d9510a6506c1409217215a34b436e838507264e9424f90a50ab6285c6f84d958806478c7ae49bd937e26f45d1c0451d1d2e762a483988b4b16942d3853d21e92e3e0f581f1089507d606181eb03ea112a256cc0d09592bae0ca902c95272bac5c78ba3224e2e72446c099111a037c095812d008e0a5c6ae8a93051e0194988802f069a151c6ca92171b9b1b8480d4d9581be00bc04084c501d6130c14b8d550d7e3574195844b0bfe10440f8815d10fe40fc0678c559f6a3eec7d08fb906163c5a549c081111a131406f812b025a011c14b94911526485c0448853283611546ae83910726570462a8cd38bce285a62ad24b005e151c6f84a938102223488e92af01d6011c14b8db91aaa1afc6ae832b0dde112c04485ff0526108c12a8ce1019e100c525488da94e53b414b8db91aba223454986e120363382549c88d01220224a76932d052e36e404086bf1aba0cac90b871319c22a4c1d783930722334c8bd8d0308960c6424c8c5499a70ebc147932d052e355404086b30d7e357419586ef023a4c1466994a5233227445c3813b03fa34e425f8ed9075614e475e8f27065a3e6a669d06d265a0a5c6aa80810d7e0cac3779193170e4a6c055c699099216a46678d971b2a334c7578e811d563af4758853909aa02aa6cac11d1ac9333e6cb8eb31b2a3f747e18edd00b63e9a549c28f01021afc19583c123160dc40848cce911b024414b94911aba1bbc0678a930dc2406c6b3840313760a041c283911aba223450b91212bba0cb489e488da9da2ba48cc8a871119359e7568fbd1d8e37347b44a939aba033c04494ed265a020435f82970656485c389840320223c5c72e844b08223be4763903105920c6462a4a4b9ed23ef46728f16941f40dc36a90c108960dc46b349ed9d663f7476e8fa713263f5a14bc66f052d11c63ba847090d30a4c0d6857303a2283c7d58ee11bbe3faa14bc081052e0a0475f849d026e042c6ae90ad23564abca73924d09861c24a0d87070c3a1bbc08e80e70d660f741c283910cba37d424b83a5142e42a443482f3122e0a948398f0a85e73db47b582f31ebd21a64f68e32852f3afc07580810656357475f8e5b052e0264926826329ce21a489a810b23564abc261861d023a112c262918f0cba364c70e8a4b152538767318f21122e3dca695cb8716050a5e75f80eb052d332e1b9887e852f396c75f80810656112c24e924d29ce0a5c8bd865d19960dc46958423051e34c2665cd5d023a0b2c06784031cb23c5c48b8f68852f020475f87090d66130c72d849d0656112c22b87070c3a3574377811d05224abc1f4810d223a387470c8ccb092e1734160906d019e100c72c8fb71f6a0a5c7d94f8f9f163edc7b48fb520563eca76dcce120213b6676d8ed905e63b5272ec081065609e46818d8e9cb71afc040c0810e1d391e30782349c7b112c1b884229bfb46bc77e4d65ac324eb2672c0450c5a0b644df46a58c1e00dc35249fba06e066c20149b385be26ca4f2c4111bfa19c2441c8830895273e33f89fa911f17a42fa87668d4b0b9487944a5817e142c25e40818cde020203bc03500ed0c2686290cc8103125c04042f389aa13ec1849114852f13544f24081852e3f246b2829706563afc79289151fb64ad4333865d0c8e1bbc08e93c7120e249c27d84d51fa2020415182f322f6043460489db273a46ec260873701d6039c395850d1f5e2a547f895c118c6010477242f3852e0cac6ae8ebf1e4a186c95a865d023a0bcc8d5903d2536399c92680eb009e3394a064081852e3f6c08e86ef06563c949e38907124e13ec26a8fd1121e21c4022911d1eee4a6c02f80811c8d0a5e24b8297111e12948bd82f31aba197481e90ef06563afc377811d1e163c7448a95cb01d619fc4e786132176130448488e112da1c8c3528f270fa20e4c225837129dd223e1958ebf1aca199c32e888f094a3c74377811d139e127471944a5894a38f2724d10f18ad38f614b8d5d22f646ac027865d207a0bcc1958ebf023a4ad4ae5924d01d654dc672c2e120aa135c5c34a2390d24522252c32b1d7e3594333865d094a223e94d89db273a43ac604810d2a1a144c8dd8576894b3afc073811d0dde223c14b849d13da0cac75f80eb016a54b4388884b249a539c48a89850546191c511844b082212947d283c107260e447e98e3d1db5129633e844b098e10441e08393072233942e58579094a13548788fa31db238f602085391c79129627d83090949339629289eb09aa43c47d18ed9008238f2511c28f1aba1bbc08e90ef1446033c2018fb31f1e3ed24f6ce5d2032396a447c32b052e3afc05a952d130a185432e8d5d023a223c72f8fc3278e015c48290bf281a04e40d682e11f6e100c1c9839b075e0e447ee8fa724ba3b72447c32b1d7e02d4a968985054632741478d5d008e04b409582f3111e27b495a871119ca0394425844a852f0a5c82486ef023a184cb0c90ba852f0a5c723c49d2b950a5e14b9049093a38cc24b832b223a4a6c377811d139f3c647c78f1a852f412414b8497223a0cac94d86ef023a52a47b58f8f1ed90a5e824849d092e4474195929b0dde04744e78e5d1cb6011414b90cc939f391c7248045139e4332824ca8d1e3a3afc195911d264a4fec33c9049023a))) (q (ReplayFast.packedGroup 6 0x38f2494c6670c0902f60838081017a53b45199232817b02ac37082d3203620bc0838ce3078a0a4ca4c8ae88157041c0558853298d02ae5078107181602ac05e813301be039c0408a331252197433380eb167a0b045df802e9a0b14f42a5887e977f45eca73924d0102370c225831b1b5e18142888cda967b283c0838c0b015602f4099808101d6493432392b5018a2cf2461c8c30c092cf6a208db508960dc4211929b098e336c2dc8569167a520c6b24a0f820e02ac05e8133010228cc32e866701d61c240b5877f1b3e112a494c65d0266039c06f94e719c6125caa6816b005e24541b983c4817b1274055c0ab093e0b4c055870f02664e946059217010236d48f18a33260a45ec8608a2527dd02ae04880890e1e02f40409217146636e46aa8107141e0b0c3218bbf020e17cc0488089010228cc441870f0d3253b4494844b06e23bb41c983910896020451988831aaa108c94d80aa99b735745e940ab8e1e1bbc83680aa9253020408384590daa46645e981771a7245442d48afb17ce2f7c1398dfe817b020490b8a33181636d408382d3017a24a218cc5491c2a525a05ec091011211648db810d0daa1c3c700917b017a1c4c41d92171b7201d4040844b063200bc81b918b1b5e524470c851713632f4c57d94a117b924a63878091011236e40839491125204b409580df04d124a6a76932d19c63d841e2860513620dcc3448928941f1164670825d141e53b2605c84f0cde1c4c36f856b181651ec9d24c0b820e35b4337884f0e260b4c80d83e31d8d041e6058cdb21a6109421e8cd101022f945e28be717b22ef45e58771107a041c15287b72675336e33782d308e23b1c1fa8c0b81022f4c60582d308ba336c20180811b32353c42582d3093a56ac6828cbc9a9f212c1698d4f197a3b1a66dccdb1815385e35f84d699b719bc7884c0b9816336a238c84f051e32f48bd86e12c1a38048a6903308e2385a605c0810cde35b42b8856b05a6117442787130d9a302c6ccc3d507922bda66dc08115f62f945e28cdb05460a9488e8bbc97d309bc2314be1a60a127a230c76f108a50ec2304b3d97ae2f8459e8ceb17d134be42284609927209c6cc42db993a34bc16d82d5192538267be8bd707922f1a2a7c6130a9e1aa2697cc9d19520b5c6974df59232523c59c838b08964544ae34db59b6a2f5c1ea8afe9b6b0f5c1ed8af8910707ac4414b6796ce2b941e58b629b2b1b6c36e89829b274bc428f8d769b1f0a8c1658d79993a13ca6b2cbd3287a2f9221fc5f30bf61e1c21f47db97ce2f4c5e28b3b17ca1f6c5ed487d9f0240ba20dc41b20011d2610d826110fa2f4a348c2670e92173c0e186909abb2f9c57d8be517b6545c59d487d831a21f2605cbe717a62bec5ed8c0b29e610bc59d4c0b97ce2f4c5de8b6b17ba2f145e58841054a4a4a583cce1104e2e1a43ed02d15f5168628585a0818709540619036884335dc2e5437d8c421d9a14bc42102ae0e0a134c459206e00bc13081570789033e3bd875b19f50206067884f29c20202074cf731fae3e547e6902b1f89020607480cf109e0a5c040802102661c4c43e8cde8103020414b80cf0d6609a442786bd06f927965cd83cf1815162e7368ffd05ca3cca134c0e9052e033c427914d13c904c66958268825f03ac13c90b1025e346c098858b1b69279604086bf065635544f240e9819e357404082970d6603a4427914d0d7a1c4c36e901b140e2bae7638a1686fb28043a8837c81d30a5c067808101d213141c883932b82213c04086bf065603ac38986dd0896453495786bd1aba02242b88d9305e7179c5d34269960e2bac60940e9852e033c427914d1aba1c4c80d87a720da4cb46aa83c701021afc3c4869906561bbc08e8089012212642b8856b01d209a413c8b8707220f8c1c282910606495c1be84c90e2e16a466782f317e2284460382a51729284676794191ef10bce22f88f91196359419c40e9a9da4cb4067884f052e1c4c6aa914d01021afc6ae832b1c122e1c179802b0c0603a450890f5072229a2179c32b052e355499680810d7e033c4278713229a53b47048b8713a21e24377811d06fa1c5c1c892a1097e3b6417994191fde33947934d2b832640b2658c84f1b72006c31087b093ab2bbc5ca83cb170522365c883cb170117fe1a6818a8837106c22581ef21ad17e629589d4819f033c97a80810d7a1acc35f80cf065617fc2fc80eb111a441c52a488d88960dc465845ff81021afc067827d111a0a5c6ae832b0bf203ac06f849f20624474a738d8f249a112c22b827d0fae355419bc44b08460a4c69542858bfe0cdc14245ff98ca17fc62e45f9911a04ca20ac20b23c5033e44680cf082a0f742fc45ff8b5e0cdc5a945f9911a033c14b85ff0bf21e0c6178ce11a9b190c24f49e58266493407592af170d1f1e6a6844a8bff22340678415070a020414b85ff051e00846a28133098635e489545ff911a033c20a8391070a020435e86b30d7e0a5c1958a55185e1814670813301d6112c3e3924d08462774957441581021af435986bf08b235741958cc91bea29546178d951d36338416182c713ca105409980e70bfd105620a90d908960e2c8a84df5851e0a4c80383bd089603ac0974d958c0a4efc617d233025d1f963c281a929ae4efc30247e390821f9447c8971252e1f8c7f98c2f0e82) (q (ReplayFast.packedGroup 6 0x362a18cc4f3093a35549888db91b9a099c4278d391a9654640c292ad27de485c37784c909320c64201899b1e2e3edc7da8fb3278e1354b0f4319909e1afc18c82c302d60dfc39c853d0aee144c49f49d7a6aa275a18fc291063d218e00e886281971b1406544b985ca12e203bc53100ed3a6e1ec94a09a2f04248a14107903e041a52ec33d14b9296e19e8a5a8c2b0d4468b405d8086437201dc03b00b90e7e30a839e8f1f21143c746578212195a747d30324e5376e3c2922c93c71e544f142d585aa3622448c8431bb507de0fb88908fc306743f0416b810205aa736c4f522f11cd689e9120852f1cd414b4a35867e28d272ec7c51d3d020604080108f2b1e540084e5b812e023c04d8011005d1aee35d86b109e600443024d79854635e270cc64104cd38561ea96088ba3174493d441d88b210722ddc6850b75359ea6b918a830b13cc24e8dcd242e4444a8c86bf1aaa352c0c284bf1ace458c982930f1362433a6b3d519030a12fc2798065013e00c424e8dcd0e26213c90b91110d7e352c69c95f5293235546b38dc31c2a459412b90091c2f14fc9a14e15859a17d43b3853f25e2420c2254dc399c657046e9840319c6374c6e181fd1ad9374e76b8f1728b63f026e1c3af1b6a4d247614db5a79a0eac0a08f149b433adc7d58feb1f8a36848018ee09b17144c2bb4d679aaa40444d89165059a17d46b681fd21064db46ae95c11acd35b6a618e3c9acf17dc23b890f112605bc590cb1712f505be80883af02de050493b49b184ae093c1188e3c8fcb13bc982418589e6019404f84c9093200c400b849d1b9a1c4c427883b242e4c4488894992a321afc6a58075030a0b3498785f506321f943f18ce319b615a44d847e3a0da357423b8905027224443f18d648fcb10cc6b48b388fc70e6c225837124ba49da0c2c4c90b52213c35f8d550d3213cc8b28257030a338c5908b8717a6170440b8bdf1bfe2f9a0c2d16504ba093c12b84c90b5200c442786b30d7e355434c90110bee11dc18c82c31c7a24140c285c1086624443f28001078e35946ae85390fc535766ae8ec29acb3f4c87891151f35357676a832d1d011f8e61c87e318c9353e77c95dd065a448a6a6c99b1acd352e3619518996b3c6477e8cb51e352c8678b8ead1f663edc7c58fb5014a2c8269cc015216934b608d82609a473b0c77283331d013396023809f003a03146c58e0699c736d47844cdf94b21ce46b9860499a3010c9a94cc99e323c6c77e8f1d196b40ac785425189e600441284307860e30141e88c3c994f214c8734c0b885a4da42654bbf899612f45b6c5b909a12c9e1e094d7206d2c5e5938b1696cb3a6c14783bc96c700bc8cc914296c3215c6e94b3d97562e441ec8aec965f1c1c38486391f392c9e59383d507b6311a58bcb95176a0f645774b05a9ae47aa572d1ef244654ea50cccb51431288e1e58c0e8cb72eac7c28b9082af055c13044f389e6196a446c88d15d90b5664e82d51a4d0f261ea83c9160913ce24e84f293cb279458b49c1994e2bd243bc9d5102121a67f78f2719ca3de2408cbb715de2e9c5ca94f3166902be42080ae8f034d5c17d425195d2094236bce631ee60b5c7904081810203b4abf465baa820202279d1dd01010cde67c8604810302043398336886b2bec5f283d917a5020604094c9066d0fbe337870e81571e041334081815602041f782ef05e20fac89a810d1a450fbe055808107de18e443443ef8156020404c8d4d10d1020605582a3193a020442982811bf20fbc17782f11a96483c9268d551a590fbe140885301560a3c27989f722f61b84086914d10221b5a040c081240602ac040828f1e2210d41f744f3854632748a491ab1aaa13ca040c0ab0102196c19b82ef05e204cc4e09407093e21dc892856919b5270605582f105de270232dc84f07c60fe46b68cbc815702ac1fb833689af11644258ef70e2110d622c80071096197477b84d687df19bc20140ab8cb6447421a8673015602045b0866f07dd10d621a865b815602041ef8b6a886b53a421a911d026649343878d55255e196c1408279170d196e88e843505f6196a4d3cd3317bd196e09b810b238a02ac0408b6107de213c66f8712886b026c19b43ef8156020420183ef19a22da21f7c08101562b945b1819308a62db42018771084a10f421d8b6516de2cbc3db883d04d6077c4d3433781022dac055c2d301562cf432d83370c72351c5114337967a0cdc055865b05b633241f781ad010256ac704839b086a09f4a5391bb1d06539c6fc85d50096053c1de43378cb62cf405582d3066e18e43558a238546327413e924d144521a613e95ed23750cde05583e1066d1f6e22c87090d6605ac52a857f07890cde19b80ab25ea02aca5383ef0102135c07585730fb50cde05592f50cb619740558b3d226a042c88e8133255e327ca73827d0baa493435f84c501d60cdc1c9902f089621a48b0465b967a02ac89b8bbf05a64c1459e849e87df02ac13e82d318160fbc32d8ce30dc24522671cb3d01560fbc671917b021a3a948ed4ce387de196c60580ab05a609f48a443ef967a0fbc20a44718dc256ca1f7c2d3181602ac1f78470981719bc5dfd3a5167b02640554a0f873210c41c14107851e209c52a84da817b0db416640ab9c2e02ac08394cb015602f4099924d020e03ac37094d51052) (ReplayFast.packedGroup 6 0x136c7638db31c5e3e2a01ecf17007a335cadf8fbd21fe3b1c65541798462016c00d845902f21fe436286b70832255c0838aeb14a905e6118805b003617c4adf81790896231ca47857701224cb4a768b9d19fe0ef42648423291646dc2cb80c102f6499a0bcc01b0be208c402d8179127e12646fa4b218a5a3c7a51bd34908e63c9ca258f148633322c01742318806016c1c98391063208c419586c7067e1ae424c849d29da049c67084bf14aa57046694231870a100c18c8d4507220e4c22c805b003628dc35b86c5000e200c21887f9083215dc52a8db312ae14942f38231140528de00d8cd70be2100c6a2839b0d321264836932d29da365c6708827105e35ec49f8e3d253613242bb85a90a4a333c31989c308e63be44828f191dfa536478d49c3a0da11cc48288590272270c16c8f1910f23c6a4e1cf671d9e49747bc493f82f215da118cd4f04623c8218cc391070a0e4c201845900b6006c1da83b308320c6419f842d0d7224fc51b89c2952743646bc4a3780ca024499685f5051e21546bc87cf142200bc25b8b62942336bc28789b18a2a15da49fc32b00ca0a3c16191831ef620a439c8091150e2d8c490c4bf2b821ee218cc403076a116400d95bf236e380436585ed10aa0c643f1c10d08060194147918310521164048932d0daa38f22ced1632609016e02d859d06562c5c6a647bd88b221543488b3919751ee69a48e8b1d863c841028db48b3b006c69c805b093212743e3801114221ef47638f5d19c61674024893e8b3b3b1c1cd859d06e20e349f7906d1aba353c02184771e323bf449089048b3b11640089027077e0ef41cc88270efe095412681a503c6108c2ce87b91c791ef602d849d1422116400d8d3909321f1c008911100ca165c1b88375071a167426486890f7a1b143f787f91af218123ded1111a724fbc3e38011003656fc22591b7257631440f787b9049e41344148b211b8516760088a5f1006112c10d8d6922d2525a2cbd027073256fc31081e3276246dca9f8549136220620b7cfa71fba017476e4127a692332202dc16f0932127434c8393070a0e4402d833f037d016e0b7838507220e4c24c849d1a721a6402d843127de06fa02dc16f08060e146a2857707220e4c6cb83c7093212743e38699003601d4093835700b613244f685510d122f9436585ed0a4612bc5f1864f0b39049e0b78403070a35142bb83910726365c1e38499093a1f1c34c801b00ea049c26489ed0aa2368434486cb0bda148c25792bd0b2e16743278fad1dc63ae44c98fee8e93017478a4127880635146cb83c70d32006c03a85a9097e333c2cb8127257a167432786339f5a3b8c6d48eb91f8e400c7f7459da4ea2a4a093c40308b24aec27584ed024e20bc12e8eda8b2f2c942cb819518d9165e8168c448837147c5344357a6923c8a118cd4f1aba3c9c74589931e2905be032809f093234e400d816f0d721b2442a82311386406c2fa8d79088610b43e7863308061164a978c830b3a165c2644231803605bc36488550d8e100c1d983af076a444424c87c71a72004434c82c31ef64aec19580110726110c216828304621ce428381fb0a1a362a118cd97123a314402dc5a9269234947938e8b1d863c5402d8f1882df100c1da8459003605bc4e1901b145256fa0b7c065013e00c420183b52222116424c849d1a72006c03a92bb046221540b7948b146e4fba118c40305860ebc1da845900221adc36286050f7a1d5439c8a291006111c1ab84c918a2166c641416fa576100c1d783b508b221543ad86cb0c0e1884118882906ae05bc20d8dc318a1106e2018459078e297c3a48b6b17ca323c66d416f9aba11dc482890f1222224c6b28dc5097e40bcae081fd02dd08c6201845910aa1d6c365862125761a64826841b04ce093c11884c90b52333c95e8d0f0fc6336c5b58c8f97c614946474d0f885e343a118c4bf097a08c48174d659aba100c3f18d6503fa14e40b7435da6220194987810d06b9373652a8b049a9b4d2478b4a119a72006c4cd8f1726923be419590111d8e078c9f79111041924fe1c590370779231e1b883751ef6112a434c3d72579213e7e38f751fb23e5c8158fce8f8f005c88146dda60a190c65645139ae210660038a288633522c13384190f8d0c462f1862d1421092e18888c7269506fe5418e8b1a5206166928f151e323b0c8018f26803713cc69c86ef2a32352c24e86bd0d6635546dc81851b9a13cc24e9519030a353425f81bf00221af400d8717109e1c4c27980110dde36543c487a710d22a0c7458f21007e3baa0dfc1852a32353424e8db91aaa1af42798d3900221bbc18c893f10a6485c0df86dd0dbe57d4289824b0b36429c2fcc385296d144e25f851320110c6624e81851b7217e46a5849d030a54646a684bf1b72355435f84f30632338412a8dd11c7935360c2849d1b723554a8c8d4b0d661af42798d390dde35346e6d2ad27de1b8465c9057242e09747b0893e9a9b061424e849919922a0e6a79348927f100c6a645f990a60f74ab843199a72012404f8b05070e50da0c2d5191a9613cc69c8185255a0d4418c8499219d0c66a8c8319097e13cc032809f002e12746aa93111b723734133884f1a72352c0c292ad06a24fbc90b95f503f24bc428982c3085e0a0c54185f88a2757d425f86b30d7a13cc008816b1186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x460c00387e2901b53b499690d308061e541c88385005e284443f8a872a06460c39fd39d09950f261e48439084a0e4c01e92831a72006c24e86230f7a1cfc19347bda04a333c669893f2579163e9c88356879300f41c9838509320f241a28317088a110c95d84031a721e5400d8855093a188c26584d1177e29549ce85930472337a1e4d2bb0806163c1e445378bea14da2c7cd39093a188c26584d10e7e4e745df858d292d0f2695d801b204a333c95e893f093a0d5a18cc7391ef506fe44683c9180a0f3c58d41359f8214e476b40cfab422a5201ec49d007a033c09a8439063253b40df81610656353476389d4837f00f40df875d063224d43cc87a30eb618840488089019e04d419f828f0b1e0d720dfc499093a04d401e8571019e0cac0df8ec7174e0cfc68c8127150614cc5bc41bf8632033c221832b026a00f4a768091011215ac2b88789067e34641ae877b1ace24940df829d096e382c5ce8a692692454c85147258c1a1c9440647b99d9e14bc7b8456f9dae14bc7dc4319819e0cfc067832b026a353401e85710ad61f1c2b7875121ea1e8c3cc8499093a10e43c4801b0f723b1c18c47b9872e2e741c6835700221e24988875b01fe189431e87b9244e3c7c2978ec28f731a643dc84bf09d616666308c4d1596279c61c456f8f8e126424e803d0ad615c409a80cf06561e2432c87bd21ea16642b7911114d20cfc2a18d190e3a4d2478f47bd8e2e04d401e8571019e0cac3c485430f7a110c88247bd87321cdc534459980223dec06741bf86ba345c6b34135893a06fc01e83e3019e1a6419f835d026906fe24e81be8a874d2474585431e4d06fe067833f0b3217d40df87c7007a0f8c067832b00364c448888ccd261e04641c98b690ae215ac87a879f94d233ba2ccc0cf067e1662067c49d019d1b5623795be8c6717b436540cf807a1e24067875d19b22124319843d13c2136c3cf82910d161b145004633807a033c66c86330daa24d400387bd1b661f0c51347bd807a033c66c8633037d1b560678d390daa10c49f746d5807a033c3ae8cd90c6600f43c484991b2e1a640c283188c67212487f8643261e136c95d87c30f821fb42648c5121d60d7469c40cf807a006c2f895bf019e24d4a768089012218cc2b895ff0daa1ef434580ff0cb235ec6d992ad294a0834651829c8f7b05843c4879f9d8e32ec6698b671a9e17dc7458efd24be4eb236ad5ff21fe0b3479f810d0daa112a319c0cf003656fc2f8803d07c643fc3cf868b27be03fc30385ed0c660fd41f18789070a0e443de852514d215ac28d915110ed1ef60e983110caa259c48684728c6700f434580ff07c643fc6cb8699093206161c283910c661ef40c28e8a8f7b577416c8f6b1d9e3de46a890031ecd1e7e00d95bf0b3300f41f190ff037f1a6409ac393070a0e4424c81be819f006cadf85f1007a34e43e38135019e3b1c2cc868b255a4fbc07f820d0cb2012493345998f120c6600d8ccf19a62e7c269849915063c6477e88f320824c72067c7c71a72006cadf85f1007a4444988806521fe0b34067809f104221440188319149a4fba18cd163209a333c65d8cd304ae093c12e8b9f124a4efc17185f708ee243c4498ec3118e0e340fe91b91a32419478f41358f8e34e401e83e3026a4cd49f7856b2a1e0fd494c842f144e0a0c7c041d39e463fbc4c38fac826b006cadf803d07c643fc3e3878909322a0c2b8856b0f3e1eb43d38d271d163324793875b007e12fc3658f210bda3bac87a9152807b1ef401e8281026a10f400d8599087217c404891990276335c8698425243656fc8db941b103e53b4490810908aa4cb42958ec709320c645b58cd31a9e35743068e8b196a074c5bcc4bf1e41166601e843d0036166421c8cd68b3300f421c803d07ba1ef4869930f050204d408492ad08aa4cb4a768d59087a006c2f88091093246646cb869907260e141c88a110b3257d409347bd807a10e43de495789ea308a3dec03d0f7a255c21e801b1aca4ec4adf8cd716f1255e69c895696f3006c65d8ccf19a634643c592bd17ca458c8db842515063b1c5c68f0b060a2de268ccf271f36346475e4d65803600f43de843d2b7e335c69c8d6512ae3b1c0088cbb19a636a46c5878b176936a62a487571b43246c2644d8b95063c9a6b2c01b007a1ef421e95bf19ae34e403282cd084a4a0c9f78cbb199e4af46698b9f07b6193c5924cd39d723c8ca278356999f27445b44cbb92f63532655d2f118a12e7e5d99275173d323e6a184f0991743941af4b9da6922d8a5b4d3491e391ef601e8d3912ae1ef25b1c03f1d15255e21c8ea28f7b00f421e87bc927f2f8c327927516d124864e8942d16d51ef61c883850726365c01e83dd0872006cadf90ff19ae1a6424c85991242049a2cccd4f1aba34947458f271e32400c78a458fa9da163c49a866b277e2d9452a837106e6359c1338b63096e1f3a2c7d40b23060d749df90e4846316642c784c880b70f645dc403d846200f4195805b0b2f266c6a64107822a468a02dc03d0462016c36386b9020e4e34738857714aa12742928cd2820f1ae43638445085a0cfc00d828f00ca041c24c809129da359c9df8b65004a345c7bd838d071612fc31e87bc82f343fc32084192b7d00f6118805b023a006c0bc899b1b123ab478b803d000e10c43f787f912ae) (q (ReplayFast.packedGroup 6 0xf45cb47bf940628744ec8a0507a6415234bd41b103e037c6b3430b825604b404484f3008e17c4adf84c301be00bc8db8a710a8e054c7638157073212549d88cc90a4a47fa0f8c061003603b40f84157834e12642b3415382a6055a0f8c0610122434c1ee930f087a115400d812b025a022427980470726109499281f101be0c2c017854714d21a5c26085510e6a1ef66308ba7127e50b239ad58d06ad1a5e22a812d0256011c06f8089005e151c5348499024e332442791ff126a0b646fe430b89e60e9434b8a1b14062824a6f8a2083e302441c98061087a115400d812b025a02242798047098617c406f84c5005e57042a3855108aa151c279838518c22e9c0f88f231f5a3f3c7f0830b1fcd07c63278c6280b7006c19584f30686016a048c061003603b404887bf00c204740f8899b1dae3ef47db804302f23efc37b9619219905e62798f171df205e476341f181221efc03080890036011c0f880df1ace1cd44518aeb005d1cd63c28827103e018400d80df025604b40448047051e0eec0178261171e50542bb42698dee3efa0f8c7bf003604ac096804701be359c0f88ec7162e3d720f8c783105e0eec3de91b704c2386c8c1409180c20224048410389322ce2048c40308b2006c095812d09e6011c03a8393070a040c6a280df173a188c04889fb04d200bc0f88261103e209c5c784c11009024604886978bce1cd489095a90ce30cbc9a441f1880611644fd8269005e09843388827105e29540f893250d2d2e7620184c52b822e742f38090973b11644fd8269005e09846b88b8e972f3be4792410388b20a3c1d989f704c2142c4418007083210c453184c721d6413498291b70be6040a5c6c0eb0035024650e8a1b13b2284c0488a0a91af0f3c60f4879973e2da2431cfcb1ef23e6c8158fd28207131c278908e80c3018421c810280cf2da41ab806500ce4d2478c8efd1e3641e446b8878851713145c6410380c21154703801a80c3018400d8047013e0a2c3df8103220a006c3df88630656352c2a5805b171b130c5ce47bf88b24e5a145c39100c1040e0238211043a1efa031d1ff1e2d016e6a68b6906ae0a2c37b805a80c3006cab9801b008e027c0328b8d00c2018c4cd801b008e027c03280671ed23b5c7de8fb30086183423b890510b242342a9857680c74e342bb40618036011c04f806100c6100c22c8261171a040c2bb806500ce351459c95c70b22166c5ce41038036100c22c8102971b2e34292801b008e027c0328067009e302c4cd8fb71ed23b5c7de8fb32282241442c903b10f2134c7da84c32a322e5a605c5250036011c04f806100ca018c03383c3105e36e42788b979d8e2e7c9004b8d8036011c04f840300c62e3469c80f500c21164130842d0036011c04f8d3901ea019c03280630f8e00445cb81fa973b0cac0328067098e0d040934b978656100c19e839319c20d0c0938623096a29525c6c01b008e027c030806308b22de610b82609047208c6354b678c421d6c3f386ca96c7149c76f4b2b86ba502a589c62d1ed52c26208902495fb21243d84af98c1a4c7401f90c8901b3c5c7d98f69101a4f1a2fecec31dc60aac483885d0bfa3b3a54ad4f50b99293e3468a4e941b344c25e44d98f6613621c0c38107890f2619583c893cb12bcae849cf8b1a14724e3c043007e3a02443c4ed110e13aa4ddcb090e71222678e8fdd28b63b72283c2392862141a3dec5f31c0246da338d0d3138e322a328c8491401163e22c8d08890f222484640dda4224aea048c8471d3500f637b8bb918322bc200dc499093a0374506843b087a115401e801b087219444d0858f0f121e2c4e787bd090e0244044941b21a60a044dd94ed103e19c40848d67204a306457e47bd884a2832243c4d1099643ac3de8d19095e121a4e0c9c113c9102629c84089507458c875904a94df1dec6b34a0d89321274506878901ba00f4328488d911a2d9a328c9a10b1e3d644e78651149b01145b1416180c601940b08ec728a1194623b890f120e22fc42e8caf0ca218ac78c4a378f0646da508c5771232350459c4a0d893a037401e801b1342016c4e7c58f06221bdc6d28f2480b7273c578805b172d273e5898b2a930f1094875488d9b322f041e78af8830b36fc1cc40dd807a061419580dd07c6006c1a2839307221ebc2b884990b1e0a2c44683110dee318418e8a6892fb20a40038b8685d73fb47728f2505d63dda49fc6f7126b37047924185893a24fc06e83e30f1200f46cb8311126a12640c24935926a43fc1ae863d144e515c94c493f81ba00f469c87c707220e4c1f187891b2e24fc24c8311093a0612188c97d16d106162c7839320da06144b3890d278e4eb4745418587220e4c188906d21d2194437b8184927f4c4487f85f50c7a15c42b590f5144e29a494c902517b5248641788290e72350a463c4d1177e2962446cf5909a64aec9879349173a3c648da8efc901b41f447947e38dee0a2e9a48f2481bb03741c88385072600f424e84990b1e0a2c6058a0c87934a6c812428ba04a34649a48f0b1e2a3c947618f190516273a18ec4cb14de134206ec3c921a6100c1cd809101121e541c88385072600f4836831d06560374017813b269228dc79385391d850c761e490d3080602440448795072600f4a76849d0932188c95d880d063a2954670945721a6) (ReplayFast.packedGroup 6 0xf2c61e4a4b87a60f6460248ab8dde292a13dc27b11562abe27980111b2a05c2240c841090128ee57d8bd307962f12455c66f04f5030e12e958f0185217e51d85d484f709ec361870f0ce6217c58b8b4290bf10e413d43c39a2611ea13dc27b10be2abc5bc82ff1686266c9c6857709e600446dc83c3077e0954126837506e23bec225843311552de613d82ff16862abc4cd938d0aee217c27982ff13364e340088d551b720efc1ba83711df613141c5838d0896154470584c323492ace72f8f1d06de3f62557c27b10a60bfc5a18db92ae237dc69c485f8e1e09ee339827a883f3a040908edc84f709ec5488b6a84f7107c24b865d10be1c2430e8707168613cc0088a9104f6266c9c685770a4a2abc82c8f9d23fe1a246644aaf89e600443458b8f1b6509ee32e87090c3a1c1c2798011214e093413d87db15de2abc55980d1126b3be4745441f90be2d0c548865d0e12187438384f3002224d44cd841f20b22de220fd2af083e35d25bcc6b31f3924d6384861d0e0e13cc00890a7049a2bbc3ed8b7886633b9476a83311d01217e5a18673092e217c54889151a9e132c1e48ef1162d217e5a189151522353c42f89349a9f338ca0e88532ae1352e77c8f1c926b2a4448a8b4311ce572c01c893507364e341df85770716149423a8905121e2304438938304063b3a49ad0591336109477c89351e15217e58b88531de2217a5a7d3391eca34725a1d5ab1eb92b6e0688ad995b22d0c56d83d3169d350683784769a732de45774b3784ba030a559cb3707a62cc249ac93516e92abe5578ab29a6f143c841441f8636163c52a841f077d180623b8601137d34ae079900a9a2f09b454e4d13a0de29fa684c5af18e9339677c8f2e99bf3cac7868f2f1dfe40ac7964b3d967a394458d83db1879334e2e7851a999f17346484ccd8dc2041a65dcca7122a46f48b94cb581e20132657c6e11d1d328e1eb8c38991b12bc2e5434d82360d32645cf0d1ec60b5c72a4c7b803e2882635ce091efd31666bc80bc98a32ba43884c4b8dbe13ccb20926898472a8478e4c1f9e1e3a541988f5098334f347194c0b89e2045c8d54aff9e3a397c1708fb695ef04cc468c0e711a10c2e1858aff07a22bda5e3c5810c092e7652a83c2971b1bac5c64b8f94aa367a1b4c14106d12e3608c836096f32e0c1e98bb4967f47fc7194b2ba1c63eda575c6391a6d2a0603e8b1a94df3c841708e6294cf099c31d87868713007400f83890fad288600e81fb06d9286e52a83be941753bc8774a059cce38cc1998e248707187c33b415382a60e0a4e1c0e70099270654093048e9b399c1708f248e8f1d342ef87468fcb1f94892493f8d4620fc95447fd8b721ff2005c90f00164e1a153c189054d24d61828b8a91bb350c53848c786da46aa427c5af15a11f8e08694a48f8f152c64647bf9a8613aa231d56908c61ef69fa8c788ef343ac277459389a2132c2c9889c8e6b4aec62846338bf618ca392c5c509a11a5e62588c68bfb31ec2f7cad709ea31621aecc6318c2193c5d343579676077c5e542eb8da21b3c59f428b8c9e1de2134c7570c09074e81785ca837f13bc8924179844e086c130412d84d23ef2044c4c3024d019e28585a68037127400d403d9bfa3dda00dc067007a022400d812d25c105860df8f8e8113019c00d80ed0036019c095812d007a1e24023816103a615c4044818b2b42558c1a68d9b193a36ac6c187251b11022601e81d30ae2019c04481790ad6006c2798789008e03141548ec705161e8c3cc875f0eba361417580df1eba29bc44694510d462702145c01b018a0aa4095812d008e0d5c1cc815311a1074e1c8803d078e019c00d812b025a022427981790f12011c0628075055215c42b584990f4e037c1458357005e369c53481530f7a074a1abc60305e629ac534428ba0da031415484c3098a57045d382f3285a00bc2fe813b02a63e0c0e989c31a5630e20b0cb8d00cf0d7421c8066813f1bdc772406786ba00f42b8801b008e1f1c03380f30315019e033835d1a960cac00d8047013e00f46a68b6905160d5c3f1816080cf006c023809f007a05e41ae8d4b0f4e15c4195878911120a2c175835700ce1bdc26095c118c117a61118b7886bb339400d41798036011c032809f01da00f400d804700ca027c095812d09e64c442b8856b093205e4987835d21fe4aec05a948b0bd217cc2fa8641064e29ac6f289db01d6136c2638a630b95136e5148dac82f3136c00d804700ca05e226dc01b008e019404f87ad07c60d7426d80b5253105e604f812b025a0a3c2f788d080c3321c2bb405ba60e3c5a01ec061109e00f421c805a807b1a5c00d8061011200f439a930f109e04ac09684f302f2115421e8555069a3b1c46e85f10f7d237649a801a82f3266c0bc4735825604b422d8555165505e60af801b025604b46c485550e6a23740bc87be8e6b006c096812b1b120d3449a469780360184044884f008e1a5c01e815f00ea1cd446e8a0b143a276453392228e6b006c030812d02561cd401e4935808e2342427c39100791cd6044804708b20d34468430ba8460f3c5e341f1808644fa048c82f1af500f6030801b01be07c404880610872006c8698425264a115421e941b103e2084185804701121a5c9878ec70f7e3d64095812d09e61cd4017854702ae15dc7ae85251da6))) (q (ReplayFast.packedGroup 6 0xd4450a4c8fa97256c2173c2e71cf60b8c71d427b897e09ec2e546558916323a307c49f260a076a14dc60f053619521a6c29d069a062a687c7f11a1d33ee4b78cfa84b720fc12d47c7a0963a82399c14d0f8d045e08b92488d0f1a1c39945bd8b7a34da6b5cd6b1b61185612b86149ec7026caa043558d1e0d526c1c3df1b05053e149814e83eb00740fa40e584f20392256c73b095928e622b8a388003116400049ef851e27ba3d5c0250f5538561378e14992720bc6494cb199621c3a702c2911c0933ee3bd8cfa93eb0a4c4fa48198f2a206212dc4f504b5059e2df81668ba311442e84e6f9cde45ca545c33d151516ae2d58b529ebf2d4c96d8c5c97bf2f9c5ef85af16753d5e30e83129ea71bac5aecf4b1ac12a9e5538b5c966f295459b46458cc612643224f518cc6127c32182fa9e9b3b8402e8faa9e97123476c4f4797c62f6655a84f517b13d1624f903127493d0677c8f4a9e7f3be47a34f3385a6352a061c0c31ca93c3624c8f0c9e5f4eac17b43ab9dce3ec40a083ab1dcd191617786449e5b132487580c125364bc4afa802f091a4aea795c4c91e231a2496143158986344c18a4f0f83fa03bc070802f02760eaa786c49706010e8e7568f8b1cb23f041d18fb6804f009c78e4f09a50e52942764203806a080c29c90bd25c93c163c58e268a5338c42948e2c9dff056c534435586aa529277dc3eb2bc139de2fa877f29dd2cde59b9230852b025414a4d89903e36225f0cbe11bed21be00d8414853310548898a90810736640228299117a21bc04190c31ced3bde52a92309de742e489283609dd7122c37384ea9dbf0d4c8d5459d89de4c142ce4ea189d613b4034952680f301e438e871f1f51394e7298ea102423e42769c21f042614aa3c0c1d90035030e67785fd0e824af2044c0c303b2006c1778ed306560224769878081130d040444dbd8c5636f26cac3f91b293b6e2878dae9db337a42784ed38932030a767caa11d9b14bc78f4ebf9df23b0a214d5c908513ae63b8819328d135860178de91ac13ace7718fef1bbe3eb2752caa11e45026e04d8ea38132006a234c46910a93a7e9e68ec29a5357045d34d0998f60b32552cf271ef20b5c73440279fba009c7ea40c381861ebc55284c30682030c19584971a1242440934d098186125c55284c306820cac1788126954b030c24b878186561a641c98d28818710e4061428b96ba22441458add04e22d5c3c08b3485170a2c5524aab973e44949d24aa79a1231f254bceab1bbe3a023c0c07d1b190a2e5538a9705162aaa1f2c3e50f013a6e1388adc9d2f42e41af4d2987220e1472a93491d1634946948f151d86400c78c4e95954236620dfc1bf093d3a4e375858e9d1f14d4ab248398bea382c41c4e718072010c71440c3867e030a72ad3491e4d36d61a989b8842b08540a440c38686030a4dcc9b9260904964148422818704cc1c980c306561a642228443072210b4444812507ee0fe42bb849f0ab629a46da4125824a127a2cec4ed09d6045caf54125824a29a4a99855b0dba4e945db8b35172a37bc0dc9218824b2b2c5d38125274a16746264d2d86da0ecc6964b738ab64492348cb0100fa2dd2061c39301850e0603e8aa881870e0435c86c7088a15c442a85690ae60e44026842d070a00445b993a505f6353c2018a5501860f1425f8255034a40dc0d08551093e465caaf869096e715c424f89b916e50e0636385730ae215a41c8804d22c651ec17d8381080539469838e8a9c6f38ac72b805d1cd10e0698a83809c5f3c747ec82e51cbd382673c904c9c0f2a8479049e39e423f9c1728e628703278c1ac825d070239e2700c5af18e6310c62989e715a137f62b49124986b13d461a4b19953a2c6427a8b248747185c1d140c381860f126facad715a216bc55446ed8dda099a6f4c1132515371e03484f096e7444c5f049f393e647fc74b47ed8ee24eea110c6d10d9e2dca10ac221042a0982376cd790dd91cce3f687332101371671b81211d25370e7a0852d1e8914a62948ed09b8316048764dbf8f82484a6dac577159631842448232874702941d14a9395260b326cccd991e9a3d5a6a0cc4d17ea12bc6a04a8f951e31226d3d013080516ae5af85ab16b10a5e9b082968293004c0a442978596352414b8d789b4b05647824d998a66149c7a94d9587f6006a6c5cb5b155213d45a84d89904e20bc41980aa971b4aec8188b8c9b070f8400d4d41971a40c482546a99a821aa2173c2e105ce3d526b2cecd0a7214b47794a6d96a60344565427b923a169a0edc1db0aea09ea532cccf21f1196e5368a64860f0c1c32d4ca7803a4fba455c5b11669076e0ed82ff04f6329c6fb8db9237a45cc45543cd9872303c1e68c6299774b1c6e38604995f2f4c5f283cd178930162a584d096f319740b547db94aa46f20edc27b05ee076c361832b152232ec6a641db85ee2a4413d8ca709e6004432e866703b6072c0e0817f02ea06046578f5d1a9e30145bc87070fb645ca5bccca7122a132c8de83c91efd076e32e82f704f615cc0ed8b79152235925bcc7070e1205ac5bc8de89acb32ec7ae45dda86617726a8c19b21f1353e77c8d269a27005ca0b4c8d89a232342654a2fa94a28ba667c0ef01c2066a608c1c1180b17549344b8f9aee4a6c435430b861650725bcc7070b9a1aec6674b439822) (q (ReplayFast.packedGroup 6 0x41b44e88473120e249c27e8e53065a0b6a044c3910e0e1c2430e8011054607ac64e860501120f741da8d9f089610cc73e408988060b3c65e843b020a022219fc61d054650c40f58c9d0c0a125c2eb42db9d5e3ac48158e9c83d70a8c64e868b0eb60ed4575411b8162046a014c49f00f2004416d840308b200a419f834d070e05dc0c181871b4e15dc1d9930500e2156c370926103d6098410e8f2d1c110d3616d8403093e12e42bb8785091e156c214816b216e0d3225cc33f00520b6c201849f00f200442b486b30d7a295421784b90986038407787e5200912e66e884c919c243ac36e44b79e9a3faa19fc33f05b60e146d3807905b6112c1c2833f0806127c1da8643002215dc2ad86bd137605aa214c4030aee369c247838986ea05aa19fc02905b6100c24f8079002215a41c8844b0aa21acc35e8a55015e338412e81a1034a35f41c484c3231e0dac19f4389899201340178d61096e0cfe41c8494815f100c22c849f00f2004498280710c8606fc85c84c319060134441402985b60e441c284c5009a00a42e3840308b2127c2bb8da7091e27f49828a2d02f100a624f8011067e16a4201849f08fa0f1c34c80110ad2510435986bd097e16e452a87e519c206349d280af101e0e2401488fb24162eba1c4cb9b0f6a2e4a057c0af17290d366aa8738867f100c35e86b314aa369c2bb85cb0c8629cc0b542db893e01e400884550d7a0cfc233843b084a0e1490b8df105b61f5c0828da509910cfe35e8455093e0044233843b084a0e1490b8df107120b6e6f8855b1af90a6e2e78a66849718849d895bf0c6649e46c242319aba3a7a0c4d1ff0e923b0a067cd5d00ba47fc78a4089872210941ee804d148e0b3c00e801f27de382203cc6c900f1020e009801f1e9501e612580830cea0d0c19f80110d861ae436380890602023c04b807922c63a8430280cf097e12943a891631402278432c90292012382428c84bc819f1ae436380110d86022412580791d42181404186750602025c2b887510686132419f86c3011219647048e5d0886172a03cc6c30312092c041867501120c0404b809d0ae21b0c25f808905f21ae43c482d306860cac008842d00f21e8c1cb875101fe35e431287cf046212bc2148ea519de0a6c7644079888610b4361808905f2004436386b90eea1e2416983430656278416d838b019e558c7bd86251caa3a9474a807885b70b4c1cc8e1910461ad20c4c3430992092c04186750d8602241808097013a023c36386b90ae23c3404482f9054632741698343067e0cac0088439085a110c25c8b3714be172ca93834d0a160624353868716d233bc7678ebe831327841cc8e190b4d020e195824b05a63dc404181892946004404e83010cc63dec396872723b21cac39486210872110c1cb8573173209ec2d18e070b5606ec1e641898656092c1698f712946020c21c86211e5e0b6c21c824b068600446d482bf1431030e2fe874119dd020e0c4824b1ee23cbc1518c9d1e1a0b4c1a1833f0656004421684430186458c2a181ad013a15b4aa18f510c3a1ae47bd84b9101212fc25782d1009e007c28e8a210106072c35ace071ca22d4c1028e9e8a8710e40c4824b1ee20cac6a686c705b512e63e384ed0633097477b42db8aee286435c8dda8187062412586c30656030c1698c228313092c7b88f2f0ae6092c7b88f0d00220b6c2a5854103120e2c0bd84b91db220bc41486e7063112e61c5815f0872110ca20842d0a4a3dc4361824b06561a6400886b90d8e39ec15e82bf14aa0a9c7bd873903ee1eccad18d8b257a17f44488e011152562c0f08c2d12ae2afa16dcf71073210e4125832b00221ae436382db076e3bda16dc5731432374a14bcf51195a127a125c6c9052e3dc419f8011093a12e435c86b50aea197c95985710f521e941a1833f065610e4221824b10ee0dd4894916310f1092ea2082db0e2e1e6c3d287890c3a191c34c8011152222ac1a3916315fe0e8c2a18d8b0bfa16c453784bf0b9615e448e86af0d9a3bb4729824b26923712776cad32b262b12455d50121dd1ad614b8011067e3dc425c90ed0c6e187424e829921220d0c35a91bd087239bc7bc46b585320d0c21c8f7c8973127430e86b50cba1c2438381db15d62cbc4fa916504ba3bb214bc6c9052e12e42ba801a91133f6478e82e31f6d0a5e21c84b90036025404686c31ee20cfc19580110ae615b40ea81cf0d721b1c14b8ba708360e3474286559cde353220dc41b07310a5e42a801b00223b1c14b838d0ca90a5e1cc851f052e458c3cf8888852f004414b901b111229a41b98d6119dd19564478e8521fd12e625c8575087212e47b8841506860cfc2b68f790d721b1c32a47db91562eda32ac011093e1b743ed8e6e8973110c7bf838d0c4210e42228f71082a1b0c0088f850f1215c43a88877124a3dec12e86250caa12e27bfc439088a3dc420a833f1f0a15c42b58ba70d721b1c7bf88769f0b10e47b8841506863df27bfc011093e1b7450d838b08353df65588b1716553de65958ab0815f02bc5db4f738dc257aa7b8c6c301113db63a7877504713d966bc82d09d43198c15d82f89cf728646a644b9882a2e7c78e8fd90972397a163c2c71acd386699e82bf297936c616595b321b2386269bc9191d0a15da656ccad1a7d0f9690b86e107c90b6e16d8d4e942b) (ReplayFast.packedGroup 6 0x41b403580d3039a4a0c69f921b092e19b417886b723f6352c3028717042a130c07a8863199200c49ae42158462081449a41cd9ea215a416986990022460435b8d4f1a96181495e81eb04be1b340e6864729390736a1e897f1829062603c80d700520fe40c4839507be0fc40088855039a18ccadf891b09920314154824a839b01e406b81890c6600a41fc854906f9062601483f707f2062406b8391070a01e431982d300220734ae08d4b019e33bc24b8f571afe1a2427541cd80520fdc1fc81890aee035c1f8885507220e1403c863305a600440e681fd1a9e033c0698f5714d215743ad41cd897e4d3c2e58d7710d61a2c2ad92c3093d06261c88569039a06242a841eb958a30d4622418981ae01e4adf802907f20f7c319878707e221541c881eb04b210bc6c2861d031243ac14b41eb81ae01e4adf802907f20f7c319878707e221541c883f700220a0c9a784571b0a187424f81891a7e0a5c26190b9018228d4026857a839b035c03c95bf00520fe41ef86330ad21e1c1f88855097e171c9a784571b0a18740c4cd3f037e0bea0b7cbcf17822f4411f8bc882ab30f461f8ac3186e2a6c5a541519272232c19c40d780520fe4014867305f600a4339849f0c8605ac1f28d551b721afc1fb89b901ae156c2fc40d7893e190c9ac807100f2004489281bf0aee42e494184c309661d5c1bc842f054e1ce4141804d110615ea069d1ff03123c9a035d1ff1e4100a601487af00521e9c01483fb00d501be29985271fc901ae03c802907c6006c2b8849f0ad601ac818801b274a2e9c1c895c080d7200c1f190310f5a0fd400d806b0c664e946a58ba71a9e2aac1c883f514d2325487a851b14be289c0aa920910f901ae0698713106e1b7c370955f174e0074037806b255a08545348a5f02f240bcada40d3a062006c9d240afa2ca33c41ad4029872600a203dc71d0e8900a63c0802900f6208441488371b8202bc06983e103a215cc06b40d3805202bc03d8821105220dc6e0839110060e1406795c115661f4424f80110ad22aac06993a50d8a350c38b81239df212b479340af80f601e40148633104220a441b8dc1093e02bc1f081d10ae615b40eb8f45174e352c5cf8a6909d23fea057c07b0052208441488371b820e441c280af019d034e6da86dc819f127c2bb85530ab612245348cef1fba3c7472f8fd51f4e24cc7ec40af80520e141c8807b00f218cc4108829106e370424f847d0d9a20bc1e385250ad202bc9d28d4b16d62e7c27186eb019e100c1e28255034216942918551098a171c558828b01a238944f9836f1d15033e5da8891078e10ec1ee842505162ac41368b75175e37bc5c18b8b01f6077c2e8407b8f0200a403c807b019e15cc0e8856d01a6147c091853721ea146c00b802503e6111c2df80f5233a570467789ec8247033c0e8857307c201ec06bc8031e8a34a2069c02907c215cc0e88a69174e1fe43f78f45193e3702067c07b00221fe421e87ef080611646b8826680f700a403c95bf19ae18cc03d83f307c207442b9856d10aa1e1c0678a692b82146c2e090930895033e7a28ba680f701e40148cd7093e034c2ad857700f200a466b849f01a6156c1c2839108fa18ccadf83c70022149429e8469015e4e9474b8d4b16d62e7c24680cf09863afc8218f0f04ae344c14583150a461ecc3e68ab117662dd403d8b8a819f353c264929b1a32033c27284af03fa035c2338282815f0e4403c802919ae127c81889c107ba10bc05740d380f200a466b83910246034c262882302a24e945d34151805201e42618cd70b3a33bc1ae8fd881a700a403c95bf19ae048c24f80d319ae4e941c88a69174d034e1c8804d070a01e40089431206226e4038935907ba28b4441904d10fe098452f80d282470e4424f80110aa215a425f84c50fca01349d28d4b173e2d74821825704ba36ba069c04d1e5900a61c986bf005102260e6801a80531e04014856d00f200a4044865d0e121c1c069864707c20fcc0d6849703ae07440a881eb03fa0e142178db320da38dc0b7827b1562048409182a9050a14a4ae085cf192a1e1c251428597562e0455c8b9084f741b464f90af080e29a4ae085390b9e4dec43141eb802201e401483e101121974384870703ae07440a8861d01a60fcc1c2844b22c210fc6cf86050e5e0a14a13827b0b46208c0f5428588962e3c53485cb03d70a145d3415185460b3c5758c9d146a0db2069c3e107e60912044c029038e075c2b6857307c2127c81881d107e606b403c80110112208441280d303fa0e142178f451b662ac46a58e370242054426285e91d7e57040358f0e82a32a5c68c40d3805206b41f983e103a215cc2b681d70112209441086b3038e127c81886ef00f20e142258c0d1e8a2e9c29480d31d2e17d431290f51a26387c4df8eb281a728bc21095c081131af424f807900221c4c41b86df0dc235f400e801f0fae4ab404481ef0a3a0e146f84089803a04148178f34805300a438387090cba1874377801107220e14044833f1a8a100c21d86b302d605442b48a7301a6172c41181ea850b3d7c36b41eb8b962e9c14286d6811300a424b8385072200a438387090cba187403c8011011207ac22c83dd0d6605ac52a8d9f089610cc12f8da683d702241c887070dde100c212816b01a636cc2bb85250aa2131425f8cc9024e)))) (q (q (ReplayFast.packedGroup 6 0x55041f883f901be039c0178daf063610c4003923f23050c6e099848f280e49343ca84f308962e1c42a831b06a6173c3118604897310c40038d752305016602c8d76895b2cfc8ff942a89571f64ae7448f90520fa48c14487893e15dc530849117d511ce2e585770a2a21aa22bc08515f510fe2af8a6a8853251424a42b38c5a0aca04cc449113a2012042c0990109108611795c087cb278cab2806a810b4afc04243c5877a28dc8ec43c39a8a4bac24a40859ec602121d5c7fb08d10e8605384aa810b026404243878a3e0e621bec77917190c566438918810b15d4042427d9b9e0c02042c085070e04cc13e813710ea4934855826329ce012c084810b029e0c546a48a91142e2c0a042c3f30266039c13e813702164934855826303a20e1c2b981ad09e602148d58537168e25242b694a5233204ec1f08dc907260df45d38cd102310df6ae0897d06f90216926827d2156098c1c381ad023a0f846a493a50bee3be40428e32870f09f41fb94fd1bd90e062c884c686fb298c0e943798d4631121b7c28f00e200ba1aecbe70b622cea0ddc5ab25b606ec62e42e785ce162a1adc38d0f950d366c48566867f5024133432da0aa016a18ac3bd078219048a442dba5ba3efa14bc61710c109960ac82648517209c40e8b6684cb02fc2cd8264850b30745a285af182d09c62f38a0284974bc487583270f92167a118c8991276469c9f2855881a7205c0698271158908567f88faf00ba3b920e6d1ff1e4906ae12e815d1bd1068e1358d1682634954a9e4123880e04668578e2a819f00a48e580ce81a7205c58840cf81a6091422c8123019e03840088029258a15c44fd85730ad210cc263818703fa1bbc292870f122a526432e8385042e04642f48ce1118619e425b83ab1c1a1c8c77241238052402c06740d38876033e2b885730ad2034c0148011024620ec40f881d104220944258853019e191c24e84970ce6197433382450356344c0828131098e02dc15385510346046413241a38ffa166c25a88c282630414062828328821bbc29283c70022152c29e84c10b72494cab7860504a219e418187150062068c1c2844b14b60c6c3cb818d039a117c47d88f91132232c098833506723be41e18ceb15ba0e0471b41cd972a311c6208ac520c22c420d5c02909a2048c42980cf0ce60914333865d0c8e207440f883b0ae215cc2b480d3005214f426581ab21d652d460441aba04a068e57d8b6b156a2f748308be482632c8c56894d11761048e0148011024615041c381310cce37c4014871082634bf4a9e870b0c460e8457441238ae615a406980290022033c3398667026204140918245070a068c2258711105e20a437094d52bd6538a0d1d2552829048e06282a9020a344c0088ef107ba06ac1c2842508ce1c4482d8df1235a048c3cb413180521344067866700220e148d6871081a700a4a8c91cd0ae215cc19585250052033c48a906d08723954201839b070a0e4465a8e9f1832046406991ff08e6513478a4119892e0462069c5730ae2100c0148d2b0cce1974069842d07220e1414189150022111419586ef0a4a0d14071903719c204c4666916504ae341443f84c70a1e230c33c81a324b601f46fa41a38a9e3fa208cd243219e046412e91ab19c1034e19e80d2826311646968d090b721544091cda5098d034e5b6873e819f1c3c014c24b042a01e42b58569026208542b4856b019e12641258029012e023c17782f5013a01d403c85f70aa60b4c1e383f1070a0e44118828501a65704a998a691006131452f855d0abe12fc6a78ebf02463e040aac5391a31048e42a84eb04ce17bc0f592bd01861362069c553050a17dc1188699078e00442cc823f17b6096406986fb03fa055441481a30fa247fc78a871f0245068e95d8883170e47ec956415583fa1a640088ed909e2068c07b825702ba157428a81cd02aa4614565424b8052033c17a85f705de0854377855305a61264118c231207222d445b885910ba092c7e3908d1ee908c61188f22850b3dbc78e827b9f86121c81c42319e3208c477e4259a3fe3c8a11fd1ff1e4d08c69b2939a842b00a41fc812482631ffc9d84125824a00a4067809d0aed049609287650052033c092809d00f2200c29282d307e20f7c2188447070a0e441418d4f01a604c442f929c826301ac26490eb0429049601483f9072601e411880cf093200a404b808f013a11a4adf86330a4a0bbc03a82d3078e00441f883df070a0e4444187871a9e352c069875b03fa06e49a7812500d604c495d91fb253a4ab410a413183d604c458c41258d3216a42dc84bf047e13ac7848124847f17f40f58dff164656945724231846208fa125c65327362c4a118c0110052033c17a8db90eae08c211fc029019e0bd46dc8d550932149404b808f05a601e400883f1070a0e4444182310e7214f4288850d005e47ec11f8a8b01c22e1a11fcd5509924e745c381fd01a508c635e816b15d219120e6cc991451062635b80aa81af4a3c9c740cf8312033c01487550fce1fcc31080110d6e3d5c3028d7905f5033e01483f707e2062406b83f9039a0e444018431070a0b4c03c86990aee033cae0849705e201ac06985992bf2486c10a84c323fe33220e6c02907ee0fc40c480d707f2111c1c894411006149421887ef0ff20e143e883df05a601e41e380111ea2) (q (ReplayFast.packedGroup 6 0x398a214c5a90852150e6ba93a8885316a4adf86330d164b0c27c845b0a86078c08e82910136127c0998151098613bc8c7842900de1c543f28495274a1d2238ac09b010a15a429493a5144a18b2214c55b08511bb62a5829c8a87340c27cd2af0bcd077641f81dc890b188403c86ca88e7360c1cc433b813601e2142c77d14e507de67b852f1b3506f6553828524b50036488885900ae13540068484832f1cac21f412584ba0f0467840b7830e152c93480b7098e049435e86bf189615040fb80b1020a012c38a80b3002215a401481bd0f06076c0cb86730e0e197438487cb09f106f60c3854b24d202dc26380290ad2049435e86b30d7e02c404486b1020a012c38a80b30a9a150400890cb093a0e2c6f892170896150c3e582bf1435065e3c181db0ce61c1c32e870913ea0b3a092c569030e152c93480b7098e065c36286b70ae202c402580890d620414059854d0a820044092838b087a1fe43f787450a8635c450d858f0e72439437641978ae2061c2a59269016e131c0258d1301121ac42a081f70a4a0044062819708aa335c5ae82d31e663d1c6c585fd0eea01aa0cbc5690ae2061c2a59269016e131c34c804b1a260224358854103ee1c54059854d0a4a00440628125071606f45ae8f5323f620a424c84230676496c553889108e6519c3cb819716922aa45ac8a7d16811e5e6198c7715ae29f45ff41978b5e213c5fc8197185511ce59d826b08e50cee173806a837b49a405b84c7024a56fc34c81050a4a03140af8495093e432c16987971e8e362c2fe8775037a229446691ff06751dd6a338775109d1e5e6728f3f1e822a9c3c591ff1e91069e0d3834c8f07127c0ed864309291de68d581da8eeb1dd412d826d1d351dd65a8893f18a513e6044904d1526007403684f88eb744941df4745924259022c5c58b203e3ffa2c5d01f0a5a3fda2acd113168e286a291c52315ea2e241e98bba8a47148c46b8b2c8a470f6c1e88b0a8113349c0448ef885ab0bd400d408985a6327c04482d48a273c8475b83331fd112e67b1807888ab20dc410882f0e0e37ea1a1c01116ba2e7a19bc0850022333a18dc4eb06aa13b2182d44909950a6e3d4879b1bf5098e042862c84bf02ac2f3415183a60c02055c7f90fde031413185c5013604740a88007087a0e4415480ab0aa215a4122841904be1e0c1da93a50636493468084c30a4629c4aab415188620542138c3010fc905463fc87ef04c6026c35b86c501be039c261849f0ad2054414787451af206fc19b935682a3098c04d849f08fa15a407584c301ce037c36286b70ae21fe43f78343018a17142928699010a37dc0a88dcd04e218ec30290a519da162c14d857f18a909c608e8455193a162c6ec8cbf195105461d2959f04e228245098a1d13b20c140a8855884c71fe425c809b0a26179c26184970ae2098c3f784f31b820b4c0e98525087a10c46ba858b23fe337a2c5c0851431098e04d82628a27116435b861d013613cca7385130b1629542b894cf1451162e6f389488a2711640e994fd173912e614782a3193a144c279809b051e20b41518c9d0c72149408e8133083212e42c582d105a61d26027906d281a2cfa3a2cdfd260a3a4c818473f84d653c2397c3751ced1c4e17095588e171c746ad46fb887a100a369d61d194e2baa364c2ef00351b1e2a090f68d7301240e7954e8d63072c35846b58ef62bf2358c08518211aa630986a88b4b0db4b0e41e9810a03ac2d2417382e607a22c0c7f50fd21d742c086768d0f2d9416781da8b1310fc130406f80de1622329c2f9003512ee19383210be61a3c22d84ba8c8b2784402462d85a621ba142c3d305091896425861f0fce1ac438389cb178d188e2b48314819f13cc06745f99e2a4f6c7b345f79f763b5c7568fa113263f022f7c2810baf04342eb4087810a021c00d45e7810a471c2d245d7810a006c09b45d1810a15da2ddcbb310862ed22d5c0850b4b006c099459f8b764b0a2c5c81f0b1516662a5900888ff0a3423f458b828a37022bdd2b12441150e14186d28a531f6c5d3451186a2275a285c4f3005113a69ab8dc705a1119e2338a5e89c73eb472b82e51e2906ae12b81aa89bf3b0c77182e51c5513661b689f6867f0ed419f44ada50e1bac642447397ce269c59d42bb903e38420e9c3910155035e349832481570fc415d86751ec60aec17884f301ae187433191c7249a539c06f80e701d6131426181d322e21adc3f787f90c3a021424b807308e615dc0038419015615744118a7a88e715442b494bd08e6393c2e744738c0a00ac26c41d39b5a54fc5c340d7a38e0aec7b180d71baa19b417882d3010a047424b81d30b8a13042bb8007086235ec53193250aba324c2568a7a83a7375416984de81af3d8c15d94e701d6112c07380df05e20b4c042811d1baa125c03984e30982035c0e98473052200ba06bc52501ad138e6ea84df823a570406bc0d7167d13662bb852323190aee1c282ba895b3b44716805509590d761ae8bda895b38c41078e2c890f137c79d41898ff21fbc0c443ab901e531215dc2bb07be34fa18dd5c1181a12b215dd54107e20fe404284f30f2a0bec099924d29ce0aec15c848f09b20eac26280df01ce00bc6d7831b282a121a26cc13305f6501c3ca954107e2136425c89dd0895136609982fb05720aeca73924d0f2a) (ReplayFast.packedGroup 6 0x22453140e5811203923f4c08913fd1f8e04489ac8fb7022465047d78112289a3e7c0891a911f2e04489d28f9302244e6436d81120db23e3c08913dd059e04481668c77022431d46a781121a9a398c0890e611ab604486ac8c17022430547b5811234322ecc0890bb1175604485d48b9f02242e745cd811217322e1c0890b851eae0448d588efb022445c457f811215fa2a3c0890a8d14ae044852a89ef022427b44a9811212a2251c0890945099e044826684c3022413046d985a61e02357c09b222119ee0448c968b1302242c44325860219ec33a80890cf619cc64887270e524ed405a833d1a3a0c946dd84251a691a9662f8c67187633ac5aa467b8112187c05a833d0cf61e9444793b5192219dc9a18d1d064a1ca439384a3092e4aec4ed8de515791996b0e81da87cb0cf404280b528c602d42ba93b5064a347444780850cca041494e83e50ece109435283010ef64a1ca9546a58d4a1dec0ed85368d4b02246dd85cd0ce621521f2c085016a199494e8575276a0c9430f83010c3e02140828d13111e10542b68529272a0f9426084ef2a5519962ba93b50cc919ee3d28c910bf619962178d1c81970224065463180520c0230ad0e523050b1e32082c68ba3399c0d98ee489fb022435743c3904e2bca1adc09b1b750d2e3aa87630c090cd604482770cc90c7e8df921c863705046c842d98112156c45c42a9870a3c5211ac2d3274a006c0ec8ec6841f15b428f41f786b6112a0a8d2bb25360c6a095c6df2576302a085c089145d0426980958b133a057c42d40d781ae292c58d40d796862c7202ac08909e6015419581510fc6043409583550212035c10782d909e60434195815106aa1f8c08480d700aa083c178825d0c2a042c48c892504ae4a6c14880e72332174468284c68217043419581510fc6042430a8321021607da107c0890bd617cc357867683ef039c18f405582a204ac06280551e3a3c9479186f702120434085832b05520c0c08784f30cf60cd417d88c916ee56dc5d040558c360424086812b02160cac0a882a9023a01547338e651cbe1bdc33d8e4327ae259c49584fc80ab0cac0a887e30be604ac127820f046a07dc02a86311eed07de0fb820e846b0cac095811d069619ec11a8f6e869700dc08e86f713661a94084810d02160cac15487e30be60c84181810f04ba03dc04284f3082219ec17d8f6b07862bc45bb8495170a0d2c46988e525b215ac5dc467b8fc617cc12786318bae347c30a420f82120434095810b0656054415487e30be60c84087824f0822083c02b80551f8e3dd424a85d70c2a0f7c48c42a985a632dc9d2420f823a083a0fbc11d248105460958151021a0aa498281f7093d0aa609595cb03ee563408e93a5007a015415495371e490aa608e8e4683ef022409595cb02a204341278257118e00f4087810904ba13cc08e803901ce07dc48b8f250f5e125c8668b471292239c6648905233218c425e88592642154c76d85d083ef2a4424b928f03ed0546044812b05520c041c98150855304acae5811d05510b6617b839303a50aa616981f700ae125c47341f7aa6e503430d8f24811302240fb8cd5193a349c16c804512a222f4486944283ef031433d4089811236ac15480c519ee349c6b5945b279a4bcc6db852503ee4d146d1467b81120aa21a4c67f0d510ac63f487f51af10a3631c8a0a8493211c5f441ff88a21dc44a1410180ae2d82028c6110e3e00d414b906928321f543e9890500a2241a051c53900861c7c0a0807f21c229dc0f887d50fa62414485826b03fe04e44af925d27e64c4c0c9921d0ee223bc47888ed11ca09244ad83ad014619ec15840a9808614e414b405180ba377c135813927e6077c92e871f02820a3429c80430202103c33f88b100a21df43138e6a80a30144054885682031dc4228819302820a3402188ef11e223b447289910492256ca02946f0202189c378867b06921b623cbc2df1b951e0e3a095d68efb222c4cb946e852f0a5c972407f8c221d2c89790e080130484019887110f601fc004907e87670ecc6a4457da60a46ac24f43cb8da20d3a122c2452bfe2d241958c21089613cc6188085161a15c42b58c27185205940ca857d07aa0f2c5c58c030cea3362122cb4907ea02141fc83e3161a09ac1e384f318623084ab488fb1132300c0c983c704d606dc0b28245184d116622c878509ed1dee2fa8809059d1dd60a0871f2259175e2eb9148885325bc21446b181121ac226cc83309b115863bf956e804300842b042858c060a122aac0890aa905ce0cc81728e9301a450a46578136195a0f1c4f303c51c5602580f5043a0224415468b851e2cba0fac01503e9039614780e48cdb0b4c7a2460985a62f82300c6090c010a66169829888b7116c3d5456180263d2a27cc0891d510a162fa828489b712bc53842518c0a12d412844298ef61f721a6c451107a1dc440d4341aa7a13cc008884b100a1d4c88f43138cda0c4a0f1c34109f2116c0f180850d160a442f380b50136539c055842903a63cbc78683010572187433a8f5701ce15dc0178517069910a627c845b0682179c6ba809b0f8610a426184ef0e2a0d4c3a4849f0ac2136a3a4c6af21211c5627c9235068110a6362834189f210a41a0809b213d10a634592c308521c543a2c4c50bcd1c567f38f21278e243c45f809b26ce))) (q (ReplayFast.packedGroup 6 0x338c0c186e10db61c1caf5842f064606940348692830719bc33983c717da338c445801b03b618e411282cd003a0694034818306e20c84349861d0e1227d2349c5e92049060e339801b078e076c31c8225059a19bc44581a5030613cc00883c10732207c2668244844b19cc1e3866f0036076c31c888b044a1dfc40f816b0e210896339866f1116006c1e381db0582060c112904d02222a146b342258ce619bc445801b078e076c160863906a21a4c251842f21d6132c26380ef016a08943e346938ce6006c1e3818303b618e42798011103a1a4c12283990afe24a20c1c66f043e19cc1e3801b03b6222c0c38497030618e40bb89b50aee06a431181ef04c1222e21d899a8ec306cc577470d991e27521a0c6730d7e1c343b083408d3b491c34e487f8a16020a43ec6c50d6e21e22ffc7e90bfd213e0f191828fef037416447eb83a60bda3e4c4f30022358238ad56d0f2508166918513140a236c29a91ff03663c9474582050e291f0e7f8832f1f351eee8ff8f1e8eef213c56b47739e2e3f044188ed68e2b3674870459b8b360e020bec1c10396175400886b10e2a01a40be476d816e3a9a3b5c0b525391d3e837839e87630ec41dc82f68ca746f432944b189621efa320cd790599022e0458ac68c170ee432082cf003e182a382c4f300222ba21d2c347074a439237fd2831a4118963f387f30c4a217a065c0cb05f11bf617c830100ca3d921a6cd97069907fe6cb81fe8de3365c4a140519b2e0142051cd9701451bae6cb90de8dd3365c4a346d59b2e4c32366cd9724c91a766cb88ac8b5b365c4ae45ab9b2e25622c8cd9712a916263fb87eb04cd14167368ce70942031426744db808a3bd2246c14f164d122e1a887c688df0db416743ff9b1e19041678ca719e90f7e7478b632ac90ea626790eb20490df61ff8300866b1b8473b95b303b50b7e21d8b3a82e305c43d2850b09e6004416f8cb085d314fc9ca42df8ea205c215bc5e9089505c633784f302e200a432c429f824a413414642458c3e173430242438516536c35393b0847316442c441c98c2e4b9485189070bc6258a0c8c14508dd059e32086d4821b187c3d2867681cb09d4ad640db875220f4829408b810a0044049808b0669032698282348107125c095807b893a076a011cf6300070a7c5d38bdb07be0a7c042850500062fd458d8c6507aa25d435188fb11f223f444c88e5119625cc0118c4d0d9e566c0c88c6300f615ac62d407b8c8e021458d83d5056e01ec41086e90dca33ec60792e905be469a03dc10d00f603142d5407b8e0a0ce2011c08516360f544ba88f911963194351810d01364aec27786eb09161234250802316a6032406280db01ca0ce418183608047021458d83d512ea23fc47a8c652342136c62e400380060ba41d29263000e13f2001c0230006118c17483a507be0a7c5ed8505108e1134042807b17ea2c6c62d83d512ea23dc66c8c0f0ee6059c62e8083189a1b3c4aa87bb08620912041c43106f901ee2b582e880470ba42b582e9074a001c011926309f9008e0118505189a1b3c00383df17b6141401181c9010a0adc174869d2ad223dc2318849108e026c2268bf516a6316c086807b0eee08e43d987c312aa09143b98cdd181e0c0c161836080f7127c89284951de63fd400e92990fad008e282808307be02141d282b705d21a74ab488fb127601ec0118647048614ee3758bf48487043c278847d18b6477c66c8c0e80f7043c42487890fa2026c36686f114e213c426d84b1091620ec3a787c90cd239cc80a807b2019020e1ef8505010a0e9415b82e90d3a55a447e897310921e243e8809b22da1bfc29d86cd0c8e043c53884f10916020c41d84b10e9e1f243628e75201e405c03dc03900f5020e08784f10916020c424809b0f8216b4121469d87aa2c6a29dc2b722da1b3c626446381364afa174c08507be0a7c2798bdb0a0a1f4422e8b3d056e118c47d899111fa25cc631864f118a211c29d8de3102a1dac3b686fd0d421a7484a828705120ba230cc055026d14162798c6086ef026c4e1435b805e14544bb42b784e62c6a14fc3df074a2fd414f8393056e3c5c1acc2d323fd0ade04d813306b60f1c22e808501ae1d443af875d064a185214fc5e7074a0f7c5fa8cc30136340c1ac82b70546074c22e808528820ddc02594c12b4204ec14f445f83763eea14fc2d310ee3e8422f8fc11cb223ec4728f17006e186414f8b7d163622ec96c937e86ef02140e98d0306b20adc15c845d05a621f443b8fc11dae396407380df006a00bc0ad8fb906ee112c3e885051e2d21f60e9839886b3074c1ac487994ea1f221acc10d06b121de5118b1a87bf30e48698bf486b7043415b83df06b335ec1ad835890df0e4c0e94249879642cc12443b391022b6c54c408981120eca0a9c08902a5065e04481968537022414d45ff811217fa431c0891da5167e044859e8c4b02243124581811216022d2c0890b490626044818883a702240e944ad811212b219fc089067d10fe044843e84fb022413e40bd811202f2430c0891b61217e0448dc090af0224684483b8112334a10cc089043120e60448c58906f02244634833811235ba416c08918f505e60448178905702246c2428b81120a2a2f4c0890bd12096044894090370224527481781122a52404c0891451106604484188ffb) (q (ReplayFast.packedGroup 6 0x73c35f849d0dde0e9431085750ae6385c11a84db174e56646e587b8874b0194310801b03b20a3c1d281cf0aea15cc3be87f30fce0c8c81383b90fb50a3e14785f50efe0b3a3ccc6332b7e36823bfc5fb0e5a3a123bec77b0ecd1d66ad38eac8dcf02140e984028d77488491c8e228c331864099433981a20ce21d2c3a52bd51ad66a184828d5f001c2c4463f88ca461c31f46ab88ca461c3de461b8b6249c230bc7591ed9181e268854b1422132a2cec65d12511556424814504cd14c676c86e30dce260a296c4c90996200c2e540bf9bd200bc05f90428a571e643d1882a8a170cac9a4440ba5f602fe05f826087771e946484087803a004c4a78087286a14aa1d7cfb5222a3e2a1cac84510862f52188cf470b3a08d45b54287907a263c3ef427ba60a56cc27841ab8f7e13b4395872d035505b66c581651631040631586f7137d036e022847a806f3ccc013c02701b600dc03b849702da04047eb85331fba1e941ca9373075e3c7457f855304f63dba080c287098a0a1c06d813300520402143c16d00ee036c72f8027092e3f0c02b8f1d0622507c0d681d121163eda0b6c077006e14940138edd2b9214e49a28fdc80ef036c72f8fd91e3a4d9c1dd88bc806f00dc06d840a806f00dc1c88edc806f036c72f816d03663edc14387af004e3c748ff90a9075e3f7401b80db1cbe3f6c0288076875f18e4147853f0e5632441c1861f09261aec628428781b62aca0b6c0db1cbe00d414387a102da05047d38f1d01b647fc1c28afe850f242c1558f1c806f142c84840279faa036c72f82871fba3c7401b83af1dba14c401388bd121a4b92013c3af1dba3c741438fdd01b6237c0138e2e875f0a1c7ea8fdd0a5a036c1d7440b9e3a2bfc8ff43af9e3a47fc1c88afe850f0e4c06d810195fe352a06dc0db0db2352a06dc49d1112352a050c78b039101de1c28fa6804f3f542978143093a397c32380431fba185c38e840b1e3a0a1c01385eb0c3a01dc7e195a323fe436c080832b2aaa0b5c02080a1064e10447d340779fba3c7438e852f093a397c323807705a60b5c85490b721b601047d340778a5e4802013cfdd1faa127472f861700ee102c78e83c70e3a14bc0a1864723fe009c86d8f8305a60b5c03e90a90082444c7d380db09e6033c1d78aba88173f5429781431cbe102c7db40778f121ebc03b8fb687773f6448693231cbd0ac6158888e864b1494ae0910b00dd0c8e3f38322862f19d435a41bf893e06fc9ab419999f209f20a3c1b9169901b600f961d05a61dca018c8010649003631c806d006219cc16783b703520e6c00686ab04ba093478b8fa107321df49e38e491f7100c6355863900621e9440a838280630664355800d00da00c41db89032c3a157c3d840318d560e64006c63900da21048d581990d5600c424b825d049a45942aa82cf0d5e00340a383170d86132cb06812b09a22efc50841478c7201b48d586ab04ba459416783bb051e26844fc84a2801b02840608fb51cb23c5c7d980370c3611dc77c8905001a2bfa018c841028e1aac0368639059e0edc0d4877f0096187446d85ed0d8e181c018839b26923cc47948e4908ed1dfe420814700961aac036814b0c720b3c1db81a907360a3c2ac87890f4a15c478b8fa11f8226249a48fb912f63b7c3bf41478d5601b40cc814b108218e416783b7077606a435791ab04ba093412a828f005e125c0a385590f5215c42ff85d72576110c223882b1f7e3edc7a3822925a9051e05086070bda187c3638e591e2e3e847d98fc11f7200dc14381470a5a0402420c6ab102b3c5c3e3c2d31df106660e081990d5618e46a382d3035a3b5c3e38f171f724c7c7e047c78c72351c0cc819f0ae6147c73f41998d5618e46a38199033e15cc9ca81c10f630b4c3d6cf170ade47fa3c9d3cb1e611dfe36388330f5214da3adc213043e0982372c8450f26265c4808ff88d270114738463f908a210463f447386663c6a234c7ad08d111c659c8c9a875b0b4c9828e4c80b725ec02d438f8c3a0c021c4c4f5189d0d7e439835e86e320b416741ef8f9e07bc430435391b216b2191c7f304cd0c862858710844b174c9f3416b854a267c40a83ac81ff03fc1fa82d30802006c54840ff85a6100400d83f501fe43bc20a40ff85a6100400d83f525c2093c07f904d082a587427e801d253103fe21282d320622a0c200801b07ea4b84140843d10a210ec147882f105218f41a984710dca1f6c07f81050f624b0c8128f4715fd044601f8039008a3882070c0e103064772070c111030607d41e3822501c20be415f832102d62462190c30105f20afc190816b86ea05ac387432188e6061c2bb42c39232125431f875a81c303840fac225078e2fb450c40e1844a0f1c0708187071e24642bb40e183061c3c2178111030651fc90d862101c20e341e3830117da13cc00884470d662d9412e81a11ba212fc0fa8e5a81c30f1c0c18111060213cc008804701c236e43ee4225878e060c2798011044a17d42fd85ed140d08962798011078e060c6584111830604441e38aae8223006c1e381db078e04440c1801b0c1d04461e38bed1116110c67182c105861b84112904d04ba04449df816b078e222c0c1902525fa03bc6b3422583061c3c1e3888b06a20b0c1c489190aee061c40c83988307110c33983c717da19bc445801b03b6) (ReplayFast.packedGroup 6 0x17c4adf81e3010a0a04a898df9103e294c3ee82d101d104be279953f0be256fc04d81e3025e112c71e88550ad228e215ac7a5111e04320b0c4470569056e1269230822f0f4c75c411380ce1a2403c92c3093e012403c80670d124b0c24f8027097e12bc26195bf0052044c0478097002213c412792a104ba47ec72d92bb1e5e13a43119475013a429c235881f0aee559c0ad8550822701e403386892586127c8fd8027012e023c95d8029105e20844148d670df9019e03c80290022045c27684eb04ae093c08988210dc605849618659093e0b1c04b8e5b013a0de4262804900ce45a41dd406789d61964414811700220f144d88066878b13ac32c882f09da09741cc95c72af215da1ddd0a728e90de6275882f09da09741278931099213e41bc85690ace571c1cc43798aee1544705839882c313ac276825d049e095c77592bb02c215a42b8880300f20de427c84c886f3200c8b8882f0052154470582c70782170c0148f2e858f20a4410802710be127a0b0ceeb005201e422384eb09da093c41090a71006095c8b8811304ba4aec0a880110d8a14b43df84f9253a570443a93bf0b8609f40b04287905a1902118c5f31a8d065e5da8b9515de2c5c0cb823111f505ce21c80791a560a1c25084c7172a2cd42dc817317610a1e03c8d2b0dde2e7c5ca8b3501262ec410d8445176d086e910945f234105ce26584c7018a17146758bb6812716e4644408b9d0214e475e40779fde14e4771406580ca2e5404e8065172a05fc03b83f710e901de0328b95012602140088ccf011501961698575012609dc0428173078e39bc0ce87e10baa011c013849d046a019416384991ace0b3495d92fd03d601da0b9c2d302fe09dc0b9821b1f7a12745cc95e10b4a2a4210dc17305a615d462380930c8e193c622821b0e1e009c72c421b82fe0214008807514c905ce2ba8c47010a00a40b986470c9e1c3c622417382e60a1c2ba8c470ada31043b78573187205fc2238c490e2a1d044c688e304363b0c793852f07761cac78f4173810a00a40b98bd3088e1c3c7f683791891086e16b92e904350a1e2b986d90aea311c2b68c410ede30e40bf83e1180e111c71587150a5e265449e818e84370f84603417381e6024e2b98c3902fe10bc2238c211892024c8e48c43151e05cc47a89a9033f15b462041738f6e269409f8575188d024e2ba821b0b52111c624842f18421edc2218bd3050e15cc61c817f188e04fc4d2899d11ea23ac2e08c4303ce161c4d491c32132483427f8c4106060d8c5f88173033e24643e58e7921f2024c0138e6f1c690a1e2b98c39078e10bc22383e107f630846248c07188e1edc3a08771078a16a414343c58e8205fc8e48a8f050d0f0e4268098837b05c438740e99f1e06f407443b38d5a119a1d2c039008a38ca1a1c7c31e4d0d0639185e500310cee01c8478862f212430b414d89b20532148c3ed062d0a1636f87c882fb02140be4261903e182a045c3f7011504ae339812a84bf20741e142518f2a185210fc0390f2d022612a808884273a8c86541f58ce621fa0cbc273251102ee29f80ba80b7097402d4021803e00820c5c5ed05090206040825083131a2c877404180824ff20c3c3d712a505ee3068dd682ef25242ac41678ffe097a0abc2910975053628388388297212432241038d8a062205fc19d078902be37080ae817709740cb405b849a10fa024c0110092073c0138029072e0e2c05f833b0206111c0bb842f10c6084c116821f045200bc24c849d029647ec96084c90a8602ec130844705a615dc48c855f029a07d42c5805a829b18cc19283428297004455789e10a6218cc9408037064a33ba081c1cf017e0cec1cb80290022012401386b90292062c753829d09321274797814d020610a455789e102ce0b4495d814b2012172c25f80668297004443e41038092073c05f818b029a009c0148f2f09320a7419d8ea702921ae400881030296200c3f787f9208e35e439a82d11ae21f72081c49d0092073c01384250aee4fbc0ab8103103e209c4178a570df9052e02481cf017e062c0a6814b004e00a47978499053a0cec75386b905a6112c0bd92ad02a2116c52f8caa82f7112c753838b084633fc49a83b312f6528a05fc33b0ae202fc05b81870a82152c292838b072e00a40088049004e0b4c24c808f093a3cbc0bd882f104220a4342863d0e7225dc3028259047e01ac02d878b23022a9a0bdc18702f614941c5839700220b4c76c83a506820d0a1d2c01105a60d0cb038d550896220c2114343806e096411f93f100b502fe05b817b0a96009c8cf8e5a804f009c1a183a5093a1e0400d8db9039e15d42b9856d017e106c0d68399181a147c61c865307ae318a05fc1ad176a02fc8ec851f14d21eb4183c2590f1608fa05fc387060d009e24e84990f020e9400d8027039e07540e285730ada02fc763841b174d02fe00d808d012a026c20d801119de4aec3fb839906e619ac05f4003904615440014307981a29a418386539dae39147dc434386760e943c0801b25ea100468887f919ae56fc00d81cf1a22208440f808525ea126404a85730ada009c32990ff1d8e0d0c5d38eff0731194e00d808525ea194c1f391b70a3e4aec3cf42e3943e35941718e3087731e4c79443a58c420e943ff833b29b60a2c31986a70ece15cc00d43a58036))))) (q (q (q (ReplayFast.packedGroup 6 0x15e40b580cd0d364ccc98980a51302134c2578911075d03f612d8c3915960ce46138b5318c2462447b88eb046e319490e8303089612e419588ff114e4bb43db88f912e2248c13a801102c603f40af831f0e761d7c4db848118ba1a7c34d891d0e8602966308847089a2b2c53c80a482bf077c0af8247040d03f617d8c611596096c61c8339184e08dc225832b02c62d4c8c488f711d6319490e92ed11fe1edc47c89711246211c13a844d14f2004418f873b136e120434f869b06ce02966778c4d0d9e339c07e91770b22029439084dc86cf1d443af8d430d4d058e5a9918911ee23ac632921d06064bb447c897103be09d43c483f907c60fec6ca816b174e303c58d8c5d0376385403e8367136e058c98b8e3a863f462442d88f685f7096c19c8237089612e45a98acb04b630e46308339184e462447f88a703be09d40af820711ee23ac11b831f18c905ae47b88cf11fe221447d88e5078e0fe41f183fb174e303c58d819300fa05ac17d8d40846f096c61c8c610672309c5658b5303be211c008875d088a2f6c536939319ce16a462682372bf61a642aa92ab0a7508de63087b3046e33749468bf48673096c1b781ad085e0ce42188c6486732d4c5658c3918c21f4491088f9119610b45ed86a314da24fc4f3833918ba313418187cd03f2464471e8b8710ee3ab4262905486df15d458d425b86de2fd421c825b17b50dbeb018b5318c210f4632843906de1094613436f83be1edc112425bac0629b45a98acb08022c6c0d18c61087a319449f8c5d04b646546264225959649bc5ed40f983be113c1ed807d107a09b43b78195234e41846c6905d044a2254324864d0e7a03e407e88eb0daa418c340921c86471b3447b4317ac0e479ca9341a383463b0217ec7e7062d0bee27a907a84f70374164806904f50bce27384c685d708a475342e7927e31d2163c00d085e0ada0eec8811a9901e6339802b00f2004433a80290c3e0e5c3ff84850c664ec42b98e17092e127425885250ce60b4c0ee420f8bfa4af46c5883d034634cc6398ad103c7096c62941dd8f5a00dc59f8ebf03662c620e9c1f900010686aed8e64832f318c1eb8ba682d317ac2fd86890f7d05860bc84d0828b152430f8581056904ae3399305025504be27b834a8207243c0688168805300ac01440e98dee00da06bc573041d02ae71485391c8100ae7b180e901ae026c0f1802b0ad2127c08185e7098603ac07380df0156112c097836f037e06844bc412f81ae179c04d80e91bee040c075802b0ae20214a20856905fa065c5d740ab8bce00ac3ff80aa8207035c04d802b093e15a4279843d025d00ae06b809b005603a4180402b805613cc07480d70136058408184bf098a05142e087cd03a617bc22541d38b5218245b58bb302cf2edc5ba81dd17150516231852c820713cc015809b01d2040c9d8863301ae1a640a280d7013613cc015849f020602142bb849114c217c443384c901ce16820b0c09b020613cc01585f10c66035c24f874502c2059c26180e728fa1244528416781ae026c0428d1b14c2168a0b0c74501ae026c074802b09e6040c9d886330d320516433809b010a13cc26480c501d60c9401183470c120b1c5da4103805613cc081874501d257fc015814508c6026c074856b03c6112c6c981bb09e618cc06b832505ce2e9a0a2c0e901360e3c04d80d7093e13cc01585f10c661b2c34488dd0136035c2b5912505f5040e310852a805703a406b809b0d8a1adc081802b2b3e051432888792a4a0c8a015c0d7020615ac3a2808502ce00ac301816105e643d43ff882282cf212435b86c501d2035c04d84f30ca221e4145863b093d040e07480850aee059c3f787f90ffe001c08187b50056058450741678f0a1062074c167087a03a20b3c0e90832001c3f7809b0726059c3eb86e682cf03a404d839303a6035c6b883b5274a285a074c09b0726074c0f4809b02663d8c279809b0726074c1c8837701ae03a424f85690ae217c40f180850986037c3f2816713f64934583840282cf3d8c279809b01ae127c2b4812fab7e4292074c0d701360e4c24f81d30e8a04bc074811d02ce0d1c9828e1c858f2ea45998bad15da2e94421826b1a65059e7b184f3072218cc1c980d70136127c4598002825f026ca5f8f6301ae026c1c9849f01d2074c0f18391205e42b41d68d2881d3035c04d849f03763d8c04d839303a6035c0f18529205e42b406440d781ae0e4c06b809b09e6074c07480d709e6026c0e987f90fde217c3ce841881d33dc42cf40d781ae001c07484fd104e2022074c0d701d2059c04d84f3000e207c413885f010a53f4081857681d3106406bc61d013613cc7b195bf08aa17c4a9f85e701ce037c27e90ed109e035c1409513249a207c3ee827c81af13cc7b1809b0c3a035cadf85e701d617c40f1924d03ed035e7b1845509e656fc04d861d2a7e13f4876884f0bce037c07380eb098a3c4453886330be2191c34c849701d2112c8c782c701ae04bc2b48257110647dc3c340d7810a03142798577291e157419280d70d4a211c61c42c789e63d8c78885e7098a03ac30e845501ce037ca9f84fd2b7e43b4427849701d2215441540d7818a021427982c7064a1a9406b82eb04d62c6a175c58b00461b444bf8c3f1a6630da163c08509e62b642c586a516960bac4bf40e989e6) (q (ReplayFast.packedGroup 6 0x89620584bc84431dc42d5420f903e157441940ab81560b5c15181350db2457c55240ab841e3c9c36c80ab054614e4857420f9e723b5a103c4a9070507fe3a9863283f71a8c5db41f7908e0e545eb41ed86022ed20f2cd2f11f626443c741dd8c6e18d440495be83571ac43b641a78fb20d920cdd24d215609f20ccc09b00621faa0c6c1eb10d22e7a06cc0d9077d05ae014902482c70eac253415d8732109499e4153892e05420a2c7c10a8904be0b195be821b09d455a40f185e200a41ee8ef121dd01ce4c28402809f5764761403187260e5c30f80730022013c24b803101e21d5c3aa849d00f21e94086804d025d04363d2861f00e600440278497006203c43ab87270e5a47ec95d8663093a04340a28153002605741688b390a01057624e82f7009d054e3ab91fb05a6004467c81ab01ea1304195843929460f7c1e64145950a085c1118198825f47ec6468d51034d03c62588312806304bc24e804f006201e41c982f7068a03c40718445072e110c0a28673092e0b4c03980110f4a187c323885502a615242b98757098e0c4c25a881b0ed2057495e81eb1aa62c620aec3931e7e33940b5925a82a71d9c0d388171732066c15c92fe828b10e4097c12f0062013c03c867305a601cc00887a5028a054c2a485730eae13442638313018a12d421d815d1e7e2a345ef415d9e8e17f410788e10d46519a0a9c04f021a19cc039803719de0b4c1cb8ef91d9a3afa0a2c43d025f00c424e810d009e01e433982d300e61e9439d8647025e00dc95e8f4702a60fdc0a2415383d6034c58c83d92b010516008857302fe2b1c6778ccf06623be42978c1e825f191c39d87a500e6013c3398037257a07ac6c593f504de1194ac088fb07b2264458c878d0ada1dbc4368c6c806304bc027849d00f205142658549072600c20a2c12f009e198c33987a50c3e30249ce85bf028a50242e688550872261a0a2c3931e5d04be086804f092e01e40a9410d8c3e1e9470b84450e5614fc3d2861f1c2e013c0398011021a04bc6f985b3062504be2238d12821b14fc30f87a51c2e1cac027807900e6004408695d10aba132c26887f510360c4a086c04f00f216fc268404f80e600443d2861f021a125c0278e170a7e18940978151063a051426385c90b7e344c6f94145821a1e9430f804f1c2e28ac097c04f0f4a187c2228e16809f125c086804f028a04bc0a9c4c709a20cf40a889da825f1e945a380730022189425c92c2809f01cc00887a50cba013c31284b908aa1c243598244809f04bc3ab865d00e600442fd849d0e5a0e4c19a824510961c9c0ed828d1de2049408687a50c3e013c9a48ef90656054c00688db058e0414343415386560b840c68a051cc214442978e2a809f04bc3ab865d00e600442fd849d0e5a0e4c19a824510961c9c0ed828d1de2125c08687a50c3e054c1cd82cf2c56004c02781a7035a0f947378e591e6e2cac8844153893a1cb478a8f1f1e4a0e9462b910f219904be32e810d0c3e1c1460484c70a92124c388410d821a057424e87a50c3e1d9c69d82b50e521c9c251839302a5043603980110f4a18940978637122a0432097c0730022077432e812e83bb1e9430f94cf0b11065e0cb8c38831b328c63141778fd205d40fd415d8eae05720a9c5f503b60cd40a9415d80e600443d2815d0c4a12e45bc8cd682bb149424e807300221e9430f8573071a0e4c0ae86050b3a18e40bb8a911a720cb20aec7a507260e342a484c7093a17cc5a3868d03b6054e48a829e80e7081c1c984f3092e026c042811d0f4a187c39d864703ba25240a2810d299e14dc8898b4703da00ac35a84c70c6e03ac07380df160a12f42bc81e51c2e223c4ed92f10a4a1534039818d04aa093412e85a306c2054c3d9815d1c7e38e40fb852306161a8c349961908e907de76b8c8b008611d4482892f0ce20ee20aec08509e62ed45d985bb044234e43c881ff132a2dfc5bd8ae716e21cfc598407380e61294017838d02b90796042876503ca1f042bb807306b507760ee91c683cb02143b285770aca1aba0eec3970f4a187c04d84970726081c03c8663249a53f406f80e701d602140ee81a70a921d5c2638c0904a207dc92694e703c9069e70b8577276a069a0eed4fd010a0d2c3b287550b6615dc18a838d087a0214ae184c71812077450c9054840f03b466181ed89e605140f3c02b09a1079614090a7071a207c1e0827c82d70e5c77c8ec482c72524312415f8ce646ac095801d0b2504a631c86731a8e060c00640fda10a0a8206cc00d078100ce0198447014900ce05281fd0672309c630825b1872211c5658275002231943db8a3d11fe23e4442892312e215d458d80fd047a08ec0f381e518ba058c2e081ed02d61cec20684810fbe1a642da815f129a4c24094887b006603620f6c02907f2057c91e8ba682d74b1c0b59495241212847368c4c82d71f144f0866110ca2e9a0b1ca3d11f225c43db8847018a058c67391a90e76313403e8ba70cea48241fc89e082c710340798bda81fb0ce46138c6504b602943db8c39159628f447b88eb081e0c0c630844317b608943518bf513ce03f20afc1ed046503f68b18c4c814b2d4c19c8c2704b630e46308acb231223dc475823718ca4bb490e830311fe229c3db88f912e2248c42382750f1203f42d485cb28524c0488c891f206a) (ReplayFast.packedGroup 6 0x4dc2f3800f01da039c5198edb233100be59a812d001e00a404d838507220e4c77c8e331e4a3b0c7938f1502ca0142015c09b093d003e007809b29fa00ac04c8055010a286402a85e701be039c0878785001e026c042830103320ec415e802f006229142bb410f801e026c6b18c2f07820dcc57b4099801e026c140941b026653f40cd881f01ce27c202ac9ab001d00ae40a800f9ec6015424b802b021e003c0a890551ec6015424b800f02a2043c018802b1baa026408e400f821e0154018802b1baa125c04c800f0342047604d8133006e047447395cb11c20e9423b80570982241438989111e1607369d18f1a83430154015810f01361864140800f050a19a47b187a90f36539c099808509e60fa427e80eb29aa50247028a9113a9003e7b1809b00aa00c4099810f0056375424b8099006e13cc08e8fbb1f7e3c5c72c8fc120aa3ecc1d2847729520fa44828f690272502427e8b47098234747da8405082219f426a85091f42003c6ee410f9a9a3d8c02a8031010a043c671888d0f3615c4334865f29ae20942318f63013602140c28149053a548c246410f8502015408786390bad043e1408f630136015424b8031010a043c1cc82932bfe0c2c451954d0cae0ddc017410f9ec6015404284f3071657fc4a48255061503ae68e868f169d02662d481cd1ec6043c0f3802b00aa2dac22b80eb098e00c406f809907860d742b88be507b6068204cc1cd0b52043c0f3805501be00ac263803104c602643d481e884c73d8c2d481cd03ce03ac015835d0ae207a614281a0821f015424b802b0b5200c42418d0b021e3d8c04d94032b2a2f7a0e6c02b0bce07a404d861904f20a0404280550062039c0e6954f2a663d745d38571050907362d4806f0f76073411f871d074a00620f4c055013600c46ea861905020684131874d074a11dc89781e884c73c9c1708e6883d314cc3ec87470f120a120d0c055013600c46ea85a90c8e00dc6c38fbf2be239647e083a5217614cc48582970682257c38c871b0df21bcc378874680ab026c099826300560154140809b1ec618645b5412d810a2bba02ac02b04c63d8c04d8b6b00aa04dc01b84f304c600ac07381e91766026c042824d034204b44ea82850ae22494ad08aef0ba206cc37b8ee2850b021458b427d81660ada138d1ff055624244b6890b12be00643ec85e50e3e1c6438d8a7f0e8e360432788430de21bcc01b404187260aac487889323fe0b4c0148ff1070a3ebc0a09401035a006c733941105ae01020fac0450fb214cc0fa405f873a017c1594269822a2eca12fc6f7069104c62798011002a04c2109c0cf0aed02ce22280b28237078461240b3802a212c22384f304be16fc08285c5042609a4339866704e2341c8d581db0062416c08d84f31a26004400a856d0d5a147405991b1082622ba138c49d04d1084e08a825f09e6111c2df8d13020a171433986670cde084c24b826f0df61992137c577109613cc0088b390352116403087311ee6380a134d4f704bf005442584f3002204c48438e4b0e21079642281e51a5e23ec4c892d1182503d61ea913881631d04aba405ba86a1494ae08a69045e016c07a80b10766175212ac09b185e0ef2128cf231dfa3c94123c6f71b9509163c484db1df23c8c6de8f18847b06cc53b41f58e9e11ea0eec84b089106fe00a91ca831300548e5801a82fb14e40284171802a42220adc49d022b005438740498056012206ac4b9002a0c4c30e81dd0ced01c63db84a6809b05048a585df03e10096013849e802b1acc35e84f3002200a401286730e0e1c2403d865d0b3a00c42bf80151d0a33c45758399146a1fa200ac0290d7a1acc36180250e0e1c2403d84f30022167433985cf0afe00c40fa8399002a128c33d858f07fe0074575842f1bc228d42cc8148802b00a435e86b30d8600943398707093a1c2403d865d031213cc008859d0afe00c400a8399104e097c09286d3209a045406c848d0a860384376401589e6004400980150cf61a1c94c8e0e804b00a406a8f0d009a03546dc86c30052009c0ed860f0c8601c481880250ada54ac0e591d921721b7420e9282804b1acc35e84f300220354014802703b6190c3028d550c1e32e4370903100e205c40268db90d8606fc012801502b60c9c1bf8d37048a0b0a0adc0270052076c8b18dfd04790096246802501823822026c0d51aaa1acc35e84f3002200a40ad817d004e076c307804d0c8601c481886e1197218144f48025050a3824a9580c1037d05f60ad80d502e305c4013817c82b708ec06ac029093e009c17c809d011e0b4c27980491b721b0c35986bf0d7a004406a815b1eba13cc070824682b7214c853815b062d091e0088a191bb6061415f82690aed091627284b3097e13cc00884890052076c3218071048a09341db82470c1e4dac40c82a7162e17da123c4bf2aee091635986bd09e6004401481db0c8618143618b6506fe150c18086dc837f125c35986bd09e6004401481db0c8601c411e8569092a1f940df831906d508f635986bd09e6004401481db0c86181403885770ac608f411dc0291e1905f624b80290d86130c0be823b0aee158c18086b30d7a13cc008802903b6190c3028071047b1a1c1ba82ce8477125c01481db0ad209c20bec49703b601c4321952b02fa21d41b542378052409a119c0310469))) (q (ReplayFast.packedGroup 6 0xe140398031019e199c32e8149017a084c6d38003035204ac8d592b50506007400f8069018e000450685e90995031e1558d6d020a0c72001c497102602f40a487af0ce603c41c280730062033c32e849d0096191c1098da708060b040d492b50506000c08e800103a6112a001c693078e1bbc542816100060c7405a80c70915000e1c281fd042a37547049025068604ec28b80c5045e000c1a081f1253d05865f38bdb17a62f943a095d701d9000608e92b50506112c2e58cdb0376000420b88e0817b1ebc33980f1080601cc01880cf093a0f1c025832b0886111465a80bd199a084c28b85150376172c408832500a22a04a5940bd885a00c41c2844301e201cc067865d0f5e19cc6d3811d017a215c6d2838082931ebc33980f1070a00c406786670cba1b84382814902c210b46d38213023a062c42b41618292199c38286e10dbe1b6c3d7867301e2100c1c280730cba05842188175059a53ac6ab831c82eb0074082869682c3199c38288210f5e19cc2018031019e125c2258d0b08920a046d38a87105a09ba0a4c6670e0a1ebc33980f108060e140398031019e197424e804b150a084c6d38a87136a06a42f4816081e30e1401880cf0cce12743d7804b087a214c078843b06421c14109818b0376172cae086d700d501ce333803100e60e140cc40738f5e19cc0398031019e125c238404b872212740ed804b038224540c0404b82ea012c339849d03b6125c32e866f02ee30140a441778c0e0b3a025c17702ea19cc24e81db0cba19bc02581ab034a207c41081cb059a0b3c860848c83970cac339801f0b2e012c666838b29dd0696339849d03b6197484482cb235606949df84cd063105de33781750ce612741c881db02ee10e405b8391038319cc24e81db02ea19bc602817782ee15da0c0c04b0c7219cc10e8211025211bc2ea836d091905de31c838b12325874a298cf10eb605220bac57303a219cc083849d03b618e40bf8175030226d43f481f90fd2072c0e0817f09961344205859502ed07e60fc84311bd5041e33981d1093a076c31c817f0356199c19c8821103e4bd4195804b0aea05d419f81070ca90cfe339849d03a2076c1c5828c86734224165872f099a037a19ac72b0a8e35a2022c03f008a3a62196c32b07510a566248c7d08c231c204fc09f006d016e13a802a800f001c14a40038006016a06ac00701a905b6001816c821b000c086418d800606320b4c00702d10bae00182ea84b7000c12d41a38006068a019c00300650bce00382f2814b000c05242fd800e0bf218fc0070f31019e00180668357000c0d541138006044a0b9c00302e50c4600183108633001c2ce4317800e12c20a3c003028d0c4e00187768617000c3b542fb80063a9a17bc003126d0646003819085e3000c31842d7800e0c4a05bc003016d0b460018484858f001c32840c38006030a069c00301a507ae00181ea8587000c3a442bf80062f6215ec0071db10ae60038d60856b000c58c42b38006344a155c00719750a9e00384a4820b000c082429f800617f2149c0031b150a160018cee8507001c26b42818006297a13cc00314b9098e0018b9e84ab001c95940c78006031a0dcc003037108ce0018f4683d3001c67941e7800e24720d0c00724c5066e00194848333001c6f84137800e35fa099c003253904b60019268824f000c95e411d80060a0a087c003153d03f60018aac81db000c55a40e780062b0206fc0070c0903260018ab68153000c564409b80062a8a04cc00315a902460018ace810b000c566405980062b4a02ac003156101460018aca805f000c54e402b80062aa2011c003158900460018ad6801f000c56840078022000e231809b001e21bc007808500aa026420185e7013613cc076800710aa112ca73924d0006123c2568e3d067e02447b04003805e000c064802a8007179c02a800f010a02642018385000e0e44076800309b600a41c98dd50982026c92694e7089610141cd84f3168e4fec81784230b9634c42929305023214f40118479120a243c09c88bf06d23c5478393d080473f447cc8fe31f5e3f24056868308fd000e04d85e700aa003c042809908060e14003924d29ce03b422580df07260e441cd802f005213cc0878b47098e000c02c93fb097a108c4148d31260a120a001c00f0052021402a80990726179c017840307360e141c880ed000e043c26395c109e62d1c4a4809b249a215406f8347091e12b400180231c7a125c25e833f2a9a143c46840078bce03b4007808500aa0264201802f0862001c3e8800f07260e441c2839b0052026c27980a9076a1ff40878b471baa136cae08d1d0232010402893ce808300a40208f2480a3039c07e8f2700a23c52073cf951f12039c7cd40fd865e03f41cf41199daa3b0c772832f1d3d043e00780290136508440389e309c6137c073c71f135e4972054c00f07260e441c2809b154a17e438f80a90231026600787af001e00bc1f18235206200aa02ac00f07ea003c2f380ed01360a048568099249a20dc01780550dae1304014861909e62d1c9fd8497024d026604d90ad050200bc04d8df90afa08d202ac02f0b5201542f380df001e026c85682810052539c9268df90f56131c2be82330785015604d8281001e00a430c809900aa179c076835c8133179c0768bde80ab0a0404d94e7249a) (q (ReplayFast.packedGroup 6 0x112441d4109801e15c42b580ef0fe210f42ba8447023a11143ae884907221f5c07884490a3a1764159835502d503c63ae8a6881df1d74424880501be36fc1c8882281bf1d7442488050342052a06ec6910191017e16e805e81ab1bbc0fb40cb802a4ec2025c0150095031e417820e80f317ac03c40c3905e098205ec17f0d6102ee0d681a2815b093405d40a9802a2452052c0151de1028e00a92b4811318440514083801e2962040c5ed051d01e62fd831680df3aac0d38eb680930fec02483e10062191c1e3817f035a07642b6857300de108434986ef00620f1c00781fd1872318c1c2822f03ca08541a084b680df41b4223800f03fa110c0b090211a4601ae29c840680930fdc2238031001e05fc0fe81ad10aa14dc024806b03b215b42b9906d00de5704534937b060901be0918ba680930fdc29b83e1006205fc2b68573006e037414295c1009229a2035c3f707c209dc04487cf03de095c381406388a2088202dc1b900b6051a030c25b1799015663e8c7905ce0262024c5c10a35003e02a87d100c20b4c0078525097200a436286b700c63cbc3fc87ef1af2037c38b8049093a41b41d284751216257c8ff874b1e4d012616980290602012426d8297047d018e00a802900f207fc06540558106003c03085730052015421d8015006e12e404082b503460a4c14f806f024e08cc16985251e1a01ac2d780a500c60b4429f831f19d20314a3381e30625029600a8049016e3cac24f40638052018c012849d013f3afc0d98b3e81070154037800f00c215cc00a84b90a92109426285a9005210ec01b8081056a068c1198293053e049c44882d30d3224d408480d101cd020600a808280ab015400a808103d600da040c055001e15cc0378015010200dc09383d90569020603082d300523d7202ac01500aa08ec030406f8ae2003a033ce8b1e462be478c40618972018400a800f03fe019c29280290a9a15cc29f80270c5a1eb459f87611d7d019e00a828b026e081c254812e80c3003c03080150ae214dc5a380d480c300a400785250ae618b42b88bb5004b0c1c031400f806e12e40078081002a009430e849705363c4496193df00aa049c33c80c321e23f4c7cd80ad0a123c9a012c0670972003c04080150c6600a40308027004a027c24480a50d8e01bc20a84bf17660c44277822d0b52172c4358166814b12e40078061004a027c2448067010200a420d409f80c2009c00a8029082a098a030c09f05a6019c25c800f0102005401482f11e1a012404e80552b821dcc25f8ebf048a05b421d8d0f073252540308a18813f0b4c03384b9001e020400a93df0476127c02495c1098a055475f408380523c3402a406780ce125c24c802905e210545d34067801e019c01b4081802a18841214067802a0a1402ac11302d20b42007c4b9002a00a434c84470106200c04f8037001e09b4068805518c202941428c6301021ffc95d815100ce2fd426186d113461d6461386470856564c61c4081802a12e40148803006e027c041800f01a201546308447014a318c142826d0912316c2bb876f01de30e40c38f0d174d015602a8eb70a661ffc75e4055888e02f2007c803088e12e402880c7002a016404f802900a210f4011918911fe23d40dc86990942020401785750ada0264048876f0b0a061c0078055095e027405486cf2b26191ca3d95868103005402c809f1006014421e8023231223fc45384b902ca020405480f1147e003a040c09f00a2059400a8059100610f4011918911fe248c47d889903721a6436795930c8e020423e849f0ffe0124ae04081802a016436786b709c2357c12080c9036e02041ec8098813f00dc223843d00562d4c40184b9002a0a4c07887ff00525704037809f035601242ad856b0ada0c5456c90e281e3111c257919d113633140f982e9013d03be42690e6818f132405ec1ab0ffe5702041c083006e200c25c8bdb0ada00545f18447057e1ffc04fc06f2b82384c0d5924e810712e457d8bdb087a2f4c04f8083086a0f5433a8b6a813f00a44018fbb0a661ffc7e040838052064421a408180521b1417e82c680e700c4180406d89324aea034c09f1dc500863d787a7100d007e00a83ee801312740ed86730cba15b4004801f059e007400a82cb1de233c4018804b00da00342b484970cce000c48a80af0ace00841558a0d098e086418e4021823a11bc2cd85cb08bd007e24e81db0ad2125c00a86670cba000c48c8623167252f439b81e70db61c4442984b501020aac26382c3023a08e2004c49d03b600c424b8015009615b4333865d0ce615ac0018183001224643118b39297a079c39b86db0e22214c0408185067a0c72004c01505963bc450c4003a2fe04540398083006201a400f92f5035a000c00a86df004215cc24b8153219e494c95d8257256a2e1c0fe86df09a600541c28e37001203bc15c813b0179002601b80150dde0f24004808b17b502f66ea84c12b823e0c08c40838ce6020a039c01f000601cc08a849b1d06433a039c01f013a1e02034c115002a472c041803100e600548e5801f0dbe0084222877b00d101ce3338319092e0c5a034c6df0042056c0018cb50572033c00a832b06f6110c82d82bb0a3206ec2e586d71c0d007e00a81150ce6000404140098242002449684fa80070054025811480031ebc33980f10806) (ReplayFast.packedGroup 6 0x125c018800d022238cc7938e8b1e3204848668057221224144879537027221ec4c58f0b002a0cac002838b1e2a0e4478b83cf19010056000803702a20c74590828480130024006822b0a1606aa006c0031a2a000c7128ef9001a4d22009c15127390036170839125a900261d280030c2200240068479279a133c485832b06664dd44af90eb082201ba006c0090a66144c9a44009800618440048533002a0e9415088bd121a42ec731400980020e94004800318c2003400993cd002b0bdc470401381b600643ec93cd12161c5c195894b221606ac2bc81fd0b6d00361d28003001a00640fa871d05ee3e4a006c0031fbe398c9e683910d4610dc7dd40098a4a152c2a08009074a00345e180b6801b000c3088479279a242c199851312be12ac75a40098a4a073c1ac801a80073c940048e670006073c3e3801a80132e5c0018f2505c20e447df4003800600247f680311dca56a402040099e4a0024a088ef880073efc792800d1fda3b9477788bd121a000a006c0091cce3b940d980311fe24be402b84971f9100260048ee503b212747df8fed0006243c79288bf1ddd002600d87c71e49000e772804320d23fc4018926b1fd9000608a8001063202a427b80130062033c004800d002a35ca000c49d0062000c05580090002004c97a805b0062033c1e3866f0c8e00dc00681bf002a012c2b680d909a2020c716865b0242008c008809101620262001c5fb00260004001800d002a071c0eb82250995004e000804b093a21d40188035002a0034265865d0cce000c024817122ca0c7460482bb003a0dd4009401d802a003400180010096127443a804922ca0c74018856d006a00743378647037e287c06c4049815200c4025807b093a00d400e800d000219bc01b81bf051a035c534819721c6014201ad2f5000100762b98000802719bc0df8e6e8003003400a80010996000c5b6939d037e00743378b170e4a00d401880cf0012127472c8e350025000600e81bf006219bc32e8009001a0054000807b092e132c268811d0146284421880ab06e1007600a8001087a19bc0518015001a06fc26880a510a600c4333854b00f614f41cc801d02be158421280c30e0a099a01ac439002a000400a800d0996000c01a804916da4e74268832b031215241d140498cde06fc051884b02621b0400d8015001a134426581bf03b6363c9828a10806b19bc0df8b16801300d400a81150002002201ac11500124bd40244009822a056c0ed8035001a111c00a84d1001204a45638432815700540ee401d801a06fc00a82cb059209ec2f9801d177d00d6001866f28f100360ad800d006a005408a92f5000100d608a866f000600340188647078e02cc06281bf019e00d4057805b0096075c2b680d901e216a407a80ab01c20a541e3805b01ca2d34623956d0ede1d04b008ee7132a14bc453893d248a155a072c3c70162266447d88e525d2039207acbaf172a2ed40588bb681e3191c0df80d900b600c400a84c7104613fc13280f5175e2e540788bb681eb00c41e3864701b2208c27f80ab078e191c06c80e1052a016c01880f1169a311c2d8874107c216947c340f1878e02c44cc88fb1276063c072c3e118350386620809118de1e0c63840d998c62e9c61c805101ca1dbc62d40af801a045400a8000806b003408a801500920002006c00d0cde06f4006401396762dac5f38bd317ca518447d88f901da26444b8807d02c62bec2b98bda801b00342b98034801b00d40ed8115001a038400981bf08722c5a009c639016606fc05b8105006246ac16780a5030900360ed81bf022a18e472c80350a4a00547df86130676243c45f80af001a0b34009803900623c5c00a8fbf0dde3f041a093d11f7609e482a400d8006003405980150152029406c8d4d065641541618411056d02be00a8fbf1cb200e40ed8639037e1bbc877961d015e004c0188fc1068209e47dd4035816600d408a80a3801215da01ac0b3037e4bd407880f517320424083832b03b6045401880a301520a3401a84c10b96035c2d34035837e005437795c1032e39647df8ed72be200d42ee4109866e2b1a083c105022a06fc3bc40f581e206fc1c5811503b602a414640f18dc2430497a80b3037e0d7c439916507ca03c419e820d04fa08c419340f1802a041c08a4065962201945a640ef845a1fa414085fe81cf0b4c75240df845206aa069cf3701a626f42f086a881a700fc5d1402f8dee0c0420a826880570cc429c8d3c803f00dc21e8575088e047422284310ad615c4007875d1092007c0178be317b608cc22480d3003603bc94185a90fe22dac143802b046a2bec3d780f517a5034e424800f0eba10f4222801f08922f8c2238b3b08620a441fc80df0b5205bc4238afb14763e7a017c431088e10f42ba856b0ae2003c069803301de16a402c802b804600ac01780e723120594a6640d38ae200cc2ba843d01a610c4223856b0ae2003c3ae884901de16a40788b4916ae2d345ad918711fe112447a89a916b103c600785710ad603bc2ba875d021203c43cd8669022629a428f95c2822711142188447053a04b40ab902481e303443ae8109001e15c42b58445088e15d40788123022629a2091c2d3053a04b449a40f1888a111c2ba8571003603c414e812d082a4e4475d86f7176503c62b8856b01e2044e3ae86591092)))) (q (q (ReplayFast.packedGroup 6 0x4e4405e93b51c3600dc01786f703aa071404e87e3026e044a05ec00f002e01046918575008e200429a8512805f00dc05e802e808f04541958041020a032c0018047002e03a49c840cb805208dc0658398820b0454023838d070a04140078002820b005c02086990d464b5c96a8d231e0a4082023c0170656003c812804719fa005c2654047822a003c00186a1002e00c481080411a4606b409884db0289005e00b8573008e03660678036808f04141958153024e12640a840178a4a0414020812f2b8229a413c8047002e15b42ba80d721ea39fc06c412f8a4a0104018804707be15b4018810506564e5415980bd088e0f92023c10504f2011c0934105820a00c4195800f0082000c02781470a5e14d409788e1015a08bc093813303aa17520a3c573001e0414018958d028e000a082c573001e0414ac680410006013c1a18539028f03a408a4105801e0d0c2b98041001e000c027853920d22414487885910e20cac0078003022a1a8c02084db035a127424b80372b96239c067937709a6458c16988f318ca00f422381050af902f60ec802080830cac05e800f039e00140e781d111b6006400192d700821e2c1cb9020828b04543518774812338ac72b84091cd1019e04d80d101210066001801900621e9c46d875d00ce082c18081fb0225019e00c800300621e9c3c485750932022c316806680331e24001902100320e441c28d2327fa04c200cd02100320e2c0018d230f1204e471386a30ae2045200cd021000604c41cc871f0aea002452680190a26152c09d802b00ff0454351807e827712740024137846a042e1a8810a811700c41c9862d126901a6004808b1d7a3a0474580690a7a3ad40a18e8b0c261a6483491ff14ee242c169895f0036573c50286a3015f01f402c40698d32007c08a80eb23fe1a8c1698085003601f450240098d320e5c75e8e8b0012006c1698934805701a434c802b026e4e441c88a0511b618b424c89350f16019a034c699272201d401b8021005d00ae09b8699065629a401580af0a7238ac34c831d006e01a420f84d313d504e629c8d22826f1a6481040af8932054418e409195c61a8c048409b81361a8c05741319e2a0ccc75541198722348a078c4731d6103ae58f86a30229007e00f800f0232111c19582b3020a007c00782f301d61d8c3ae839301e201cc0758031024103ae007832b003e10c491f80ea823703c43b940eb803e003c195844701d60bec159811b0006136c470834300321c5c38e90f5025d046e00f832b088e03ac17d95c10566003c00185530262136c470834308f6006448285e30e2e1c7442c812f023614840a281328263007c195844701d60bec007800309b623841a180190e3a156c097cf1f065e3e4a08dd5cb2642239a08cc431065903ae2b4832b001e10c407590eb265103ae195844701d60414159800f003e0bcc3b280df0a4a000c08d838506860464ae5817d1e0e3c5208dc01f0eca0cac0758447020a037c2a882b3001e0bcc29281192b9641541cc80370366382c072927f1f1903ae0078724803f007c19584470b8a0bec1598037001e000c08d80cf02463b0c19788010ff610c476a8a69018e03aa08dc01f018a16fc2e280370b52003c0018447025e2d4c08a86f9087a10c461c942902363292097c01f0656111c2e282fb001e04bc195880108621bfc29c8342825f000c1958ec3065e10c437f8ed4803f171401b85a9001e0cac812801f01ca10c437f401f801e409401b8447065610f421886ff019e036c0778701003e02c2096c323230d019e06283a700cd012e0258114825714d44f14127824e0084094c4150241049e01083008243003c001803702261bdc77c8f2280ab17844df402180aa00dc01480031c663c8c37b821f074a4334483885d1a4a3d640108601137e176c41e85e30c52189c09087d30e8216b41c888e91d865014154412187263c9a010c49f00aa00dc01480031c663c8c37b821f1dfa190c1d290cd120a04e4169866d216e4c141cd84e318ae3c7c2ad8b730fca42e4269830902423a2c2608f2106823c9c010853f05b2075c2bb4055893e00a400183910d2601548668ef9120a0b4c11a82e50cda04e485b8e2b1cae0e6c92e83931cd1015624f8e6507223b8c01480031df20b4c11a90b71f5a05f41c98fee8003000402a406180020182091c00102d90476000818c822b00046304033800200ca089c001176504460008be2821f0004188410980021aaa083c0010c7d03d6000846881e3000414c40ef800207aa072c00105690386000829e81b7000414940d9800214da067c0010509030e0008262816f000411940b380024fd2058c001024d02be000810e8157000463640a980022d6a052c00118e5028e0008b2480b3000402c409980023112048c00115bd01ee0008c3080df00045fd405780022a22028caa11e31012e1c4808480931bdc0014041882a07b201cce690fb2398a01ac4db20e219fc7858ed525e63e5200ecf951fce3b84021825e802b03040a7400d8a960d14399843906520d440774005801e00c400180050a9600341958015067a142c7198f271e423c2c3ec846c802b003c268400d8a9602dc2684005800a037c002800f000600dc24b803106560cf42858e331e4e3c647858039219a19fc482942f12221f6479084c1039900160078003006e) (q (ReplayFast.packedGroup 6 0x3d54260848712d63d0a00cc32b154200642a7867f067a3c4a00cc5350a4e3b2c0f48f4e802b0cac25c8aa1172e00640218ec306562a8424c8f19001a038c00f808f03d20cac25c8aa1006e2e5c00c862b122605ec00a84c1072e370a00ac01f001a038c04781e906562a841cb8d98801b12e426584d10656007c0478097013a005c24c849d15423d640128f2306562a840698015005a0d140608695001a271c4e480191e7900b67808a431d0d00565508dcb27ae271c022803f12c2259474888c112da017c9d98e8d002a3a22012c4b9006e012424e832b1d49007e01b8027093a044c00080030dee3a9200bc1d9003600dc00082ef0db200a424c849d000601440738cc112d222fc00b839109b5006602a86a8802f3d64000901d04a1004e05f866b06e60af2008c58d26f6273c2fd82008013048c0674001801e005c1958009000214941758003003e004411782b300263b0c0278ebf016a0fa418581271c5600c485782e114d254b476b80c701ea099a009c32b001200441178037002e000429282eb09b6000c8668539120e217400983430616049c0a9812280270cac0048037045e000c00b80310726049c316830b0932239c660958c8023005c19580090002149417584db0006570401890cd121e22fc00885351e423be4169801b025500467618ee31df24d9c169801b1c550006004832b004a08bc0d584db00220cac0048025045e006400b80010036127418582d3005a5634050834280230cac0048025045e130400c8001024e004c24b8571002200bc82a811b041a2922017c037002e007c195802f0162221c0c28a188023000c00b801f002100be1ed809e804b002419580df0032005c000802f0c5a136c12c8025039208fa017c49d003200042638013007a00bc7618e2b27723b5a017c4db00320004001832b005e3c5c82a8fbb1f8233f4138402f865606ccae58cfd0121004e01b8003002e007c19580eb022a1a8c0258153009e41540d995ca80030024195839109b6005c009808700360b5436482d3093200dc01d802f00020fa40a8830b098e0bcc2de939c802700641958391000600ec00084c7002623847f58e631dc233f40be8faa80270064004832b072200ec0008021007a125c2a884c709b6000c02082b30072004c4ef8253068500e626380370006005c00f80930a1a12d407082d70d4600e40578112808300640048391007600040108017003e03d424b85690aa2131c01b83c7000607f410b82230082024c0e190a1258e038416b86a30fb2044c0a68aa48083136c001832b1c16004c027834300ba09c478a403d806e41b40018017003e0cac072809302a6013c1a188e1247601aa000c009006e03140018017003e16a4260822f0b720004008cb290d46028a000c0110d4602a402b80a500b233ac04c83f5000215a421283f1015601ec07c81128023038427780bb16be004463b8bff03c2114c07d869d032a15a4638403b810a000a017c0032b1a091c01e401987260064018802d802e18b47ae40198006021401883c70a9a152429f84db005a005c316800900060cac1808499006e0064ac6810111cd006605a824b003100b60188017078e00ae316812080330c0424c8013098d002600b801f0656409400c802f0056236c00480310c5a00b4292809a805b02e412e824f276a0e340858327077a0be4212899a8013005c001803b001200b4810838b02621c7c03f8075008100ee0169021000604e4042402da04200ac46d8017204a00bc05c80f7149a000c309832b0a4a11ec482890f12162444497889312be3014691840902622c2467e8327204603c433c832d0a7a01a4199803b0742349477e8f1f05121c74ae7814320ca00b4385858311621f5453b826b032a1dbc31786ea8057000c1c28131005628141c9902102fa0462015c01700060b5402383930055011e00b82d527221b643648003149a11ec48788bf008e019c8104047949a4d6c023402f802e40941818003005e006c169804d2042020c1e38385072204c469188311d163494044408391b602b4485895f0116236c0018083010a0134810902506561f64289854b1a4610240988cfd099502b60418a4d08f6000a045c083009a40843a3804d204200bc3c5849d2721021600b801f022a1a8c6324083809a00bc00b800300eb1274015404d805e005c001801f072e348c1c988db009a149429785350a26022c1998f1f015a05e4041404d80624e4400b801f00320e5c691873b00360b4c03a8a4d0006026c075811503621a8c37a838d01160214634811702620344026409b872e348c52680030c26409419585490a7e144c23d91ff120a3a2c7ad8f1f122224bc18d8143180204c467e80f080cf2544018801b05a6011e1288036805f00bc02090210726000c00b802f003e0104810808b06660e5c691852f1e3e00c450288db082a06cc1028067044e0cd2020c01700061cec09c8005005500be00180170c2600bc691839700124084870890b12be01042a5838b022a04c435193d280832714001402f940a000c01781b325aa0e140018131005e06cc96a839302fa4082017c0170006007c075802f02622c2419685490b8e019c034402f802e007c04d8a4d028200bc41a8e8a805f040c87040178ae615d400b8041008e003c0178139204100be00b800f204a000c2ba832b0062) (ReplayFast.packedGroup 6 0xca01fc005002200f400485730ada106c5d38c6307ae00ca01ec011093a007c0088031097200e61c28023800600bc010c03b007205f401a40118872008c0088021000e581401540219b2a0082011c5750023008c1e38011004f18b400b80128023008cab580110ae6001c02d83c7000a10b4222810711f225c420a80268047008c019400d868e003200ed2bb0039006600c8f2280770064761403980323c5201ac0191c6500ce00c8f16805f0064793402d80323c62013cbb50a522e9c5db8def027d00961ea83d7004d00660009348802700b4009801900020b7a009c013004a00045b7802d88720062012c019004a10e400080fc804b00045b58aef033600640898037018605cc5d38165005a007401780fb004900be0ef8427171500b6213916317160c0c30d4025822600dc0b98ba715de066c00c84530da2388c44f88cf0ba60d3c0c9819505462e0c6598bae80332bbc00280010026044c00c8bb716d62cd40168bb52a2e00945d3402d80262bbc00c8bb7000a2cd40008b6b085a2e2c0ef86bb0ae200ca00cc00108862daa009c001088a2daa006c00116d615d42b980130032000404e802d088e2cec00e802f003a000400c844707d6016c0768bd301f600d401c800d0ed2203c2188357025a2f2a006c00117ca2f4c076801901aa111c02d801d0da21e34323800d0546267c46788f7021100e602d89971202042201acbdb0e76007c1f58a690ada0e1a017c0ed07ee03ec5e98be5195e2f14124877124b21b92016c013000200b404e802f03fa05fc2ba82771df615cc0328caf021a2f9c5f28bc517b61d043f6402f80022f9c009800117a6000459d801d003200b42b98bdb07ee488447b88cf013a1b442ba80ed17ca267c92c8038802710e4009802d80022daa009c01323ca10e401640138872004c016c00115f5004e20084390032109400e84390da202742b683fd00260674563857300020d745ed8be717ca2f2c5ee8741107e3ba2009c56d002600045e54013805a00bc01a8bc5183654e4009403581f61edc41f86d108a600045f28a3117ba54e4031834d127a23d449188d50ae60f2c86a8bdb055e0ab418787410dd2477c0c7830d058a192c281906309ea1372017c00101d900b60008be6803b007401a8bf0803b00045de802d00762ff40178b4100022ef491088f912e200745fa8071007900762b9801d160100e642392210e8223ec47c899112e21e3440784a6803b00045de801d005b11145ff401d807609cc037844d005a2ff40648a4107b2331c47d88ff11ee22644538923005e2d04a8b8bf500722fe42d781e1043633ac10480a7019a15a400e91a717ed00e6064800f00de024c2dc80388077032401d802f888600ba01dc001177a00ec5ff806f108e578c47f88a704ea15c45fa8b410b6215d45808165223200f62168bee807700042228bbc807314145f9402d85a600b401ac439005f00045de402d805a00bc2b88bf4805f00045de8443000a01bc4238b75168200bc58080dd07aa1102017c575005b0014037884700022dd40648bfd04ea193c1eb93b711f623144c8960117ee15b406e934905d900960b98036801300b422186750872001409d85750ae200dc017800901ca0094061402f892e00b433a84390aea000403c92bb04aa1cbc3868d4c805b04ec2ba80010cea00c424b8571006e02dc5ed8079257604d412a872f111a03fc5b54027962a2b84596857b161d00961ea8ed68047001c010401f800e04ec09340118002007c0038010803f110c6714005804600145ca801f00fa15d4588401f80022f4c002802d004a00cc2ba8b11088a312401381650b6206e400f8897114244642168c20805b00045e984431699009e2b58c40804b15c4002401180021f842218c6a800b00dc04c8025004e2e541e380070ae630e41058005006200445344027804a06b40328c47172a193c07780272bf231043b78de301de13bc2509195188600045e9899511ea46842228c48804f008c0128c47172a193c5f886d1004e0a8c4cf856d11a631044c8876f1bc5009e5f886d1004600945ca8c470c9e009c4cf88d3132202ccb00819e804f2e5411a8bf1004a03bc26982a5180e0f8424b880c804b008c5ca8001162201f400d93491c65007e0ca81650369007608f85d3035e04f40294017800e0c02009c6d108a620fc3db83532509003617f8007801a0b4c00b849d0036073c2b980131112033c00382e30023035c1cc4007801a0b4c00d85730026127400b801f004e00442658889019e03cc06d80e3000e131c0ea8575039e08d415890ff003a15bc21c811c803b15d40588573019e15b406b81592ba2151c09283e71e061da4077811d29f20382008c013001a0b4c00d81d5011a071404a85730aea15b40e7849d046a007c1958027002e102c003801101022224067802509a203cc16d80db07be151c161801d0b6200d2012d37b0562200487f93b5054e332a008c0d914d20044ae04013801a0b4c00d81c5012a127411a8017093201b4009827a803f00341698027093a000400d8037039e15b42b98015021e2f6c05b959913ca01da00ac00100920442006cef9001a005400cc0010221005601b8015001e012200ac49d1e45003624e832b09722a8401b8b97001a1bdc791400d893a126400f808f065612e400680e3154200dc5cb80150032))) (q (q (ReplayFast.packedGroup 3 0x1c24b8017001a001401983d7002100a60048019800e0034000802d006a0064014803707f600943278016806f00340944029801a0004009801500fa00a2005c00b00c100b600581108053002c076402580162daa00ec00b1789005e0058be4802b002c57d400d8016005c0008015035a0b4c24b800d003a00da00bd56b002b002c00b8029003e00dc00a801900620bd401c40178066002c00084350012005a00ec01d016d004601d8033005e00b41018034801710e4003801f002200c4012869305a600f40198035005e00ec0d9823d001641a2012c01100620014222842d0886004401e800907320d8c01f8013004a) (ReplayFast.packedGroup 2 0x1600080050012002c009803307b60052005c007003e0b4c7868010800b000c1fa80048013000400b400580060014018802b000e0df2002c003003e00240ae8001000a007c53485710015002600180091015001622e8003800a003400c8031005e003c001801f0f020e1401040058032000400f80310052)) (q (ReplayFast.packedGroup 1 0x941e88007208a0072005c003000a0fcc0038073001500260018001000a100400b40058006003c00283f107260e1400d8391004500160028031004d) (ReplayFast.packedGroup 0 0x12002c002800300020fcc019801f04fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40741 : (runProg 6 (evenMask 217) (s40741,get4 s40741 0) p40741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h82 h88 h90 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u94 Z3222 94),(R Z7781 u104 104),(R u1 Z3 1)⟩,⟨Z678,Z4186,Z678,Z678⟩,⟨Z1439,Z5591,Z1439,Z1439⟩,⟨(R u113 Z2537 113),Z6659,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3394,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u79 Z792 79),(R (R Z4678 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z5890,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2713 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3619,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4962 u48 48) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2084,Z6122,Z2084,Z2084⟩,⟨(R Z2883 u24 24),(R Z7179 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u90 Z499 90),Z3842,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1277,Z5240,Z1277,Z1277⟩,⟨Z2304,(R (R Z6349 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3061 127),(R Z7380 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3250 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z710,Z4250,Z710,Z710⟩,⟨Z1492,(R (R Z5659 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2572 113),(R Z6714 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z194,Z3452,Z194,Z194⟩,⟨(R Z889 u26 26),Z4749,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1871,(R (R Z5975 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2766,(R (R Z6932 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z366,Z3670,Z366,Z366⟩,⟨Z1070,(R (R Z5043 u48 48) u112 112),Z1070,Z1070⟩,⟨Z2134,(R Z6175 u82 82),Z2134,Z2134⟩,⟨(R u49 Z2927 49),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3875,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1349,Z5289,Z1349,Z1349⟩,⟨Z2343,(R (R Z6385 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3108,(R (R Z7489 u24 24) u88 88),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3268 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z735 15),(R (R Z4353 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 Z1542 94),(R (R Z5739 u48 48) u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2635 113),(R Z6763 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3498,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z960,(R (R Z4845 u48 48) u112 112),Z960,Z960⟩,⟨(R u102 Z1959 102),Z6022,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2794,Z7026,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1112,(R (R Z5098 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u108 Z2166 108),(R Z6219 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2977,(R Z7266 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u108 Z595 108),Z3992,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1390,Z5341,Z1390,Z1390⟩,⟨(R u102 Z2383 102),Z6416,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3153 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z753 79),Z4522,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5847 u48 48) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2682,(R (R Z6800 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u102 Z282 102),Z3561,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z984,Z4919,Z984,Z984⟩,⟨Z2003,(R Z6076 u104 104),Z2003,Z2003⟩,⟨(R u127 Z2841 127),(R (R Z7091 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z460,Z3793,Z460,Z460⟩,⟨Z1181,Z5193,Z1181,Z1181⟩,⟨(R u108 Z2223 108),Z6272,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3008,Z7294,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z622 15),Z4074,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1423 90),Z5410,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2514 49),Z6580,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3201 u30 30),(R (R Z7554 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3233 63),(R Z7802 u104 104),(R u1 Z8 1)⟩,⟨(R Z694 u30 30),Z4206,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1465,Z5606,Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z6669,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3405,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4709 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),Z5939,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),(R Z6902 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3635,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1031,Z4989,Z1031,Z1031⟩,⟨(R Z2108 u33 33),(R Z6144 u104 104),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2896,(R Z7186 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u90 Z505 90),Z3849,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1318 90),Z5246,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2319,(R (R Z6354 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3071,(R (R Z7398 u24 24) u88 88),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3254 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z714 94),Z4270,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1529 94),(R (R Z5694 u48 48) u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2596 49),(R Z6731 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3458,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z925,(R (R Z4764 u48 48) u112 112),Z925,Z925⟩,⟨(R (R Z1894 u33 33) u38 38),Z5982,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2776 u38 38),Z6945,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z378 u24 24),Z3691,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1075,(R (R Z5053 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2142,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2142,Z2142⟩,⟨(R u113 Z2943 113),(R Z7215 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3880,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1363,Z5295,Z1363,Z1363⟩,⟨Z2348,(R (R Z6389 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u108 Z3114 108),(R (R Z7495 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3291 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z741 15),Z4426,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u94 Z1546 94),(R (R Z5749 u48 48) u112 112),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2656,Z6771,Z2656,Z2656⟩⟩,⟨⟨Z250,Z3527,Z250,Z250⟩,⟨Z964,(R (R Z4879 u48 48) u112 112),Z964,Z964⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z6031,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u102 Z2799 102),(R Z7049 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z429,Z3745,Z429,Z429⟩,⟨Z1148,(R (R Z5134 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u108 Z2174 108),(R Z6228 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2989 u26 26),(R (R Z7275 u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z602,Z4006,Z602,Z602⟩,⟨Z1399,Z5352,Z1399,Z1399⟩,⟨(R u102 Z2394 102),Z6438,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3164 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z758,Z4548,Z758,Z758⟩,⟨(R u94 Z1645 94),Z5852,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u100 Z2687 100),(R (R Z6805 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z287,Z3579,Z287,Z287⟩,⟨(R Z992 u24 24),Z4926,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2022,Z6091,Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z7112,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z481,Z3800,Z481,Z481⟩,⟨(R Z1256 u26 26),Z5200,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6292,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3018,(R (R Z7308 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4116,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1427,Z5417,Z1427,Z1427⟩,⟨(R u113 Z2525 113),Z6600,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3209,(R (R Z7562 u24 24) u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u63 Z3238 63),(R Z7822 u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨Z702,Z4226,Z702,Z702⟩,⟨(R u94 Z1478 94),Z5636,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2546 49),Z6691,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3418,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4716 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1800 100),Z5959,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),(R Z6908 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3642,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1046,(R (R Z5008 u48 48) u112 112),Z1046,Z1046⟩,⟨Z2119,Z6155,Z2119,Z2119⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7198 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3860,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5261,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2328,(R (R Z6371 u24 24) u88 88),Z2328,Z2328⟩,⟨(R Z3095 u44 44),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3258 127),Z35,Z35⟩,⟨Z719,(R (R Z4297 u48 48) u112 112),Z719,Z719⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5702 u48 48) u112 112),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2610 49),(R Z6748 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3465,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z937,(R (R Z4780 u48 48) u112 112),Z937,Z937⟩,⟨(R u102 Z1900 102),Z5998,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2781,(R (R Z6951 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z401 u104 104),Z3703,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1086,Z5060,Z1086,Z1086⟩,⟨Z2146,(R Z6188 u82 82),Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z7232 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z577,Z3884,Z577,Z577⟩,⟨Z1371,(R (R Z5303 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2367,(R (R Z6394 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3119,(R (R Z7500 u24 24) u88 88),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3297 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z745 79),(R (R Z4456 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5824 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u36 36),Z6777,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z261,Z3538,Z261,Z261⟩,⟨Z969,(R (R Z4894 u48 48) u112 112),Z969,Z969⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6040,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u63 Z2815 63),Z7062,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1167,(R (R Z5168 u48 48) u112 112),Z1167,Z1167⟩,⟨(R Z2187 u98 98),(R (R Z6237 u24 24) u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z2995 90),(R Z7281 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4036 u48 48) u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1403,Z5368,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6448,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,(R (R Z7544 u24 24) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z763 15),(R (R Z4636 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5859 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2691,Z6827,Z2691,Z2691⟩⟩,⟨⟨(R u102 Z292 102),Z3595,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1005,Z4934,Z1005,Z1005⟩,⟨(R Z2028 u104 104),(R Z6104 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,Z7159,Z2860,Z2860⟩⟩,⟨⟨(R Z485 u26 26),Z3820,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1262 90),Z5209,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6299,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3025 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4138,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1431 90),(R (R Z5460 u48 48) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2529 113),Z6616,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u94 Z3213 94),(R (R Z7566 u24 24) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3244 63),Z7839,(R u65 Z22 65)⟩,⟨Z706,(R (R Z4240 u48 48) u112 112),Z706,Z706⟩,⟨(R u94 Z1482 94),(R (R Z5647 u48 48) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2550 49),Z6703,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3434,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z885 u26 26),Z4738,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5967,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2753,(R Z6915 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3661,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1063,(R (R Z5032 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2128,Z6163,Z2128,Z2128⟩,⟨(R u49 Z2914 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3866,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5266,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2338,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2338,Z2338⟩,⟨(R u108 Z3100 108),(R (R Z7409 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u127 Z3263 127),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z730 15),Z4306,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R Z5734 u48 48) u112 112),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2624 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3491,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z949,Z4827,Z949,Z949⟩,⟨(R u102 Z1907 102),Z6007,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2789 102),(R (R Z6956 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3718,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5075,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u34 Z2156 34),(R Z6204 u82 82),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2961,(R Z7237 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z589 u44 44),Z3974,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1382,Z5310,Z1382,Z1382⟩,⟨(R u102 Z2379 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3139 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z749 79),(R (R Z4498 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5834 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2673 u36 36),(R (R Z6794 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3543,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z974,Z4908,Z974,Z974⟩,⟨Z1983,(R (R Z6048 u24 24) u88 88),Z1983,Z1983⟩,⟨Z2829,(R (R Z7086 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z450 65),Z3774,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1176 u88 88),(R (R Z5183 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),Z6248,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3002,(R Z7290 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u108 Z611 108),Z4054,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1413,(R (R Z5393 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6482,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z147,Z3378,Z147,Z147⟩,⟨(R u79 Z786 79),(R (R Z4657 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z5869 u48 48) u112 112),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨Z2700,Z6873,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z305 15),Z3615,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4941,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z6115 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z2873,Z7171,Z2873,Z2873⟩⟩,⟨⟨Z492,Z3829,Z492,Z492⟩,⟨(R u90 Z1268 90),Z5220,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,Z6335,Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4158,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1435 90),(R (R Z5499 u48 48) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2533 113),Z6628,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u94 Z3218 94),Z7676,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u94 Z3223 94),Z7783,(R u1 Z4 1)⟩,⟨Z684,Z4190,Z684,Z684⟩,⟨Z1445,(R (R Z5594 u48 48) u112 112),Z1445,Z1445⟩,⟨(R u113 Z2538 113),Z6663,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3395,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z810 u112 112),(R (R Z4680 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5898 u24 24) u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2719 49),Z6895,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3620,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1023,Z4980,Z1023,Z1023⟩,⟨Z2086,Z6123,Z2086,Z2086⟩,⟨(R Z2884 u24 24),(R (R Z7181 u82 82) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u90 Z502 90),Z3843,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1287,(R (R Z5243 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2312,(R (R Z6350 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u127 Z3062 127),Z7387,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3251 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z711 94),Z4262,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1499,(R (R Z5683 u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2593 u82 82) u98 98),Z6715,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩⟩,⟨⟨(R u1 Z195 1),Z3454,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z917,Z4750,Z917,Z917⟩,⟨Z1887,(R (R Z5976 u24 24) u88 88),Z1887,Z1887⟩,⟨Z2768,Z6933,Z2768,Z2768⟩⟩,⟨⟨Z371,Z3686,Z371,Z371⟩,⟨Z1071,(R (R Z5047 u48 48) u112 112),Z1071,Z1071⟩,⟨Z2135,(R Z6176 u82 82),Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3876,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨Z2344,(R (R Z6386 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u108 Z3109 108),(R (R Z7492 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u63 Z3269 63),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z737 15),(R (R Z4354 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z5743 u48 48) u112 112),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2636 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3505,Z244,Z244⟩,⟨Z961,Z4852,Z961,Z961⟩,⟨(R u102 Z1960 102),Z6023,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2795 102),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3737,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1122 94),Z5116,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2168,(R Z6220 u82 82),Z2168,Z2168⟩,⟨Z2982,(R Z7269 u82 82),Z2982,Z2982⟩⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,⟨Z1392,Z5345,Z1392,Z1392⟩,⟨Z2384,(R Z6424 u104 104),Z2384,Z2384⟩,⟨(R u127 Z3154 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z754 79),Z4534,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1629 u30 30),(R (R Z5848 u48 48) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u100 Z2683 100),(R (R Z6802 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3572,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z985,Z4920,Z985,Z985⟩,⟨Z2015,Z6079,Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R Z7092 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z470,Z3794,Z470,Z470⟩,⟨Z1235,Z5195,Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6280,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u90 Z3009 90),Z7295,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z630 15),Z4080,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1424 90),(R (R Z5412 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2515 49),Z6587,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3202 u30 30),(R (R Z7555 u24 24) u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3234 63),Z7807,(R u1 Z9 1)⟩,⟨(R Z695 u30 30),Z4210,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1469 u30 30),Z5607,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z175,Z3408,Z175,Z175⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4710 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1797 100),Z5943,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2733 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3637,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1032,Z4990,Z1032,Z1032⟩,⟨Z2110,Z6146,Z2110,Z2110⟩,⟨(R Z2906 u104 104),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5254 u48 48) u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2321,(R (R Z6356 u24 24) u88 88),Z2321,Z2321⟩,⟨Z3086,(R (R Z7399 u24 24) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3255 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z715,Z4282,Z715,Z715⟩,⟨(R u94 Z1530 94),(R (R Z5698 u48 48) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2597 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3460,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z926,Z4765,Z926,Z926⟩,⟨(R (R Z1896 u33 33) u38 38),Z5994,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z6946 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z380,Z3694,Z380,Z380⟩,⟨Z1076,Z5054,Z1076,Z1076⟩,⟨Z2143,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R Z7229 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z562,Z3881,Z562,Z562⟩,⟨Z1364,Z5296,Z1364,Z1364⟩,⟨Z2354,(R (R Z6390 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3115,(R (R Z7497 u24 24) u88 88),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3292 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z742 79),Z4440,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u94 Z1550 94),Z5750,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2658,(R Z6772 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z255,Z3528,Z255,Z255⟩,⟨Z965,(R (R Z4885 u48 48) u112 112),Z965,Z965⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6032,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2801,(R Z7050 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z3746,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1150 u24 24),Z5141,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2175 108),(R Z6232 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2990 u26 26),(R (R Z7277 u82 82) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 Z604 108),Z4026,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1400,(R (R Z5359 u48 48) u112 112),Z1400,Z1400⟩,⟨(R Z2397 u112 112),Z6439,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z759 15),Z4550,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),(R (R Z5853 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2688,(R Z6822 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u102 Z288 102),Z3589,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z995 u24 24),Z4929,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2024 u104 104),Z6095,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z7117,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3810,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1257 u26 26),(R (R Z5204 u48 48) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6294 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3019 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4118,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1428,Z5436,Z1428,Z1428⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3210 94),(R (R Z7563 u24 24) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3239 63),(R Z7829 u104 104),(R u65 Z19 65)⟩,⟨(R u94 Z703 94),Z4230,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1479 94),(R (R Z5639 u48 48) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6694,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨Z181,Z3420,Z181,Z181⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4718 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5962 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6909 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3644,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1048,Z5009,Z1048,Z1048⟩,⟨Z2121,Z6158,Z2121,Z2121⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7199 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3861,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5263,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2329,(R (R Z6372 u24 24) u88 88),Z2329,Z2329⟩,⟨(R Z3096 u44 44),(R (R Z7405 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3259 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z726 15),(R (R Z4298 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 Z1534 94),(R (R Z5704 u48 48) u112 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2619,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z225 65),Z3467,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z941,Z4782,Z941,Z941⟩,⟨(R u102 Z1901 102),Z5999,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2782 102),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3704,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1095,Z5066,Z1095,Z1095⟩,⟨(R u34 Z2153 34),(R Z6199 u82 82),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2955 113),(R Z7234 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,Z3885,Z579,Z579⟩,⟨Z1375,(R (R Z5307 u48 48) u112 112),Z1375,Z1375⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6395 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3124,(R (R Z7503 u24 24) u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3299 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z746 79),Z4466,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5828 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u36 36),(R (R Z6779 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z264,Z3539,Z264,Z264⟩,⟨Z970,(R (R Z4898 u48 48) u112 112),Z970,Z970⟩,⟨Z1977,(R (R Z6045 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z7067,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1168,(R (R Z5174 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2189,(R (R Z6238 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2997,(R Z7282 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z608,Z4042,Z608,Z608⟩,⟨Z1404,(R (R Z5369 u48 48) u112 112),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,(R (R Z7545 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z139,Z3365,Z139,Z139⟩,⟨(R u15 Z764 15),Z4637,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z5863 u48 48) u112 112),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u100 Z2692 100),(R Z6866 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u102 Z293 102),Z3596,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1006,Z4935,Z1006,Z1006⟩,⟨Z2029,Z6107,Z2029,Z2029⟩,⟨Z2862,Z7160,Z2862,Z2862⟩⟩,⟨⟨Z486,Z3823,Z486,Z486⟩,⟨(R u90 Z1264 90),Z5214,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6303,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3037 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4140,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1432 90),(R (R Z5484 u48 48) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2530 113),Z6619,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,Z7658,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3247 63),Z7841,(R u65 Z23 65)⟩,⟨(R u94 Z707 94),Z4242,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1483 94),(R (R Z5648 u48 48) u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6706,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3437,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z886 u26 26),Z4740,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1854 100),Z5968,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2755,Z6917,Z2755,Z2755⟩⟩,⟨⟨Z349,Z3663,Z349,Z349⟩,⟨Z1064,(R (R Z5038 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2130,Z6166,Z2130,Z2130⟩,⟨(R u49 Z2917 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3868,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨Z2339,(R (R Z6378 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u108 Z3105 108),(R (R Z7410 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3264,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z731 15),Z4310,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5735,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2632 113),(R Z6760 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3493,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z950,Z4831,Z950,Z950⟩,⟨Z1911,Z6008,Z1911,Z1911⟩,⟨Z2790,(R (R Z6957 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5084 u48 48) u112 112),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2159 u44 44),(R (R Z6208 u82 82) u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,(R Z7262 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u44 44),Z3978,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1387,Z5312,Z1387,Z1387⟩,⟨Z2380,(R (R Z6400 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3140 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z750 79),(R (R Z4500 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5839 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R (R Z6797 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z275,Z3553,Z275,Z275⟩,⟨Z978,Z4910,Z978,Z978⟩,⟨Z1989,Z6067,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R (R Z7087 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3787,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1177 u88 88),(R (R Z5187 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2217 108),Z6260,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3003,(R Z7291 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,⟨Z1414,(R (R Z5399 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2509 49),Z6486,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z152,Z3380,Z152,Z152⟩,⟨(R u79 Z787 79),(R (R Z4658 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z5870 u48 48) u112 112),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u49 Z2701 49),Z6878,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3616,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4948 u48 48) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6116 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2876,(R Z7173 u82 82),Z2876,Z2876⟩⟩,⟨⟨(R u90 Z495 90),Z3830,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1271 90),Z5235,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2300,Z6339,Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R Z7336 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R (R Z4174 u48 48) u112 112),Z669,Z669⟩,⟨(R u90 Z1436 90),(R (R Z5503 u48 48) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2534 113),(R Z6632 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u94 Z3219 94),Z7677,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3224,Z7786,(R u1 Z5 1)⟩,⟨Z689,Z4202,Z689,Z689⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6667,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3397,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z811,(R (R Z4694 u48 48) u112 112),Z811,Z811⟩,⟨(R (R Z1788 u33 33) u36 36),Z5922,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2727 113),Z6900,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3632,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1025,Z4984,Z1025,Z1025⟩,⟨(R Z2104 u33 33),Z6135,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2885 u24 24),(R Z7184 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z503,Z3847,Z503,Z503⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5244,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2317,(R (R Z6352 u24 24) u88 88),Z2317,Z2317⟩,⟨(R u127 Z3063 127),Z7392,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3252 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z712,Z4264,Z712,Z712⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5688,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2594,(R (R Z6717 u24 24) u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z200 1),Z3455,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z922,Z4751,Z922,Z922⟩,⟨(R (R Z1892 u33 33) u38 38),Z5978,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2774 u38 38),Z6934,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3689,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1072,(R (R Z5051 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2136,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3878,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1356,Z5293,Z1356,Z1356⟩,⟨Z2345,(R (R Z6387 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u108 Z3111 108),(R (R Z7493 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u63 Z3271 63),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u15 Z738 15),(R (R Z4356 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z5747 u48 48) u112 112),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2645,Z6767,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3510,Z247,Z247⟩,⟨Z962,(R (R Z4855 u48 48) u112 112),Z962,Z962⟩,⟨(R u102 Z1970 102),Z6026,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2796 102),(R (R Z7046 u82 82) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3739,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5123 u48 48) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2169,(R Z6223 u82 82),Z2169,Z2169⟩,⟨Z2986,(R Z7271 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u108 Z600 108),Z4000,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1393,(R (R Z5348 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u102 Z2391 102),Z6428,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3162 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z755 79),(R (R Z4538 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5849 u48 48) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2684,(R (R Z6803 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨Z284,Z3575,Z284,Z284⟩,⟨Z986,Z4921,Z986,Z986⟩,⟨Z2016,Z6080,Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R (R Z7093 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z472,Z3795,Z472,Z472⟩,⟨Z1247,Z5196,Z1247,Z1247⟩,⟨(R u108 Z2225 108),Z6284,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u90 Z3010 90),Z7305,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4106 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1425,(R (R Z5413 u48 48) u112 112),Z1425,Z1425⟩,⟨(R u49 Z2518 49),Z6591,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3203 u30 30),(R (R Z7556 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z3235 63),(R Z7820 u104 104),(R u1 Z10 1)⟩,⟨(R Z696 u30 30),Z4212,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1470 u30 30),(R (R Z5628 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6672,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3412,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4712 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1798 100),Z5947,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),(R Z6904 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3639,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1037,(R (R Z4998 u48 48) u112 112),Z1037,Z1037⟩,⟨Z2115,Z6147,Z2115,Z2115⟩,⟨(R Z2907 u88 88),(R Z7190 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5256,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2326,(R (R Z6367 u24 24) u88 88),Z2326,Z2326⟩,⟨(R Z3092 u44 44),(R (R Z7402 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3256 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z716 94),Z4290,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5699,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2598 49),Z6742,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3462,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z934,Z4768,Z934,Z934⟩,⟨(R Z1897 u33 33),Z5995,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2778 u38 38),(R (R Z6947 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z390,Z3696,Z390,Z390⟩,⟨Z1082,Z5056,Z1082,Z1082⟩,⟨(R u34 Z2144 34),(R Z6184 u82 82),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2947 113),(R Z7230 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨Z1366,Z5297,Z1366,Z1366⟩,⟨Z2355,(R (R Z6391 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u108 Z3116 108),(R (R Z7498 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R u127 Z3294 127),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z743 79),Z4450,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5819 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2662,Z6775,Z2662,Z2662⟩⟩,⟨⟨Z258,Z3531,Z258,Z258⟩,⟨Z966,Z4888,Z966,Z966⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6035 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2806,(R Z7052 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3749,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1153 u24 24),(R (R Z5144 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2178 108),Z6235,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2991 u26 26),(R Z7279 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z605,Z4030,Z605,Z605⟩,⟨Z1401,Z5366,Z1401,Z1401⟩,⟨Z2401,Z6443,Z2401,Z2401⟩,⟨(R u127 Z3166 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z760 15),Z4630,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5857 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2689 100),Z6825,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u102 Z289 102),Z3591,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z996 u24 24),Z4930,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2025 u104 104),Z6100,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,Z7144,Z2855,Z2855⟩⟩,⟨⟨(R Z483 u26 26),Z3813,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1259 u26 26),Z5206,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6295 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3023 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4122,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1429,Z5447,Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3211,(R (R Z7564 u24 24) u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3241 63),(R Z7831 u104 104),(R u65 Z20 65)⟩,⟨Z704,Z4234,Z704,Z704⟩,⟨(R u94 Z1480 94),Z5640,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2548 49),Z6695,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3432,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z876,(R (R Z4720 u48 48) u112 112),Z876,Z876⟩,⟨Z1817,(R Z5963 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6911 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3645,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1052,Z5010,Z1052,Z1052⟩,⟨Z2122,Z6159,Z2122,Z2122⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3863,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1330 90),(R (R Z5264 u48 48) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2330,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2330,Z2330⟩,⟨(R Z3097 u44 44),(R (R Z7407 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3260 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z727 15),(R (R Z4300 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u94 Z1535 94),(R (R Z5728 u48 48) u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2621 113),(R Z6752 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3488,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z943,(R (R Z4795 u48 48) u112 112),Z943,Z943⟩,⟨(R u102 Z1905 102),Z6000,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2783,(R (R Z6953 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3710,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5069 u48 48) u112 112),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u34 Z2154 34),(R Z6200 u82 82),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u113 Z2956 113),(R Z7235 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z587 u44 44),Z3886,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1376,(R (R Z5308 u48 48) u112 112),Z1376,Z1376⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6396 u24 24) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3127 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3316 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z747 79),Z4470,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5832 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u36 36),Z6781,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z269 u38 38),Z3540,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z972,(R (R Z4899 u48 48) u112 112),Z972,Z972⟩,⟨Z1978,(R (R Z6046 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u63 Z2824 63),(R (R Z7068 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3771,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1171,Z5175,Z1171,Z1171⟩,⟨Z2203,(R (R Z6240 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u90 Z2998 90),(R Z7287 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u108 Z609 108),Z4046,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1411,Z5370,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3188,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨(R u15 Z766 15),Z4646,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z5864 u48 48) u112 112),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u100 Z2693 100),(R Z6867 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z294,Z3613,Z294,Z294⟩,⟨Z1016,Z4936,Z1016,Z1016⟩,⟨Z2040,Z6111,Z2040,Z2040⟩,⟨Z2870,Z7162,Z2870,Z2870⟩⟩,⟨⟨(R u90 Z488 90),Z3826,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1265 90),(R (R Z5218 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6319,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3045 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4142,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1433 90),(R (R Z5490 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2531 113),Z6623,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3215,(R Z7670 u104 104),Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3248 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z708,Z4246,Z708,Z708⟩,⟨Z1490,(R (R Z5649 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z6712,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3439,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z887,(R (R Z4747 u48 48) u112 112),Z887,Z887⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5970,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2757,(R (R Z6918 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z353,Z3665,Z353,Z353⟩,⟨Z1065,Z5040,Z1065,Z1065⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3873,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1343,Z5286,Z1343,Z1343⟩,⟨Z2341,(R (R Z6379 u24 24) u88 88),Z2341,Z2341⟩,⟨Z3106,Z7411,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3265 63),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z732 15),Z4320,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5736,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2633 113),(R Z6761 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3495,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z951,Z4836,Z951,Z951⟩,⟨Z1923,Z6015,Z1923,Z1923⟩,⟨(R u102 Z2791 102),(R (R Z6958 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3722,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1110 94),Z5086,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 Z2163 108),(R Z6211 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2966,(R Z7263 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z591 u44 44),Z3982,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1388,(R (R Z5323 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2381,Z6402,Z2381,Z2381⟩,⟨(R u127 Z3151 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3320,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z751 79),Z4510,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1606,(R (R Z5843 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u100 Z2679 100),(R (R Z6798 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z276,Z3559,Z276,Z276⟩,⟨Z979,(R (R Z4917 u48 48) u112 112),Z979,Z979⟩,⟨Z2001,Z6071,Z2001,Z2001⟩,⟨(R u127 Z2837 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z455,Z3791,Z455,Z455⟩,⟨(R Z1179 u88 88),(R (R Z5188 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2218 108),Z6264,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3004 90),(R Z7292 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,⟨(R u90 Z1421 90),(R (R Z5404 u48 48) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2510 49),Z6571,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3199 u30 30),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨Z158,Z3392,Z158,Z158⟩,⟨(R u79 Z789 79),(R (R Z4660 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1765,(R (R Z5871 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6880,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3617,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1020 u82 82),Z4949,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6118,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R Z2881 u24 24),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z496,Z3831,Z496,Z496⟩,⟨Z1273,Z5236,Z1273,Z1273⟩,⟨Z2302,Z6343,Z2302,Z2302⟩,⟨(R u127 Z3056 127),Z7340,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R (R Z4176 u48 48) u112 112),Z671,Z671⟩,⟨Z1437,(R (R Z5504 u48 48) u112 112),Z1437,Z1437⟩,⟨(R u113 Z2535 113),(R Z6652 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3220,Z7682,Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3232 63),Z7793,(R u1 Z6 1)⟩,⟨(R Z692 u30 30),Z4204,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1464,(R (R Z5604 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2541,Z6668,Z2541,Z2541⟩⟩,⟨⟨Z173,Z3399,Z173,Z173⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4696 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1789 u33 33) u36 36),Z5931,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2731 113),(R Z6901 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3633,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1027,(R (R Z4987 u48 48) u112 112),Z1027,Z1027⟩,⟨(R Z2107 u33 33),Z6139,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2886,(R Z7185 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u90 Z504 90),Z3848,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1317 90),Z5245,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,(R (R Z6353 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3068,Z7394,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3253 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z713 94),Z4266,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1528 94),(R (R Z5689 u48 48) u112 112),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2595 49),Z6728,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3456,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z924,Z4762,Z924,Z924⟩,⟨(R (R Z1893 u33 33) u38 38),Z5980,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2775,Z6944,Z2775,Z2775⟩⟩,⟨⟨(R Z377 u24 24),Z3690,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1074,(R (R Z5052 u48 48) u112 112),Z1074,Z1074⟩,⟨(R u34 Z2141 34),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2940 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1361,(R (R Z5294 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2347,(R (R Z6388 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u108 Z3113 108),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3273 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z739 15),Z4422,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5748 u48 48) u112 112),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2647,Z6770,Z2647,Z2647⟩⟩,⟨⟨Z249,Z3524,Z249,Z249⟩,⟨Z963,Z4857,Z963,Z963⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z6028,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u102 Z2798 102),(R Z7047 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3741,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1129,Z5125,Z1129,Z1129⟩,⟨Z2172,(R Z6227 u82 82),Z2172,Z2172⟩,⟨(R Z2988 u26 26),(R (R Z7274 u82 82) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u108 Z601 108),Z4002,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1394,Z5350,Z1394,Z1394⟩,⟨(R u102 Z2392 102),Z6436,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3163 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z757 79),(R (R Z4540 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u94 Z1644 94),Z5851,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u100 Z2685 100),(R (R Z6804 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u102 Z286 102),Z3578,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z990,Z4924,Z990,Z990⟩,⟨Z2019,Z6087,Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R (R Z7094 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3799,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1248,Z5197,Z1248,Z1248⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨Z3012,(R (R Z7307 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4108 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1426,(R (R Z5414 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6595,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3208,(R (R Z7561 u24 24) u88 88),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3237 63),(R Z7821 u104 104),(R u1 Z12 1)⟩,⟨(R Z697 u30 30),Z4224,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1471 u30 30),(R (R Z5634 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2545 49),Z6690,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3417,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4714 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1799 100),Z5955,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),(R Z6905 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3641,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1038,Z5000,Z1038,Z1038⟩,⟨Z2116,Z6148,Z2116,Z2116⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7196 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3859,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1324 90),Z5260,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,(R (R Z6368 u24 24) u88 88),Z2327,Z2327⟩,⟨(R Z3094 u44 44),(R (R Z7403 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3257 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z717 94),Z4294,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5700,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2607 49),Z6747,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z218,Z3463,Z218,Z218⟩,⟨Z935,Z4771,Z935,Z935⟩,⟨(R u102 Z1899 102),Z5996,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2779 u38 38),(R (R Z6950 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3697,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1083,Z5057,Z1083,Z1083⟩,⟨(R u34 Z2145 34),(R Z6186 u82 82),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2952 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z567,Z3883,Z567,Z567⟩,⟨Z1369,(R (R Z5299 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2358,(R (R Z6392 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u108 Z3117 108),(R (R Z7499 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3295 127),Z88,Z88⟩,⟨(R u79 Z744 79),(R (R Z4454 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5822,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,Z6776,Z2665,Z2665⟩⟩,⟨⟨Z259,Z3536,Z259,Z259⟩,⟨Z967,(R (R Z4890 u48 48) u112 112),Z967,Z967⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6036 u82 82),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u63 Z2814 63),(R (R Z7054 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2181,Z6236,Z2181,Z2181⟩,⟨Z2992,(R Z7280 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4034 u48 48) u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1402,Z5367,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6444,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,(R (R Z7543 u24 24) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z761 15),(R (R Z4634 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5858 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2690 100),Z6826,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3593,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1004,(R (R Z4933 u48 48) u112 112),Z1004,Z1004⟩,⟨(R Z2027 u104 104),(R Z6103 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R Z7157 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z484 u26 26),Z3816,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1260 u26 26),Z5207,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2278 108),(R (R Z6296 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4126,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1430,(R (R Z5450 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u113 Z2528 113),Z6615,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u94 Z3212 94),(R (R Z7565 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3242 63),(R Z7832 u104 104),(R u65 Z21 65)⟩,⟨(R u94 Z705 94),(R (R Z4238 u48 48) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1481 94),(R (R Z5643 u48 48) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6698,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3433,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z877,Z4733,Z877,Z877⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5964 u82 82),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2750,(R Z6914 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z344 79),Z3649,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1053,Z5011,Z1053,Z1053⟩,⟨Z2125,Z6162,Z2125,Z2125⟩,⟨Z2912,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z3864,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5265,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2331,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2331,Z2331⟩,⟨Z3099,(R (R Z7408 u24 24) u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3261 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z728 15),Z4302,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 Z1536 94),Z5733,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2622 113),(R Z6756 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3489,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z948,(R (R Z4809 u48 48) u112 112),Z948,Z948⟩,⟨(R u102 Z1906 102),(R Z6002 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2787 102),(R (R Z6955 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3716,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5071,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2155,(R Z6203 u82 82),Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z7236 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3958 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1381,(R (R Z5309 u48 48) u112 112),Z1381,Z1381⟩,⟨(R Z2373 u38 38),(R (R Z6398 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3128 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3317,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z748 79),Z4490,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5833 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2672 u36 36),(R (R Z6793 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3542,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z973,(R (R Z4900 u48 48) u112 112),Z973,Z973⟩,⟨Z1980,(R (R Z6047 u24 24) u88 88),Z1980,Z1980⟩,⟨(R u63 Z2826 63),(R (R Z7083 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1174,(R (R Z5179 u48 48) u112 112),Z1174,Z1174⟩,⟨(R Z2212 u44 44),Z6244,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3001 90),(R Z7289 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u108 Z610 108),Z4050,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1412,Z5371,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6478,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3189,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z146,Z3375,Z146,Z146⟩,⟨(R u79 Z785 79),Z4648,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z5865 u48 48) u112 112),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2695,Z6870,Z2695,Z2695⟩⟩,⟨⟨Z300,Z3614,Z300,Z300⟩,⟨(R (R Z1017 u82 82) u88 88),Z4939,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z6114 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z2871,Z7169,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z491 90),Z3827,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1267 90),Z5219,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6328,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3049 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4146,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1434 90),(R (R Z5495 u48 48) u112 112),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2532 113),Z6626,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u94 Z3216 94),Z7674,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3249 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z709 94),Z4248,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1491,Z5652,Z1491,Z1491⟩,⟨(R u113 Z2569 113),Z6713,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z188,Z3451,Z188,Z188⟩,⟨(R Z888 u26 26),Z4748,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R Z5974 u24 24) u88 88),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2764,Z6929,Z2764,Z2764⟩⟩,⟨⟨Z354,Z3668,Z354,Z354⟩,⟨Z1069,Z5041,Z1069,Z1069⟩,⟨Z2133,(R Z6172 u82 82),Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3874,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1344,(R (R Z5288 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2342,(R (R Z6380 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u108 Z3107 108),Z7432,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u63 Z3266 63),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z734 15),Z4340,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u94 Z1540 94),Z5737,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2634 113),(R Z6762 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3496,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z952,Z4844,Z952,Z952⟩,⟨(R u102 Z1958 102),Z6019,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),Z6980,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3733,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1111 94),Z5094,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 Z2165 108),(R Z6212 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2976,(R Z7264 u82 82),Z2976,Z2976⟩⟩,⟨⟨Z593,Z3986,Z593,Z593⟩,⟨Z1389,Z5340,Z1389,Z1389⟩,⟨(R u102 Z2382 102),Z6404,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3152 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3323,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z752 79),Z4512,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5844,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u100 Z2681 100),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u102 Z277 102),Z3560,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z980,Z4918,Z980,Z980⟩,⟨Z2002,(R Z6075 u104 104),Z2002,Z2002⟩,⟨(R u127 Z2840 127),(R (R Z7089 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z459,Z3792,Z459,Z459⟩,⟨(R Z1180 u88 88),(R (R Z5189 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2219 108),(R Z6268 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3006 90),(R (R Z7293 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4060,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1422 90),(R (R Z5408 u48 48) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2511 49),Z6579,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3200 u30 30),(R (R Z7553 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3393,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u79 Z790 79),Z4676,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1783,Z5872,Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R Z6884 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3618,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1021 u88 88),Z4950,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,Z6119,Z2083,Z2083⟩,⟨(R Z2882 u24 24),(R Z7176 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u90 Z497 90),Z3832,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1274,Z5239,Z1274,Z1274⟩,⟨Z2303,Z6348,Z2303,Z2303⟩,⟨(R u127 Z3057 127),Z7341,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z676,Z4178,Z676,Z676⟩,⟨Z1438,(R (R Z5505 u48 48) u112 112),Z1438,Z1438⟩,⟨(R u113 Z2536 113),Z6658,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u94 Z3221 94),Z7684,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40741 ok40741)
