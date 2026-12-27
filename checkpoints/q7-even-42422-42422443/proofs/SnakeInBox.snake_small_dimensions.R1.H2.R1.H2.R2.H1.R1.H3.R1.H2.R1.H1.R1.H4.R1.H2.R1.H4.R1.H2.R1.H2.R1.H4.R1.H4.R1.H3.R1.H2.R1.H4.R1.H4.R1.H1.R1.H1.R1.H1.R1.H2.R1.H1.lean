import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 1098992669428711462) (lf 57349)) (node (lf 1564827) (lf 1117005970372755534) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 963883575726948398) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 1062972119552196658) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268778631) (lf 3482023) (lf 129756331606108) (lf 10268778631)) (node (lf 1941645) (lf 117653516058640) (lf 1941645) (lf 1941645)) (node (lf 12470512453668972421186) (lf 927841584031465526) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 93467615510536) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422773267) (lf 963877532842246168) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 927825091357048856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716380) (lf 981902379933450326) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056879) (lf 108861583835156) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349909) (lf 138549404860468) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564855) (lf 1134992876326354972) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 860288693830090772) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 107764756545596) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3490127) (lf 945870282903142450) (lf 1138823)) (node (lf 4362346513) (lf 702645106632753168) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478226456770) (lf 109963377033268) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 1004413780731969604) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 63225878437907) (lf 1117005965339246608) (lf 63225878437907) (lf 63225878437907)) (node (lf 14094467220) (lf 9150566945342316298294) (lf 14094467220) (lf 14094467220)) (node (lf 1153058410315284712) (lf 936842190108573704) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004465157) (lf 109964250284060) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 1117004867975446552) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 1135024767532761174) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 114359142154260) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 1135014320695902262) (lf 10537361555) (lf 10537361555)) (node (lf 178127595151426) (lf 9150566931048665137180) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 12819185706) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 127556503011396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 101161244491832) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 109961631989776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 119852807749684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13724936103172250566708) (lf 1099000918181838922) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1206980094371930116) (lf 10939121680) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538661834773) (lf 819738698689396760) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713690646) (lf 1135019268766662714) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980598971) (lf 91268860657676) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 4496818222) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393243) (lf 109961632137244) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315726437) (lf 14965997631) (lf 7315726437) (lf 7315726437)) (node (lf 17249042680) (lf 103365502009386) (lf 17249042680) (lf 17249042680))) (node (node (lf 51129237020685) (lf 13690732579) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 100063074762798) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 1827024) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 1704024) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 1044938474623041596) (lf 10134560903)) (node (lf 1400875) (lf 102258474123280) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 138552156323892) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986667575) (lf 134155384815708) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239495) (lf 107212584632344) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508519) (lf 927825091356950552) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626206978123) (lf 1135020364117164096) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 936852085981806604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 13086752820) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 85769423585308) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1044940126038065160) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 11946098738) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 113263120769102) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8486466157489704943750) (lf 7516717102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 122606687289382) (lf 16980484301) (lf 16980484301)) (node (lf 3440955) (lf 129757942218856) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 7453331375972059414570) (lf 548869)) (node (lf 1826967) (lf 1117010368419266646) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 1135020364117164078) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255348851) (lf 1004413779926663224) (lf 8255348851) (lf 8255348851))) (node (node (lf 110511187370117) (lf 3195253) (lf 1044950569250947154) (lf 110511187370117)) (node (lf 61026049810471) (lf 117661166649360) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602707) (lf 1135007169977516086) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 107761266884616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 1116999920173121560) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1116976278525181976) (lf 31339772813337) (lf 31339772813337)) (node (lf 8657805401) (lf 119860190117978) (lf 8657805401) (lf 8657805401)) (node (lf 14093889000144529899582) (lf 9932832788) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 720660063086346376) (lf 100066497396790) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705601568) (lf 981894680399265820) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361843598311524) (lf 114362028294164) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424537) (lf 115461338054716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3227987) (lf 846777890921480248) (lf 1204363)) (node (lf 10805805208) (lf 83567178874896) (lf 10805805208) (lf 10805805208)) (node (lf 8634058124478159274122) (lf 1135007169977434164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 122608700588100) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 702645107840745496) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376168596) (lf 112162668806202) (lf 16376168596) (lf 16376168596)) (node (lf 1153058410315186360) (lf 828737104401334280) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182836931262867980292) (lf 927831143905607708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 9150512885654113337368) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 136353133035632) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 103365233573926) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 100059182432302) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 12819300408) (lf 8255266891) (lf 8255266891)) (node (lf 3326247) (lf 13288276038) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 891816086486958140) (lf 10000375941)) (node (lf 15503515783) (lf 1134992876326060048) (lf 15503515783) (lf 15503515783)) (node (lf 1062963875027648652) (lf 13691846708) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104933028069) (lf 13960208476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246853) (lf 10939269136) (lf 10537246853) (lf 10537246853)) (node (lf 64325524332597) (lf 112160386957336) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951430) (lf 117661166649408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 103363488743436) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 113260637044782) (lf 5838659591) (lf 5838659591)) (node (lf 138001260044443) (lf 981870486713909276) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 1004384089891045384) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 13960036394) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 113260637044800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 109963645501486) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 1826904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 16376266868) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 114362497597510) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 117653515960336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191291231262545068174) (lf 1135020364117164084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130743) (lf 6789032397843495747592) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 13892706439) (lf 13892706439)) (node (lf 65424633159703) (lf 1116976278525083672) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191309338) (lf 136347495825472) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067245757) (lf 114358605283340) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 18143619751945) (lf 13691543604) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570810909) (lf 918834390011133980) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 14966423564) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 134152364916786) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 138551887888419) (lf 221207) (lf 221207)) (node (lf 128107132035271) (lf 113263120072750) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584211047) (lf 1004410480452206634) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 6936804531906789441586) (lf 155659)) (node (lf 1318945) (lf 1117012565295038554) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 119854284357678) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986896947) (lf 122607895248952) (lf 7986896947) (lf 7986896947))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 138551887888400) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 1117002670965456950) (lf 14698569875) (lf 14698569875)) (node (lf 113643491687329514818043960) (lf 115457848393736) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013756563) (lf 85765396914204) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 963880281621315608) (lf 66524279136281) (lf 66524279136281)) (node (lf 193522637144096) (lf 138551887888496) (lf 193522637144096) (lf 193522637144096)) (node (lf 2105567) (lf 134150351650836) (lf 2105567) (lf 2105567))) (node (node (lf 828750302635262088) (lf 112162401181750) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 581699) (lf 927853683893977116) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 122605479329812) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 129754989428796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3424599) (lf 9002857885863061717048) (lf 1597587)) (node (lf 417827) (lf 963853888912556048) (lf 417827) (lf 417827)) (node (lf 130305886871749) (lf 963872580610506804) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329415221) (lf 122608834773062) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 900805697581842456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587159) (lf 1135009369000771642) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615707) (lf 114358336815112) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 1116982328255512604) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 9298140881439586730008) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 1117005965339525198) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 13960003622) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 1116994973108994106) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 13690634286) (lf 15369576645) (lf 15369576645)) (node (lf 16846266603) (lf 14966816828) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 134153707094086) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3490145) (lf 114361826508860) (lf 1105927)) (node (lf 1908903) (lf 13422149648) (lf 1908903) (lf 1908903)) (node (lf 1504245711217672206) (lf 13422690356) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1135043461982863588) (lf 1062972121699680338) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095354028164) (lf 113260637044752) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716799950966136882) (lf 83570400280600) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798001593970114710) (lf 138551887888448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 13959790604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282175639) (lf 136350381572142) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 819740897712701468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 1004410478170505224) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 129753781469226) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 119857706909760) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 102262098051118) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 15571083368) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 129756465823826) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 1098992671844630602) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 138546787024912) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858317001) (lf 119854284357684) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781943) (lf 630578720528236552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224988445433233416) (lf 109961363611672) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 918834389742698520) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 119860459274330) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975724) (lf 1062926485121892364) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 48930482233353) (lf 119857706909748) (lf 48930482233353) (lf 48930482233353)) (node (lf 16980091037) (lf 8043618171436002656284) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 105012756447244) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 111063023042616) (lf 3260685) (lf 3260685))) (node (node (lf 10551816850932691550222) (lf 117661435715670) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 114912455598217) (lf 136352864600110) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943823) (lf 122606955757610) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 846767995316830246) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 8707691962986127622194) (lf 1138821)) (node (lf 270365) (lf 136350381572208) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 138546787516462) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 1099000916973879352) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885902347) (lf 3539321) (lf 2885902347) (lf 2885902347)) (node (lf 63225610018867) (lf 13691125776) (lf 63225610018867) (lf 63225610018867)) (node (lf 14161584277) (lf 1117004869988712502) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554745) (lf 129751499767816) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 837759151358033948) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 1135017067461705752) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 1135020369486250062) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 846758099712180244) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 100066497790006) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 1117004868243882012) (lf 1630403) (lf 1630403)) (node (lf 15638241481) (lf 1098983322371915796) (lf 15638241481) (lf 15638241481)) (node (lf 3440927) (lf 13960249412) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 114361558040632) (lf 1409359877)) (node (lf 1368103) (lf 1134990677302771728) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 13422297140) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724936103172250681444) (lf 1004418179181199434) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887580933094851559428) (lf 10939293760) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 702645112269930520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 963882482926272570) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 81373255860236) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312389) (lf 100066497314862) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 85765397004316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 9298276025712291807322) (lf 1990851) (lf 1990851)) (node (lf 1056881) (lf 129753513033766) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025421) (lf 13422297123) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 7516618798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 14966898758) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 127556905664586) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 945859282015502396) (lf 4764803079)) (node (lf 1908921) (lf 7516569616) (lf 1908921) (lf 1908921)) (node (lf 131405666967755) (lf 117661435084852) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147447) (lf 129757338239064) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 136350381572112) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 837753097467363352) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8120901657) (lf 13691125824) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 127552744914956) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 102265520603188) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 112160655441948) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008067021611204) (lf 105012487979016) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3482023) (lf 107764085456946) (lf 3482023) (lf 3482023))) (node (node (lf 6936696433977169445004) (lf 136350381572160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489772093634) (lf 13690732590) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726093) (lf 16376389748) (lf 15906726093) (lf 15906726093)) (node (lf 3309881) (lf 16375513176) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 13959397464) (lf 9739988966106397196292)) (node (lf 1941675) (lf 112162668757008) (lf 1941675) (lf 1941675)) (node (lf 14027423944) (lf 138546787516468) (lf 14027423944) (lf 14027423944)) (node (lf 66528440393833) (lf 81372987424776) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 112160387129368) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 837753097870065688) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 963883583377424462) (lf 8389369947) (lf 8389369947)) (node (lf 1139548161054703804) (lf 97866467393556) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 84628054252200188107210760) (lf 136350381572148) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 112160655540252) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 12819005460) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 12348784696) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 136353133387896) (lf 1564833) (lf 1564833)) (node (lf 936859236700815496) (lf 119860458373166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 70926084186217) (lf 1004411580500721714) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 8707755006783841157158) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 1044926379995103270) (lf 90117)) (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 981897974504865838) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200706664) (lf 1099000916571226162) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 110511187370119) (lf 3506545) (lf 134154378182748) (lf 110511187370119)) (node (lf 15906349197) (lf 136347495432208) (lf 15906349197) (lf 15906349197)) (node (lf 12470404365078690807826) (lf 981884780365217846) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 97865662087176) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 981891931351760920) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 963853888912883736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 117661166862422) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 111060607123476) (lf 1007735) (lf 1007735))) (node (node (lf 101715094446217) (lf 138546787147828) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568160) (lf 112163609083932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642341) (lf 1004406080929234964) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 108864268189756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3539279) (lf 114361155387442) (lf 1204359)) (node (lf 270353) (lf 83565970915344) (lf 270353) (lf 270353)) (node (lf 8043708269824413548682) (lf 112162400288820) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 122609506746436) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 1117010363385823248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16376283284) (lf 1116992771199991862) (lf 16376283284) (lf 16376283284)) (node (lf 9445854497302812360888) (lf 6789203534629336137736) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182728842672787832836) (lf 112160655302684) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297241) (lf 1135019266484961304) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925349) (lf 119860458553434) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 93469628776486) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 102265520652346) (lf 10537361547) (lf 10537361547)) (node (lf 178125514752004) (lf 1116978477548830748) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 14966669354) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 129755526299716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3293533) (lf 1062950674377703480) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 112160655245328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707800064226900869260) (lf 7516717108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104933028083) (lf 122609641062482) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246859) (lf 10939170832) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 837753097467314200) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 9150548933142830039098) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 93467883945996) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 13086752814) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 112160655392796) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 134155384815679) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 107763548586026) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 13691543616) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 1116992771199516718) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 14094426194) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 1704028) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 1098981670956793916) (lf 11208302727)) (node (lf 58827831894059) (lf 4295393296) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 963883575726948404) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 1099005865245966440) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723143) (lf 89620398637080) (lf 5301723143) (lf 5301723143)) (node (lf 65424767508503) (lf 963853888912785432) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398212635) (lf 1117010363385823296) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 846753701665669132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 13422198819) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221977629) (lf 1116978477548339228) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 1098983321566609416) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 11946131506) (lf 3227913) (lf 3227913))) (node (node (lf 846764701413179532) (lf 119860190535770) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 114912455614661) (lf 136347495432238) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598604) (lf 122606687322150) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473723) (lf 134155988795496) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 936852087995072554) (lf 90119)) (node (lf 1564815) (lf 1135024764781297750) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 117655261069358) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 122609506648120) (lf 7852679251) (lf 7852679251))) (node (node (lf 13490004101) (lf 3277173) (lf 1099005860212703320) (lf 13490004101)) (node (lf 11142112669538808283150) (lf 119860189937680) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 112163609296950) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943320) (lf 108860778528776) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 1134996726496591896) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1134990677303099416) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241853473) (lf 1117012567778066522) (lf 6241853473) (lf 6241853473)) (node (lf 2105595) (lf 9932865556) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 107214598045750) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806492703664705568800) (lf 109961632677916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361844068098150) (lf 122609506353172) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490073) (lf 12617187388) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3277139) (lf 846777891189915704) (lf 1335435)) (node (lf 1335331) (lf 109961363521552) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 102258876825652) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056519836713138) (lf 1062972120760156228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 702645108243398680) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 963872580610555962) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968632) (lf 846751502642413576) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182836931263069331460) (lf 963877533110681628) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064487979) (lf 963853890657894424) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 138552156323952) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 107763280150566) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 963877535123947578) (lf 14698111123) (lf 14698111123)) (node (lf 13758963909) (lf 102258474123310) (lf 13758963909) (lf 13758963909)) (node (lf 8255266859) (lf 14966784056) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 13288308806) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 936859785784541244) (lf 13221601413)) (node (lf 1035927981061849222) (lf 3490037776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 113263120072756) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 14966980700) (lf 16980582645) (lf 16980582645))) (node (node (lf 112710479093893) (lf 13086752784) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 927825091356901400) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 119860189937728) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 107761535320076) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 117658683621422) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 85769423536156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 12818907144) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 11409227818) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 113262784528448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 112162668757038) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 1564764) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 14093582418) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 1098992671576195142) (lf 11208417415)) (node (lf 12550758539) (lf 119852807651344) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 117655261069364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880279) (lf 7305541231908302716936) (lf 16577880279) (lf 16577880279))) (node (node (lf 113259295359110) (lf 878304192119652376) (lf 113259295359110) (lf 113259295359110)) (node (lf 93694038668630720082395158) (lf 1134990677303001112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 138546787516480) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 1098992667683880972) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 113254932578339) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 837755296893321244) (lf 12685107357) (lf 12685107357)) (node (lf 16040927463) (lf 1004400582834143244) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 103366441533496) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 138551888207996) (lf 221199) (lf 221199)) (node (lf 114912455614601) (lf 117661166649390) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584211023) (lf 1004413778987139114) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 936849888703348774) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 936849889508655154) (lf 286739)) (node (lf 2214830105) (lf 1117012567442522202) (lf 2214830105) (lf 2214830105)) (node (lf 129207314784459) (lf 1117012562409111598) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255332435) (lf 122607895281720) (lf 8255332435) (lf 8255332435))) (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 113263388508176) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 1135017069474971702) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445145505848) (lf 9127526408) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 89620667072540) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 981894680130830360) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 1135043458961997944) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 6936804515414115024916) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 963870386754863158) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 963882480913006620) (lf 614467) (lf 614467)) (node (lf 15638257865) (lf 122605479362580) (lf 15638257865) (lf 15638257865)) (node (lf 3522845) (lf 134153036005436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 936857586492817464) (lf 7158066364012550996100)) (node (lf 1368227) (lf 981868287690473488) (lf 1368227) (lf 1368227)) (node (lf 112713566560397) (lf 102262098051124) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 122608834805830) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620322978) (lf 918820096091324440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254343) (lf 109963645943866) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615675) (lf 114358336847880) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657349) (lf 1116999920441557020) (lf 86321931657349) (lf 86321931657349)) (node (lf 67623924949035) (lf 1116976278525575192) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 9150566962934502342742) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 11140792358) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 1116999922454822970) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490495621) (lf 113254932578350) (lf 13490495621) (lf 13490495621)) (node (lf 15906726091) (lf 13154902084) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 13960298570) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1044949475376562236) (lf 1006706695)) (node (lf 12416508041) (lf 13690585104) (lf 12416508041) (lf 12416508041)) (node (lf 1504262753983479822) (lf 136352864600116) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2023543) (lf 1099000918718709842) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 117658683621392) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1116976278525034520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901719) (lf 113263388508224) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019293) (lf 115458116829196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429659287) (lf 136352529055790) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 837755296490618908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 891817738707189768) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 134151828045866) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 119859854393408) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 1116994970222805038) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868452) (lf 15839256684) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506487) (lf 753752) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3260781) (lf 115462680281170) (lf 1122313)) (node (lf 1053944578863022218) (lf 100059853537296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912791199944) (lf 1117012562409111604) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577650871) (lf 630578720796672008) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 109962102767640) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 7600878297068635340824) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868826) (lf 13691846768) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445872513900345131196) (lf 1098955282677727244) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48932092846089) (lf 119859854393396) (lf 48932092846089) (lf 48932092846089)) (node (lf 138551150198940) (lf 837755300114546716) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911047) (lf 1044940126306500620) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 13960151096) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 119860458971226) (lf 1319067) (lf 1319067)) (node (lf 128106595131529) (lf 138551887888430) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 1062972119015325738) (lf 16040911055) (lf 16040911055)) (node (lf 3506497) (lf 9002857875967457067046) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 9002839868166017318962) (lf 1204357)) (node (lf 2214797329) (lf 138549404860528) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 1135043453861691438) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 122608163684412) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 32439150206995) (lf 136353133035536) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443400341) (lf 1135019268498227254) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283625) (lf 134149546344456) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29138736029715) (lf 89620667170844) (lf 29138736029715) (lf 29138736029715)) (node (lf 11511308765289750364184) (lf 963882480644571160) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 942183) (lf 981902380201885782) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 846758099980615700) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 1116992774085738550) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 1135019266753396764) (lf 1663171) (lf 1663171)) (node (lf 16712016073) (lf 1099000914557960212) (lf 16712016073) (lf 16712016073)) (node (lf 3473695) (lf 115461874925636) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 114361558073400) (lf 4630585349)) (node (lf 30239724199943) (lf 85764994203664) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306155323533) (lf 13690732596) (lf 130306155323533) (lf 130306155323533)) (node (lf 13724936103172250681396) (lf 122609103208522) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1206973497100812292) (lf 13423108163) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538930286643) (lf 9150287705672744402968) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003799) (lf 981896881435787322) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599027) (lf 7231790286609372577804) (lf 16980599027) (lf 16980599027))) (node (node (lf 702645114753925252) (lf 102265520603182) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916399648939) (lf 819740897712652316) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 1135043453861691504) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 134151559610406) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237069837) (lf 13423108160) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 136347495333934) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 13557555274) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 129755928952906) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 103360267747388) (lf 2617434119)) (node (lf 1908873) (lf 136347495284752) (lf 1908873) (lf 1908873)) (node (lf 114912858300559) (lf 119860458373172) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896983) (lf 134153237332056) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301739535) (lf 138549404860432) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 83567179104280) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510616) (lf 136353133035584) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68727329235005) (lf 129751768203276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 4295393315) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 927827290380206108) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 122604674023432) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 108863597101106) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 136352529055808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7896134315035445444742) (lf 113254932676654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590605) (lf 1004403883113906214) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326265) (lf 15570108508) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1188959098322862084) (lf 3375473) (lf 127557308317784) (lf 1188959098322862084)) (node (lf 15906349227) (lf 13422297104) (lf 15906349227) (lf 15906349227)) (node (lf 1728595) (lf 1135043453861691444) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 6936642379230459625480) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1812111379) (lf 112163273506840) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 9297996766251510611992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 113263120351310) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204256956) (lf 101165002326036) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 84122774184073) (lf 136347495456820) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 981870486714056732) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 14966489108) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 127555697705016) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 138552156643452) (lf 1826977) (lf 1826977)) (node (lf 1044945627757707400) (lf 13691125806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577380161132323242088) (lf 1004418177570586674) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 9002902911963730853926) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 6789203553321033809962) (lf 155653)) (node (lf 1237135) (lf 117658683834454) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 113257214492718) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 1004410481391730744) (lf 1990771) (lf 1990771))) (node (node (lf 13490004103) (lf 3539313) (lf 1099005866386817128) (lf 13490004103)) (node (lf 129754989936780) (lf 138546787123216) (lf 129754989936780) (lf 129754989936780)) (node (lf 12470512451469747699730) (lf 100063074844726) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 101164197019656) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659219) (lf 89620399128600) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 981868287690801176) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1117010368754810966) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 13959856148) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349897) (lf 138551552344116) (lf 101715631349897) (lf 101715631349897)) (node (lf 11806492703664705601592) (lf 927851484870721564) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 1004410478975811604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 111063291478076) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3162451) (lf 936852088934596664) (lf 1335431)) (node (lf 532513) (lf 83566373568528) (lf 532513) (lf 532513)) (node (lf 8634004080183119200394) (lf 100063074762804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 1004418178778546244) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 1135026961187029008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134154513055892) (lf 9298276005921082507318) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315284664) (lf 6936804508817045258248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836931263069331474) (lf 112161126055964) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16711622809) (lf 7896134288639582126104) (lf 16711622809) (lf 16711622809)) (node (lf 1990885) (lf 1117012568046501978) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 97867675353126) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 107214866481210) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 1134992876326748188) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 12819251250) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 134153572876356) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 1098979471933538360) (lf 10000343173)) (node (lf 12282290311) (lf 981870486713761808) (lf 12282290311) (lf 12282290311)) (node (lf 1062963875027697804) (lf 136347495432244) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712114419) (lf 13960208472) (lf 16712114419) (lf 16712114419))) (node (node (lf 112710479093899) (lf 100066497314832) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 83567179055128) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 9298140900131284402234) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 97865930522636) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 13423108142) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 927827290380156956) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 860264503768612872) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 108863060230186) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 13690757184) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 1135007169977434158) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930667) (lf 14966997074) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 15570960488) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 9003056046445689634876) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 13422198800) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813078204559) (lf 981897974504865844) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130791) (lf 1099008066416705644) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 107212584681496) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 981868287690702872) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765561280206010400794) (lf 1135024762163740736) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 114852675792886373586534460) (lf 882782498953134092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301641) (lf 13423108148) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311925) (lf 1134992876326256668) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798663) (lf 1099000913752653832) (lf 7986798663) (lf 7986798663)) (node (lf 3260681) (lf 127555295051826) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 13423108208) (lf 270363) (lf 270363)) (node (lf 128106595147973) (lf 138546787123246) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 1099000915765919782) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 134156257230956) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 9002857878166480322602) (lf 155655)) (node (lf 1826959) (lf 1135024766928781398) (lf 1826959) (lf 1826959)) (node (lf 120410416455883) (lf 1117010363385823278) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 1004418177973239864) (lf 7852679219) (lf 7852679219))) (node (node (lf 13490135177) (lf 3309941) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594852390) (lf 13422690320) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 963880283634581558) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 111059801817096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 1135014318682636312) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 112163609051160) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585337443753328672) (lf 1135026966287581274) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105591) (lf 127553281785876) (lf 2105591) (lf 2105591))) (node (node (lf 828746454143238280) (lf 109963377926198) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 1117002669220626460) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098148) (lf 945860935041040404) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375389) (lf 12617220156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3293523) (lf 8560136028093227171896) (lf 1597579)) (node (lf 319523) (lf 112160386777104) (lf 319523) (lf 319523)) (node (lf 130306155323595) (lf 109963645501492) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 6715317487938654404632) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587207) (lf 981886979388473402) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 936857583271591944) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 981874339434151964) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064422427) (lf 981868289167409176) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 1135043459230433400) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 108862791794726) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 981886984287633466) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 4295393326) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181262891) (lf 12616982588) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 127556637229126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 945870283574231100) (lf 13221666949)) (node (lf 1515687) (lf 102258474074128) (lf 1515687) (lf 1515687)) (node (lf 61028197556295) (lf 117661166649396) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 122609640079442) (lf 16712114405) (lf 16712114405))) (node (node (lf 13758472325) (lf 13423108112) (lf 13758472325) (lf 13758472325)) (node (lf 64325524299797) (lf 963853888912736280) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 13422690368) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 108861046964236) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 119857706909742) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 1116978477548290076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 14966390792) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 11409260586) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736230924) (lf 117658683621440) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118210990497927) (lf 963872580610506798) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639371844329750628) (lf 1826908) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506485) (lf 14093615186) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 1044943972181147718) (lf 13355901063)) (node (lf 15772115115) (lf 7516618768) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 1117010363385823284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 7453115184498247565320) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 89620398735384) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 819738699360550936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1135043453861691456) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719037) (lf 1062926485121859596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48929945329673) (lf 113254932701236) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091067) (lf 900822190524940316) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 1004403881369075724) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 107764488110136) (lf 3195149) (lf 3195149))) (node (node (lf 188431) (lf 138551887888451) (lf 188431) (lf 188431)) (node (lf 128106595147913) (lf 119860189937710) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 1004418177033715754) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 936852087726637094) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 828760193877082162) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1135026963804553306) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 1135026961187029038) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255332403) (lf 1044940129259290680) (lf 8255332403) (lf 8255332403))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 117661435084816) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 963882482657837110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 9127559176) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161436819) (lf 85766403686428) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 109961364242456) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 981897982155374670) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 936849887495389204) (lf 2056439) (lf 2056439))) (node (node (lf 1946378259) (lf 963877534855512118) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 981896879422521372) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 1044940126843371540) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 108864805060676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3178841) (lf 936859785516105784) (lf 1089541)) (node (lf 1400995) (lf 83570400100368) (lf 1400995) (lf 1400995)) (node (lf 130305886871693) (lf 1116994970222805044) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528306044981) (lf 1099000917913403462) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15944059559941) (lf 10939293742) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089971177395601554) (lf 7895909108658213191704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106488855) (lf 1117002671233892410) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255332443) (lf 1062963870396416008) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537345173) (lf 1134996726765027356) (lf 10537345173) (lf 10537345173)) (node (lf 67623924883483) (lf 1134990677303492632) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925315) (lf 1117010363386036310) (lf 1925315) (lf 1925315)) (node (lf 1056889) (lf 11140825126) (lf 1056889) (lf 1056889))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 1286173) (lf 1286173)) (node (lf 15369609413) (lf 117653515960366) (lf 15369609413) (lf 15369609413)) (node (lf 15906726059) (lf 14966882372) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 13556711498) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1062963873886076988) (lf 1543577607)) (node (lf 15637880999) (lf 117653515911184) (lf 15637880999) (lf 15637880999)) (node (lf 1504262753983447054) (lf 138551887888436) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8121147507) (lf 14966030424) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973579) (lf 119857706909712) (lf 1140973579) (lf 1140973579)) (node (lf 11363716797751741530132) (lf 1134990677302951960) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973401625) (lf 117661435084864) (lf 5973401625) (lf 5973401625)) (node (lf 70926889558125) (lf 9395961868) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 138549404860462) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 85766202359836) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 1004413776705437704) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 101167015591986) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 10939662400) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486173319) (lf 1135009369000722478) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104127639757) (lf 15839518828) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522871) (lf 15570108504) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 115462680313938) (lf 13745036271623)) (node (lf 1548459) (lf 109963377033232) (lf 1548459) (lf 1548459)) (node (lf 14027440332) (lf 1135026961187029044) (lf 14027440332) (lf 14027440332)) (node (lf 9150697582724241866934) (lf 8559919828922833928200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784712) (lf 112160386867224) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 819738702581776408) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331803290) (lf 136353133691000) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975676) (lf 91269397528596) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054144109948558278664) (lf 10939662388) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564735) (lf 9297996768450533867548) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1098983321835044876) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 115461069619256) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 119860459233370) (lf 1319063) (lf 1319063)) (node (lf 128107132035209) (lf 113263388508206) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407344877774) (lf 1099000916034355242) (lf 131407344877774) (lf 131407344877774)) (node (lf 3522881) (lf 936857585284857894) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 846774592655032370) (lf 1335429)) (node (lf 4362346521) (lf 138551552344176) (lf 4362346521) (lf 4362346521)) (node (lf 129206509461643) (lf 837769590141796404) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662547) (lf 105015977672764) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 63225475784723) (lf 138552156323856) (lf 63225475784723) (lf 63225475784723)) (node (lf 16443285653) (lf 9150512902146787754038) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283577) (lf 936839991085285384) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004465171) (lf 107212853215260) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308769138242404376) (lf 981896879154085912) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 942187) (lf 117661435297878) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 882786896999645204) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 1116999922186387510) (lf 3959644171) (lf 3959644171)) (node (lf 1728707) (lf 9150512887853136592924) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 12819152934) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 13154058308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1044949475108126776) (lf 1409392645)) (node (lf 56628540203047) (lf 85765396856848) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 113254932676660) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724918087124272316468) (lf 122609103241290) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1206980094371930122) (lf 89620398407696) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339638579221) (lf 9297861658262689251352) (lf 31339638579221) (lf 31339638579221)) (node (lf 12617969311018801217558) (lf 112162669199418) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599019) (lf 936830095748923404) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 4295344163) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 837755296490569756) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 122608700391487) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056833) (lf 97867943788586) (lf 1056833) (lf 1056833))) (node (node (lf 51129505521677) (lf 13422321728) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 138546787024942) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 14966931530) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 134153975529546) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 1044938474623008828) (lf 4765048839)) (node (lf 15637880969) (lf 138546786975760) (lf 15637880969) (lf 15637880969)) (node (lf 131405666967751) (lf 13691125812) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896951) (lf 134155384815704) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154239499) (lf 138551552344080) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796967) (lf 109961363750936) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 138552156323904) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 134149814779916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 10939269172) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 963856087936040988) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 105012488011784) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 111062620389426) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228692) (lf 138549404860480) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8486430125394151096454) (lf 117653516058670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 846767993639108646) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 15838576732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188963496369373188) (lf 3441009) (lf 129756331606104) (lf 1188963496369373188)) (node (lf 1548429) (lf 13690732560) (lf 1548429) (lf 1548429)) (node (lf 50033618214931) (lf 109963377115190) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440295481) (lf 936830095480487944) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 109961363849240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1117005970708299854) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 103364025614356) (lf 1056891) (lf 1056891))) (node (node (lf 101715094462613) (lf 136352529055796) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 85769423683612) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1004396185324437524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 129754720993336) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 1044949476249747592) (lf 136353133035566) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657386792662171752) (lf 122607492595762) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227973) (lf 945870282097836070) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 6936804527508742930474) (lf 286725)) (node (lf 1564823) (lf 1117010366271782998) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 1117005965339246638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986913395) (lf 1004411580903374904) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268778629) (lf 3178869) (lf 1099008065410072684) (lf 10268778629)) (node (lf 25841409253391) (lf 13691846672) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 1116992771199598646) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024345) (lf 103363220307976) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10403094675) (lf 1116982327987077144) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 83570400428056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 1135024767264325718) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 115458653700116) (lf 974959) (lf 974959))) (node (node (lf 6789122479188201341064) (lf 837769597188259894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788228421268288241696) (lf 963880281889751068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621357445551800420) (lf 1004413777510744084) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326229) (lf 13960183868) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3195219) (lf 7748479288848530505784) (lf 1597575)) (node (lf 10805813401) (lf 819738698689216528) (lf 10805813401) (lf 10805813401)) (node (lf 8634058123378647646346) (lf 1116992771199516724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 122608700555332) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 136347495825424) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134154513055892) (lf 109963645550650) (lf 134154513055892) (lf 134154513055892)) (node (lf 1121531563521933496) (lf 936849886690082824) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182836929063844724740) (lf 112160655564828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136351858475160) (lf 8043708241229526974488) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876163) (lf 1135026966556016730) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 101166210285606) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 112162669617210) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 9298275991627431346204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960491) (lf 14966734898) (lf 7449960491) (lf 7449960491)) (node (lf 3309863) (lf 13960265798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 9003074058645175894072) (lf 13221568645)) (node (lf 15503646887) (lf 85769423388688) (lf 15503646887) (lf 15503646887)) (node (lf 1062962225558880396) (lf 138546787123252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549875) (lf 14966980696) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472331) (lf 102265520603152) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286613) (lf 109961363701784) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 13691846720) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 101164465455116) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 13691543598) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109979) (lf 963856087935991836) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 860268901815189512) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 111062083518506) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 13691805760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 102258876825646) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930661) (lf 1564760) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326259) (lf 15839395948) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3260777) (lf 114362363347012) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 13690634256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297862) (lf 1117005965339246644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130775) (lf 76974940848136) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 819744752580083736) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 83570400329752) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374874) (lf 1135026961187029056) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245805) (lf 114358605250572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945346057) (lf 13422321716) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723839311901) (lf 819740898383806492) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 12818939916) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 129754318340146) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 136352864952440) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 13691846702) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211051) (lf 1004400584847409194) (lf 7584211051) (lf 7584211051)) (node (lf 3522875) (lf 936846590168416294) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3162443) (lf 114360618516522) (lf 286727)) (node (lf 8191210140627507527822) (lf 119857707090010) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 1135024762163740718) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896979) (lf 105015709204536) (lf 7986896979) (lf 7986896979))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 136352864600080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 109963377508406) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 13959757832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 89620667023388) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 927851484602286104) (lf 66524816023607) (lf 66524816023607)) (node (lf 193522637176864) (lf 136352864600176) (lf 193522637176864) (lf 193522637176864)) (node (lf 2105583) (lf 129752305074196) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 109963377139766) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 565315) (lf 1135017067730141212) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 1004418175557320724) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391773) (lf 127555966140476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3359063) (lf 8707709980683172020280) (lf 1335443)) (node (lf 352291) (lf 927825091356721168) (lf 352291) (lf 352291)) (node (lf 114912724082829) (lf 112162668757044) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528306159669) (lf 1004413780866187334) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 702645109048705048) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254355) (lf 102262098100282) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615731) (lf 945870280084570120) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876947) (lf 89620667564060) (lf 10268876947) (lf 10268876947)) (node (lf 67624059232299) (lf 9150566928849641881624) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 9150548944137946316878) (lf 1892547) (lf 1892547)) (node (lf 1056893) (lf 111061815083046) (lf 1056893) (lf 1056893))) (node (node (lf 14698111115) (lf 102265521045562) (lf 14698111115) (lf 14698111115)) (node (lf 112713432342661) (lf 13422198830) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960235) (lf 12819333180) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 129755660517446) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 114361826476092) (lf 882786900221427845)) (node (lf 1368201) (lf 4295344144) (lf 1368201) (lf 1368201)) (node (lf 43435743043599) (lf 119860189937716) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 122609640112210) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758603405) (lf 13691543568) (lf 13758603405) (lf 13758603405)) (node (lf 11363464596172608782356) (lf 981868287690653720) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1108007568553853078) (lf 136352864600128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 111060070252556) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 10939662382) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 1134992876326207516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 860288693024784392) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 127554758180906) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 117660831105088) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007083520135) (lf 981886979388424238) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441600868458) (lf 15570821224) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359031) (lf 127557442535506) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 114362766000202) (lf 13356032135)) (node (lf 15771984011) (lf 136347495333904) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 1135024762163740724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 7748263089678137262088) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 107212584779800) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 900819991233216536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868874) (lf 117661436018774) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139104664527037) (lf 1098955282677694476) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48932092846101) (lf 117660831105076) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100906021021) (lf 918836589034422300) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 122604942458892) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 108863999754296) (lf 3244301) (lf 3244301))) (node (node (lf 516111) (lf 138551888470140) (lf 516111) (lf 516111)) (node (lf 128107132035269) (lf 13422690350) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449731119) (lf 122606955724842) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 7748479278952925855782) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 828760194145517618) (lf 1106053)) (node (lf 4362346525) (lf 1135026965952036954) (lf 4362346525) (lf 4362346525)) (node (lf 129206375243915) (lf 136347495825454) (lf 129206375243915) (lf 129206375243915)) (node (lf 7718199347) (lf 1098983324787834936) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 30240126951443) (lf 119860458373136) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443400389) (lf 981896881167351862) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554793) (lf 127552476479496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 819744752848519196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 1117002668952191000) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 113263388786766) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 936852086518677524) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 112160655933468) (lf 1614019) (lf 1614019)) (node (lf 16712016101) (lf 1062972117538930708) (lf 16712016101) (lf 16712016101)) (node (lf 3408159) (lf 111063828348996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3277145) (lf 945870283305795640) (lf 872488965)) (node (lf 1466531) (lf 1116976278524854288) (lf 1466531) (lf 1466531)) (node (lf 130306155323589) (lf 1135009369000722484) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329300533) (lf 122609506795594) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9887580933094851559428) (lf 100066497421366) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376418857106) (lf 8043483061248158040088) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426915254295) (lf 1135017069743407162) (lf 65426915254295) (lf 65426915254295)) (node (lf 8255332411) (lf 1098992667415445512) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876933) (lf 10939170862) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 9298275989428408090648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 1135026961187209306) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 127554489745446) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 1135014320964337722) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 119852807651374) (lf 13758931077) (lf 13758931077)) (node (lf 16040943819) (lf 13289119814) (lf 16040943819) (lf 16040943819)) (node (lf 3440943) (lf 13556744266) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 1098992670905106492) (lf 2617319431)) (node (lf 1515657) (lf 119852807602192) (lf 1515657) (lf 1515657)) (node (lf 114912858300615) (lf 113263388508212) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147479) (lf 127556167467096) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 10939662352) (lf 1140973575) (lf 1140973575)) (node (lf 11363716799950764785684) (lf 819738698689445912) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526426882073) (lf 119860458373184) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 9395994636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 100066497314868) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 109961632186396) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 945860934235734024) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 103366038880306) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 13087146048) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023044231) (lf 13422297134) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484331) (lf 16376127604) (lf 16980484331) (lf 16980484331)) (node (lf 3178809) (lf 15838576728) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 1098993771758911570) (lf 13745036271621)) (node (lf 1400973) (lf 1116992771199516688) (lf 1400973) (lf 1400973)) (node (lf 14027440328) (lf 136347495825460) (lf 14027440328) (lf 14027440328)) (node (lf 2039929) (lf 9002641686692668473352) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971768328) (lf 112161126023192) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 9150404799263056248856) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 138552156946556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910140) (lf 93468420816916) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84628054252200188107210772) (lf 136347495333923) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 109961632284700) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1099000914021089292) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 12348751928) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 13691543664) (lf 1319055) (lf 1319055)) (node (lf 1044949476249747652) (lf 117661435084846) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856946281) (lf 1004410480989077554) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 891803991590617126) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 936857586090164274) (lf 1597573)) (node (lf 270361) (lf 1135043456478969976) (lf 270361) (lf 270361)) (node (lf 129207314768011) (lf 100059853537332) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662515) (lf 1004411581708681284) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 32439284424723) (lf 113257214492688) (lf 32439284424723) (lf 32439284424723)) (node (lf 16376283332) (lf 9150548930943806783542) (lf 16376283332) (lf 16376283332)) (node (lf 136905641238713) (lf 747672310840082440) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29139004497941) (lf 109962102800412) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 112160387498008) (lf 12416639129) (lf 12416639129)) (node (lf 106994141370981130044981282) (lf 1117010369023246422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 114359142121492) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 981870488190664732) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 14966636582) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 13154091076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 1098992670636671032) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 85766202163216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062963875027697860) (lf 117653516058676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13724936101522781798452) (lf 1062972121162809418) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1206980094170578948) (lf 89620666875920) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325255864371) (lf 83566373748760) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419557713788950) (lf 1117004870257147962) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599003) (lf 666609716570521612) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 10939269166) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393267) (lf 85766202310684) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 122609640030271) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 101166478721066) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 13423370304) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 100059853537326) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 1704127) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 14094565458) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 1098981670956761148) (lf 9597689991)) (node (lf 127555698213000) (lf 100059182432272) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912858267791) (lf 136353133035572) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798679) (lf 129757338239068) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301723147) (lf 89620398587928) (lf 5301723147) (lf 5301723147)) (node (lf 31339772698647) (lf 112160387006488) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 1117005965339246656) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 936849886958518284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 4496818228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860085) (lf 981870486713958428) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 122604674056200) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 13960101938) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228684) (lf 138551552344128) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486466154191170060422) (lf 119852807749678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 1004410480183771174) (lf 15906676941) (lf 15906676941)) (node (lf 3391803) (lf 16375513180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496839159812) (lf 3457393) (lf 134154378182744) (lf 1188963496839159812)) (node (lf 1941693) (lf 113254932676624) (lf 1941693) (lf 1941693)) (node (lf 63227757748243) (lf 112162400370742) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122665) (lf 91268592222216) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 112160387104792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1135020369217814606) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 107762072190996) (lf 1056887) (lf 1056887))) (node (node (lf 88520954912905) (lf 138546787024931) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 1116978477548437532) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 860285395295158292) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 134152767569976) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 113260637323342) (lf 1269903) (lf 1269903)) (node (lf 1044949476249731208) (lf 138552156323886) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657395039200723052) (lf 122607492628530) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260741) (lf 114360350081062) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p38556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34405180a101b2036c0048007000607bc3a287ab101e099c2048f4683df436c2a081ef0db2438a0f7c75b036a00d406880a121b608fc06c81eb03ce00dc01c81c70f1a1d74454855d0b4643fc0f785cb91361eaa2aec27d1e8107be00380030daa1a0c0f7885b0e9a1ebc1338f3f049a3c8a0f7c86d10c6150433c81ef0b96161c2ae90b483df19e433f854103de002400385f70b021c24304851ea2131d6c01d9109221f0a047d1510980763e643ad90db01b6002400185412212434621790b71f3e1684204880f0e8a21b4883803b21a144362a0910b8dae1742884c0db01b206d43ad803b006a002400180d1219a028c2d190ff21be3e5a883c6dd0ba11d6e86d80db007600dc01c80350012000475c8ecb1da20e5c3ad8edb086e15541dc83e3093a3b3476a8edd0ac20f043408543220b202c2c4875310d11d6e01b803b1d9600e475c90db01b61d6c2e490fd893a3b72875d0e5102117262a0803700763b2c7688009000643ac2158ecf1dae168420486d7101e204440987450e921d34431886d100e20a42e490fb21da160441550eb8a8200dc01d8ecb072e00d4004800107720f8c7668ed51dae15841e086810dae43f23adc03700763b2c2ab8edd0a42436c2a0823f1d823b4401c80db21d21d143ad86d921d620aa3adc1eb03ce071c88287930daa1d6c45950e9806e00ec76583970012000c402880f21f63b3403783e307ba115c8748ece8dab15040f788631056162436a86d10aba157c38451058d06093476351038d021b6c2a190fda1fa2012880c5a321c543fe00380030b46099a3edc7570fb543f63a2882b90c6221c878474f8e9e20aa87dc009000243e62b083c0a1eb1624432c74910c943c62c4851b0c71436e06c80db006a1d6487890f521b61f0287bc55121a943d63ac81b5007200d4003800321e6433c86a8f0504fa0a047c38fc70b46099c3d5874510da12747e18fc90dba151c2e850f38eb200d40048007000615442aa8fe11f8a168c21c826701a21ec405187531f72205c20450f1847e00ec79582511f4143963a48806847f06d406c80db007600e401a8009000e000411f90e50ac609043d087a30f4e1d143a4875310c6209c40583c121da433486b843901a2028477b82811ea2150424e8589087203440508f5321df1a047a550ed807600dc01c80350012001475c8ecb1da23b341cb83e321da0ee424c849d08563b4c76b8edd1d9e182c86550ed8a7e155c2c48edd21d71a0476a50e98b421022872c03b006a1d643e090cd21b7154486a90d784ee3d22866c2771e851f0613b8f4e8eb300ec01b8039006a00240028003218a3ae47658ed11db20e5c1f783b90932127421584371da63b5c76e8ecf1db6182c26f85a10812121c2d3c813111e20a2132c7a3113a1f0211fc0d903de079c0038003000208fc2b182410f421e8c3a2874910c61eb413385150b46169c2d585870b121ccc2ff887b10fe1d743ac88a9109e1c2433d8510847f036406d803b006a002400380030002099486d823f219e435c1cb90d505023f1c2d182670f5a1ec43a487530f46205c12085691f4e0f941dc84332199435e01d8007000600047cc90d105023e8c2d182670f5a1d243d182410ad23e541f48bd706c62eba867c03b0072001c00190cf21ae0a047f085a30db2151c872423f807600e400380030002149429490e70aa215347ac8eff1f4604242d182670f5a1d243d1823f05b60ad2873c53f007600e40038003219e435c1408fe10b461b64872c2670f561d14871c86d0ba1438613390df881243243d850db807600dc01c80350012000c8628eb91d963b4476c839707de0ee424e842b086e3b5c76e8ecf1db6151c36b85ad081243662e890d3901e226c43650cb89be121a3e1c89d0f45099606c80db007600d40048007000600043e182410f461e9c3a487530f5a2044405826507820cac86590cf21a2154486a827d1f0d1f0e01d8039006a001c00280030002146428d856904ce1eb43d787b10e921d343a987a30f86205c11f82dd2196434c19582a50586435c86c90db21aa3c1486ec49d1f9143561cb83ef21a9436e12c8f6ca1b3153c2a88fa4a1af3e84786849d1fc5434e86990cea1ab10e41dc50d384fa09647b550d184fa3e02867c27d1f1d432e01d8037006a002400190c51d963b4476c8ecd21960e5c1f485a3077210ac2048ecea19b102485b50cba18a3b2c7688ed91d9a3b6c1cb83e9086e0ee2864c753102d431e3d1889d0f59431676585511db1430e44d87a0a1831e8444d87d6a17f1f0c85ec88f0f5d42ee2b18588a17300240028484a16f3ecc21c8f96a16b07bc36a86d10e1142ce42790b191021de2857c15702b600ca856c15902aa00ca855c14f029a00ca854c6bf034e13ca643c0d901e90e261bb838895ef042415a4aed95ee321c18b830b15d9321e57b8c8706122c2257bc315060e0c4c57b50a787be11c41f050a58212187c15a50a383ea07f40ef50a19642135468f509f8346069c213509983ee07fc0ef5097846614b4155824aa12b425484c9096a13b3dcc7c382bb1ebd426684c8f92a1371c4c385826b06a1425684a82c905763da284cc2bf1ead425e7b590959efe0b0c7aa509380d6083a848c7110e1606c4279508f863e05440c643a3871e0e8a846d08d211e00dc75c508f9cf2423601c803d1ccd) (ReplayFast.packedGroup 6 0xe3c0e0880f113a44f640187878fd21e1a3d7c52b0a5a1b323bcc2230e7217b41be80d90652212442788ab11021e543da88a90ef221fc89d829101e603d42ff860104c2158c02b8095006e168c2a082690f621ebc423888f0ea2216c3d280150a3e090c0a3865d03e21c240c986ad06a144ee2f6837d01b20a3a89cc731070d44de39c850ea127033c061909300ce00ca89ac38f074b15241d25133a2261cfc39351318732141c28283e0a25f05b409347bf91361efa0c8cfa30a8e3e920c6c18d03ea0642896c11509290bb61bd82eca25700ec1d2807922531aac3fd50e786ee439a893c03b07490ab601990ad055a0bfa892c0a30845448e0d381a3084544863f5911f91561ed288ec84b2237228c3c751198e7217ac22a91178c02443440d51138d7a1aec29e510f8b6e17d2882c0a30849440e0518426a1ff1b0c24784f2a1e70dc437c50ef844a439c876c50f21d31fcc428c85310a1439e112838aa1c71ae40cf8336a1c3140c1bf86cb0e4d435e02683b8a1ab192c37a41e38c52045415a41e183c207cc0f150cf8a3e433c2e8489d858a03f409447618ad201741e146ab913a1d82353c6ab0e1a1a9a868d0db0ff10e861c783a0a19f21b444d885687530e3c1d450cd844e062a865d0c310d942de1d285d11f5f1ff4438c88f10e11eae36c863e8e8b09a43d587450ff20ea244bc67302ba0bfa414c09f0042006404e808f102f05fc0bd820e901f152c02083a8900f189c36582b6900b19cc0ae84cc8f8308640f8850d0f2a22ac424478390f21e0a3d4c1f11076228c3cb47a3817e1e86407889b0ed51d7634b869b0e4d1d4e02583b88e9b1e2c42988968c131afc27945d3873618222e7c5d30a2a173a3a4c1ef041e05f409d46fb8b421742304c5bf015a10922e4c6c90699157629e85f50c361c9a29fc007000a43b20f7c107020a083a004c0d3006a036c06c81ef001217243a683970eba14fc1dc8281006a1d4c01c8fc71e1e0f8c24e827d0c123ebc7f28fdd0e923e4229fc0350ea61d741cb80390a7e15542ab8fc71baa3c3c6e98fe50c121a0437d8f392126205c2ae8fae8ea70a043a9475989be2cc23a9c7531f8e43547f047538aa215547f0474d8b9200ec8874749a20643ea37dc563216a19e62c486790f41172601d8037007200d43ac8eb91d963b4476d8397086e15541dc849d07c63b7476a8ecd0a861a042aec561220a43ea004c1ef01b201dc06d80d3007200d400480050b921bec3a983970aba3c1421c87a904ee030c77b90ff0f5a1ebc3a4874d0f46201c41490b521f63bd4780823300de0f8c2bd803307720f7c2ab848d09563c44783860b09091ea601c82771dee205c87f90cb1e01157637d8753072e00ec01a8009000615742198439216e37046df85a1081220443a487a3100e42d487d8f311f4e08cc03787c1039e074c06287a88f830eac5a0455d872e00d42ae87c11b8236fc86b909321fe438479847c1893a0e5c3e083e3026a2b1a3e0c27703ae00d43e090fb21d2201c86687490f5a43fc6d18da121251f062a08fb11f523d147c1868121fe1b642e5882a8abb00d406880a10146157440290d704fa43fc7c387ab0e8a1f047e048058a82205c867856121f6201440387450e92218c3d6858921fe43ba867cfa91e8a09f487f8f830f56226c3e050cd9e463cb487f90cba1c643ea40bc3e316811d4e2a0803b0012000c7cc90d1007600e477f8db31b6a00d40048003219a168c87f87ad0f621d243a987a3100e205c85a90fb1e563e541cc909301a2028c2048f968f83150436c868110551bee01c803522261bec78290f71e191bee88980350df6439c87987c121aa432a3e0d0cf0f8143ce1cb80350aa21f046e88dcf1e6e43cc849c1cf03a6030c10781052125439e01a839721d2439c1dc91171f8a0f947d35117a1aa0f8c7d650e78aa2439c3e046fb807600240018433087242dc7e28fc30b42102440888130e921d343d188290df6432e1288f308df7002400380050002090428d849921963efa37cc6f90e161bea889c03b1f323e8488b9112a12708cc0688033039e424a88bc03b00723bfc039803521d23e541cc83e904b225145a08ac703a6030c88ad0ab031d444e1288f2aa127074c84950fd80da00ca852c237214943b630682a28f53083c082803288d7141c23547578eae1ea2874c009000e00042b482410782209e3d3880b908e202a2e4c0d901b600ec01b80391d723b2c4138ec121fa00dc3ac8ed10b9214842a0803721d21d1476a868110561b5c76b48278eb2158c85a87a10f461e9c3a287490ea6218c413880b21f643b2888c7090c0222a4886c8ab10f5442644d880ea1c743943d650e1a18e42d286dc745100942d600380010ac609023adc8050cf3226c43141ef81b2036c01a8009000e000c0da875b221207bc3ae80d10142028c33c86d50b5a43823aec43d08723f1a36ac2811f7519e61408f508c130a047eb41efa2121d6c01c81ef08723c1486e81ef00761d6c8848433216e1684001800901b61024407874510da10e47e1910d21b507be88483970eb6436c0da80d901b600e401a80d10142028c0f7855d1e0a3bdc78890ff0aae1eb41dc874907c6201c87d8f008abb08fc0048003093a3d4c7de90df21fd07be3ad81b5006a034405080a303de08fe2d185a11e8d07be3ad81b5006a)) (q (ReplayFast.packedGroup 6 0x47962ed864f0de1478e8d7911d0395478642887baa3bf1cf48768388a3bb036c22951db84fe09f422451d9a16203d28ebc87f0c01465e8cb83a0a3ab1fd444251d3a39e14423c5c78b0fe5474628791cf90a2220a8e6c81b0eed472e2f78290a39344bc30051c78e9e1ffa8e2c6b109cd470e00880bea38308140c751bf8dc646f6445884aa37746bc8dcd0b301e946de06d8c66a36b1ecc3cf51b3806604bc0c55199828a05da8b9c1a718e545963aa8848a2c7017c030820ea2ab1d443ce513f83e2218289cc0f30bfe44be3be8884a257152c8cc5127844e468a885c0c5006543e61e284cea1e30574339880509160c0c08a82b6a1df045431482b68ef30dfc3bc50938092424a86fc39b22e50ab61c082aca16f0e3c85b50d58a8643c2853c22d22c522ce1c7912a9057150c41548b1807244ba457c547221522b61bb90ee915700ec8aa48a38136437a450c37d22c922761bb913891370e3c8934895808244fa447c39121f12206020889c90a71cfc86a438b86ee0e2a147c37d051d09a6117826884cf08bc13348478442321a1dfc391077d0f0e1c883c285df0dec1774243845a090a120c22d04810a461be829085170df4145440987261022175c37b05d50a361be828c854f08c415342a584620a921c3c377070d0e161bb838487070ddc1c1483d8732429a3fbc041074512161ca848487830e441e04481872a1202241c39509051e663fb87988feb1fdc3fa47e78fee1f9a3eac7f70fa91ef63fb87bc8efb1fdc3be41f190a607c23c8c8530f21208642988208fd3214c41e477b90a61dea3c5c8530f1500563f480148eeb1fa43ba47698fd21da23e3c7e90f8d1d4642387509087211c4214773908e1dca416c847105921fe440887e903f220440f47b991021ee23e5c8950f9520c644a88309117228c450483b914620ea3efc8a30fbd2176455885c8eab22ac3aa4839915620e2417c8ab105d206e455881a8fbb22ac3ee47cf91561f3a43cc879111520de43c88369027223c409476f911e1dba42bc89b10ad1d0e44d8742904b226c412470991661c22454c8ad0e112186458870890bf22bc384485d91521c2228fc85d0a3d216e42d851e90b3216428f485790ae147a3cfc8610a3d1e7642f851e83e31e740f8479b8f3607c23ccc79f03e11e563cc81f08eab1e540f840158eaa00523a8c75100291d2e3a580148e8f1d1c00a47438e8600523c7c2190a1e212c451878f032e072445086b30dc2212445587dd058a0cda8d8c429084e115c224433786f20cda19cc3790671101e1c9840688170e4c2054487872a121a8c8c503232146261129188a3030dfc8c046098a0618228a7c505229d45c611a9170a2d70dfc8b551af844644da8d6c73d21cd451e2d69146a2470e6c891512587364492896c6292259440e1cd9102901f0e3c4074807846e201a871c37921c544161cd91048ec30e443b050d7872e435a3a9c3970ea543fe28190fe8b930dfc2e4446f8a0e11ba1dcc397077113be28184ee88530e6c21444238736108a210c39b08412bde11b8af688d3141c23444678a0e119a236c50708d90bf61c082fc86030e04180430387020c0a1a9c37f06a50d361bf834c86970dfc1a5424b8466092a158c23705610ad611b82b4892b0e7424a43df87320f7a268c50509a1133e28284ce899b141426642fb87020bea17fc38105fd0ae611b82b8856708dc15942b7846e0ada139c23504e50f861cc83e087bb0e641ee43d987320f621edc39907b510961cd8424884f0e6c21344c98a0a1322265c505099513de28184f689e7140c27944f18a0613c227ac50309e9427e1cd909ea31b0e648c6518b8646462a402c5051009078e11b81e2912f0e0444b50f7809643da8d5c54f0ca146a60bb91a7909a1e2644a8788a34b12647ba51a3826a06223cbc79703e1468602083a8a33f44f41d4519d8a5a1942419c85310651f4644a87d0a33706940ec51998c7a0ea48cbc8011119465607e83a6a3271e144465191835e18228c7c06300de0fea8c6c06f0af60f828c5c3810cd2054417f51898e7a143284dc1ad2135461e0a99174a30b065c0e45183843221540e487938fee1e4a8c0c6c1069945fe1c0815105f545f64268893912a224a8bdc7bf0ff145e638687150de10e9e1c78041024e44f41d351778346030c0ec51758a0a19bc1e584cea2e70fec1ff845707c145c61cd85bf0a790d3e1bf834ea2df07cc0fe81868f671fa43d94579a2da089c0fe81dc8aeb15e42ba8726854708c4151516d844e061a8b5c6c1069d32fe66d8b9906b232fa8b4c5a3045e433a8b3c56100b2162403e910d90d21d9e42387668f6b44343da516581b20a428b1c5670c220b9c28f82430eae21821a8c37f06a145861bf86c106a1457e39586330dc145762a2858889b712b426d515b845e0254134515987fe0fec22e83e0a2af0ffc85383faa2ab15141d34c278b961daa56bcaed15ae455460f8319184d4556186831118892b5e5768ae915ae0c3c56d51538e2a1c2c3544d239a4613e469551518e5a1b828a7c153099945361bf861b0c3e0d4a86fc3930b5a437c8a343a5807e0e928a5c1f303fa06228a4c37f0c36187c1a65147845e026c13451458c3a12823a2c5490b460e3c1178095007e1d12400c8471001450e0f981fd031d1e164238784a283154c3778650a27f) (q (ReplayFast.packedGroup 6 0x4a1e94380f2a59f1224266516589aa05148b28510a58f4b1c0d582b0a59b154c32852cb80ae090a963c1e3258e0aca964c11f0426072294dd29b03914b1e31384f2a58b011404752c382aa0bea960c453103f207c42752bf85f619b415b52bd834204c40ed52bb852a438a95cc295066d4abe0a592aea56f042415852b582ba133a959c153099d4ac68de86e0a55f0de433082950fab0bb43ea8708a42b1cbc90a52a9a552122438a84f2a55b0e741cd84f0a21707f40a7814d2402032c88552ab8cc20bb2954c48909e2133420a90aea54f10540d784f4a36746cc0c7818d026e42aa8d9c081010e42ac8d9529f804604ea929c40d253d2076330925310394a960a58661227d4a8e03980f4a543473407a529f8e161c3c94ec4f503fe11aa94dc7910fc94a6602b856322a91e3e27f878ea52f054c87c529586f21f743aa8337027a4a4e14982fea52307fc27a526b90ca216292dc45508a61584935840aa12306c492d9090a51f1224402528d83360cda945c0bb24e71dd4401526184d2015c3a887b0a46f204c3a552038b1246de43287faa1971c6c37b4c7b8d9209b41a84c7786fe49ca639c6bf240512c63f481990d6207c425884e698db05440c54c5f893a1be2622c49b09e530d6135928a897b13540a28511097a2ba6418884c92ef25dc57480cf18bd2eee11381de95d325dc5748bbb18be48dc2f081e10df21274224483b9076212a5ddcc7b18da25de4bb8c7696c70e24537c1cb12f31e443f94977a4c225dc13b897892fb036c0794979988a1cec0588c7b06ee29bc5b18215246e25f44bc8bbb01b2497c93185ed24561ddc858877b06b2447c3f88883186a44ec450838b0c0245842d18239060a15fc2a08563032606a40d6825f008600cc3aa805105be1744865824292ef317c9308c7b16c617844bb8c7692f7228c274497797763114537821515d248dc4bd8977251a0d6461a8779235e13ec8db81c3038a1be4639909109363af2946cae9246e3b848ef81c10df2112424e8f16a4c331145b1926101624a3463b526194de085490987f30ef64982946c73106ce2ba491b8ee118be41440e08f17251a488c5dd528da0a2170c36b8449093a415a89cc5eb01b644e2417c82f10921442945c2a900654a260d081a300654a1e858879aa50b21ec2ff5283834a4582940c22724f704d40c55173834204c40ee4c53893a111a574d17318ee29bc6298bbb188a317c06c8c7b0e72088c0da9237019e1784851927b0a222ba489d927f84c20a1293ec70d0e2a1bda93dc5ed1092213c88f90b110fe44ec92f88470bfe180404a85a3006e150405f85d110ef1dd443b527984e60a128b9cc5f18a6033c636cc770e7229bc111923712f625dc5dd8c4522e631b428888550ef21fd461a835b23d145ce111923712f625dc8d791df0ef245ca93bc66b0e4d49d62f78452a4e71b141a786238c461c9a938c5ef051d49be8d88446a4db1fcc4288510a4d743243ce5269807e02fa933c6c906a145ce1ad8c3495d31eec88f877b0fd603d48d68073060a05cc5748227031d31b691b90a322e613e40f9822718e62ba426a8c6d24cb12242798715099945ce91b84f922e6077a931c0d90bda44e2909c3672425314e6298c5ea4c303cc06c8bbaa4bf03640794c5398a62d8a633c4ff0e5e143a629ca6f188a085491b897b12ee31dc92e8c7b18a60d646338c34a4bb0d9c91a51b7a46e13ec37b86bf18e5319e5dd80d90ef246bc0e284fb01e631cc3bb81b1223e4584130913a98a729bc63b873d042a47c43f987f1104221fc6338c53016211c48db525b83c60d3a92cc3890dc6495e44587ec825b04cc0968032a4ab0eac1ff51b7a36e489a929c8310981492605f858910ca1db291bd23706e24922928c1350319493e35f924d834e480a924d24918bd492e11291dea3a7474c2ff524998f631dc39c923706aa29bc1118c4523be13e48f88c730fe61fc40d390ff10a2208443f8511019e319c9008ae909aa314c63683ab091211248a0849e98cf29bc63b873918a60eac2388c670bd6036c22985ff0802170c22352478912453a8d3c511234e05e2065c0cb0272076a8dfc739237e46ba91bcc77246e29ba91cc40108a548de5b1873904320d5462291f30fe6214428892370d9e2d8c1aa836d186a48e45dd52458d7e4832921d0b30a21490688f8776a47f08140c3523da15a0c0291dc0e508a948e68f987f110fe1fac88f87f30ef61cec0cb821706ee03642f6828f0522488c91588470eaa180413180b500ae059c2a085d100fa1da443b523798f62d8c6228355246b085c27f91dea4671b2c27b52318cc2052c260522f82a20bfa916c40123bb17ac8ee522b81b2489a914c04901a1489e1c491eb01e5489636281a9055e0d4a911c5ed23e648868ea85fe8f2f446c3cb47938f26229a90fc3ab093d48760fb82050311486e0a88300a4330f1c29e5217881a13c290ad1bf0a1d484e3988388a423069c27a520f881a483624484eea41717ac22952098af60f7a903c3ab23b548160cc84fd0d6213a2901c40d09e9478e10c91e2a403089c09a81daa3ff104405751fd910618028fdc40d23f306c436584f4a3ef0f1423686038e3a133a2fec6030e0217f28fac2190a1d47ce10b91f18e760e228f7c3ab089147b607a91eb8ef61fca8f4c73d0711479e0588401088d) (ReplayFast.packedGroup 6 0x36a49afc6891b8d4d766e78dd726ba25dc3408dc6a6bb1c4c390824d0d454bc602c807c9aa714cc3284d4f9b66351c72b83811b6e36946a98da904a6352c01d805925e2375c30682c5058635e46d78d4f0d9e0ea440187ff0ed221e403e86392697058499c4d4f86fe0dcc0da81d704f6359c6a78da0a5e3351c6d28d531b5235646bc82c104fe36ba935c49b1b8535666e38e571b6e094c6a580590076373c2b083a90ff2126c86d8dc3095a0f0a6a9c37f057e0af415d8dd71af236bc3778373036a075c13d8d671b4200fc6a7c3a924e64cf230ac6151b4a351e1bf8381111f0acc158852d0046092a30ac6151b9d028605082729067025405d46158c2a093c6a546159cae36dc1ba8db31ba620cc30a8dba906700ec2b08059072208c42d083a90ff2200c3fd90db10ae1da444746158076158402c839104620dd46a28da10b46351c434879d0b0e162430b86150c221ccc2fb886110660ea43fc880321b61da41e184bf00f9351e400889a9a8b0dfc55ac5bf015a09ca447c865111e0f0c30b86150c2201f42c385890bd612fc399883310c1095612a83b11b3a09542a88557156a371a64fd26b0b112ad672b87130e421a8410384cf19de134c67a42559b3a395c103872104aa35642679193193e435c3a983b9008e354c6a38ab51a89327e8c98d9d1a9e023464f4d4f9b3a464c3908e57040e356426782551a9e396e33b8d619cb64bc458d4d4f8e42395c10384cf0e26353c12986a92141353e1268d610e260e0439086a91a9e1a246b1519384a236726acc2551ab23672722c785025135762d684089ab3093c6ac42559b3a09546ae8dc69ac72c8464acc95193135760398d631c8a0fbc64f87130e42357424e86a11cb535766ae8d95807235e26aece571ac639141f78db7095a464c6ae8d94a32705b46e78d571bae125c6e14e45a1ae371c0fc8073040e062426a8b0c9ac701cc103871303f20e043908d6321ae0ee40c48017049615c412686a91cb639126b1c0731ac5396e25584d32141366629584249b1339240e08d889aff137c5ca4c95861a0c4466d425580e6367472b820703f20e0439084cf19aa32546bf857104aa092c0c7801716360ee4186859b1c1e136468f4d7f8e42367472b8207099e0e0464a8cd500e6327c58d8d7f061a09347074d7f9b3a01cc64f8d7f0e42367472b8207099e2c6c1bf87130702136468f86a10c8a0aca6bfc7211b3a395c10384cf163605b43908d9d1cae081c2678b1b070232541bf8cb90e26136468f86a1093a316414a8d7e916303f41628d99232622c26ccc543058a396a6c6c3c31b031214661c74f1011327e3908e57040e133c1bf81f90702062424e8499256e36dc38987210d42371c1bf83811b9e375c6e18da50d0212b44bb8cc3052a327a6b1ce5704a20ff2551caa309aa28da6aecd5d02e609346c04d5d80b2158403e875f21b60f0c2568d8d092e36646abc5430d02459a55acab502de09346a74ab5816235746b08d5903f2081c0c4871304021c8455a8d57092e076c6b186a126952ad60fc8201095a076c55a535b81ca07c29a5c6811575398e513830f145135760e08d5c9cb718349a54e578702385e2bd806f0495385670a8e171cb61a0c72b4e178d121a147314e159c1e38543408e16a6b316cc88152e9812e4ba405f5357804203429aac97903914d4e0b9807ca6a301941ef534f813616b4205534d812e02fa9a5c6810c794d261bf8381022a18a415c53478b66178a9a2c3f32687011c1dc443d887a0ee29a0c61f05654cfe1ac8c36a67b025405f533b8b46456a5a9cb5516a60d6c5b253398cee0c9a99bc561266b01641e153338ac24572998c80107514cbe2b783dea65b185c0818484a6572b9427c8aeaa6531c4c39086a8a64f308456e830d18714c9638987210d494c8e2f685fe897f135c25f532186ca22721bcc3790d66217298fd31f18720d6c616531f86be0d94653531d86b6052c3308295060e0bb444e87cf0fd54c6e39d92278442489a98cc7f50e11188e3138622a62f0c54319903ea62b155c3a9527581ca49d2989c74f0a3d4c460a98188a56313e4358872f0432319c1b492b0a583088c06d92c10a214c3e02b803b00fa44a41d150fd841e043c87e530d83621b2c279530b8e7e192c3525309a3d60e2a983c197260b1acc19b530386da4582980c72f09f2143a4bec22312f922a6330814b05dd12fe0a28657097d1f7e3ef88a8a37b46f437252ff89f2349275fc1c3038a3afa97ec15d09a14bee27c8abca42b1ac490a4179843e05e297cd2f71a0a136458852f789a6135458b52f58cae1a3a979c1a103b14bc626c90a0821f044c087820ea5df134c55a52ed89121322975cb2309fe2aca8d3c735043e13648d352e989fa102a973c21d06ca1cc41898386a5cb0dfc0d2820ea5c706941a850e3834e104c27a483f8d621cf40cf84e9107e20e43fa87e7113e0e1487182bf0dc1468e113910b23454af606592bd00654b860d191ff81ce47fa955c14b25554b7e0ea81eea5bb4adc84a5203a4060ea2941c36f250547a611291e8a5b706948b552d9860e29da96bc22122761cec88f87eb071548661d586bf081a31cc8f284ef087e07fc24785d5243211a2942c85d25094b5685980f2a2731ce41119138a5a7052c33081f10fa60bb2968c12f026e00ca848c70b2121)))) (q (q (ReplayFast.packedGroup 6 0x442401f8dd10a8235146de4e3f8162111c6e887110a0a1c7c2818e3f1cbe39647288e2b09be151401f8d1b0752135426987f9163a349441286a9064613748528e00a7af071405f53d590061dd405f53d3a67a49cc89a53d18a06141c2179124a79f01742b483c0a79b136469753cb89be2e229e4c145043e135439791a90a191e8e3d1840aa78b141428393c4a78f2d6427d8c5aa78b01941f383daa7870fc49a153c18a6612523b8c7710f06048a6a3cd4710054efe2818507277b02b42df8428a77704249dcc61f056d038e28393b881bf037c0718742a773134c59453b78a064caa598c5050a064e6255bcab709f613fc59853b58a0e11d2938c0e524e1348628285031a3613e469053b386020aca9d8c24f06014ebe10c93ada74a143a89ed13d02454eae39d85eb04424ea68eb838aa74f1ce48d793a5a39e18023a5c76f0e951f7e35c87df25754e8e39d8384a3af475c3f853a1844a1cf435884f906ca4c849cfd2570dc14e760858494a73721e44335399873a44b29cbc5030a0e4e562d98420a72701941ed46e58e5e1b929c8c6cb03620d4292cc7310d6249629acc54926b148260379208a5f745f43474ab7a5f62ada9c7c31f06014e368db8586a71715146414aa389b22a8a9c4c05d04814e1e74182c51cf14e16194933aa7071474243482d8ade0f723e2c82d0f894e0635f84eea6ff16cc212537d8b7e109a9bdc6cf16c502ee04b80baa6f3025c93552fd8ac201641e0526b8b4210228bdc563259543662b085889b430bc415a4d478f0e049a662c67325f932b6291852108ae0f74010842496e30f641f0806507fd2d8e04b85a121b2102244cc26b035a0d2a439c73d0a1d203e141868e8f57085c5b144dd8206185c243437582da01f2141c7f5113102863d58da51b66359c1418da9101e02846bc8daf058203f46d9838f04aa0dfc1c083751b420cac5d58c1d047a096412b935d1b9e352c45583a70ff6058443283270cee16221bacdaf058203f48bd40a18f5636cc6b38283101e36bc6d48da50e361c4c1c0837509ba0d7c195829506ae368464480a10ded13766d782c31bae1c6c1bf87130402126c6e184f31b9621cc09a8d47198a1bdc26e8cad06c62dc26a3c37f06ca0da45b54cc5998a13ec5ba48739b6609541c083270cee1a7c9ae8dcf0ac61e7e6a3915c86eb1eac6d283750c1a185c9358dd686eb203c6d787ab1b4a36cc6b382831b5209dc6d0832b04b24d741c7825506fe2eac1c08c1d05ca08f41438c2b1ace08b41ba82811ba629842d18221250e04043cf47c790f221ca3cfc2a50f8e1e7a9b9c8990fea0e2a9b6c737071545ee0508dd30a924dca26ec4dd086a372c26f8dba901f09f46b342839b4a095416e8d6722f615246e9880f05054cc626f8486850702846d0933106560a0c6d7533186fe0e0460e517b9b4a4de46b3917b101f0aec407517b9af20c14389872122f6040c6e1849b1bae371c352868512ed45ee6bc825505ba4cc412a82dd26da45ec9bd8dd6a2f7126c6e18617054645ec1d0537b84aa0b74306853f0f7e221c31e868304b6373a998d37b1b86185c15193310f894dee12a82dd0936375c30682a30f7e221c31e86851b8d4de66d280fd00820af49bc919f024d4de60b78dc68f574de43d58d66a6e701041d488030f0e4dca722c7430efd203e13e8dae8f574d246d9837f07020ac495b82b301f200a46bc85330c3e09cc6eb8da10f560a0c4078dcb0dae374a407c2831ba6168c40788750ba130de1f4859c8f57375c6e18db31af236bc61b87ab0502374a61bc71b0e260a0437947ab80820dfc16686d90f5630dc623888d06b239129bcd3790a9636ca9bcc37f07024d046eb53738252070c6e5480f9002203a9b8c52d0a4a16729acc3a91f5e17328e3d1c709094cce2a6859c8f57182c3d552e98d0618f28c9c01b0046023a2dac01b0052034221ac43526b102861bf85b5014135664388d589caf168c4574d9d812e137c2054d59881602fc27e86fa9a8b1bec2d092e899071a242c442559b3a093c12a8c831a9600dc6b342559ab2320c12a936d1a89320e641933304aa35169b88db299074dcc6b38dd304aa4ccc6d991931b9e367472b8db71a8a36842d18dbf085636ec100871b09ea372c04a822f0a8215841c0824f049a352c6d4805926f21d7c3b5886310da4bc499e85890df60c6418884fd19054de61c890db10ae1d0c1e1860508fe03e425584951b8535168c98dcf0a8235146dd80971b9609d46d781c50dba4dde05f937590ee1bea9b9d33304aa36cc21b8dbea6e310e46df536fa1d610229afc7b10ee64cf2999d1931b9e15146ce8e5707521fec432824d1b6e36a49af933284ab36741288254a6db00ec6a5536b98fa0c4466753698a6609ca9b3c0fd01fe4d966d293491b854d8e01d83a9225201ea9b0c80b0f3946d62d691b5228d185601d88030ff61da4432807d0622457212ac2550c2a4d766e785451b65185612a86151b391e563e88794a32b14ac2f14d59849e36723a6c74d02ed353e99187b51141351e43488010741185630a8d4f0e261c849ae8d47232a1aa46d9820703f2094c6ac8188a32b18546a78db326ba395c8ca82531ab2352c6bc8dc707f605b456e51958c2a353c9ae93291a8f0e046a38ad7064e36a26a3cd4f12ee36cc6e78d471b4a05848ca8d791ab2) (q (ReplayFast.packedGroup 6 0x13921d3c11903f608240c485031626141458880410752200c3c3862d0c3a125472a80f925ee0e9c091864b25622c626ffc1190a0a140c27d84a10246187407c84949beb187c3284df39ad207046e64df189be14026f3cdcd038636c26f2c4df270636725c2cb9107562e126f1d313090937866c293d107ed1e0635587809bb714142838e07231a376a6efd0c30ebd366e28285072725365e3b4880c95c7134c26c8ae29a6714142818689095a34ca6c9c013050235a221ec555009610f26c7c5030a0e363605184289b0b140c2838433224932860bb878b070d2e966508ba48027004c6c29397085a37026c2cd7b1baa004c9df8dd11b4637346c28db5093237146e48d8d093a37626c6c5410d02182c72b87c71a8936166a18dd9007e168c04a8541216e0ea43a287f910060ca44128775277602fc6d384fd09ba360e24d8dc49ab305cc9874d51a36e45726a2c6d70c71350e1c78e571f5e0e9269ec03722cd34de014813a9067200c3ba8832994313ec69b4b2f821204ea33fd1b7075116a69ea83a8889f12b468242418ac6015c12040e3844a1cf41c590e92311004e05881fb040635140098d9303b612a46cd8dd10e221c7c6c886a10d02038c0de83ab0d0d06f627d8b8c81c7140c0de40139a8a3564071844f00261264388871f0d4216a4282867f08fa0eac85081350d0f13ec5cc467f8a0634941d5847c8b53140c72684df037b34941d58d0a802735646a280e3089e12646e885050a06169434385430d0219fc72684df0c16004c0de8d1b0a22140c0de8305109a21543c487f50b52466458e45a98a0606f41828135172a07141c38cd6837b06f410f8b95026a2c72009cdd1165e16a42b18012965f1584009c0131c8e168421b8e588d0f397472984df0a0a140c2698d010756346a2d2c5a50d061a0470845a59cba1a2470c444f9ba239042d2844f0d0238ea2d2c7110e3e1a82227ce3b093238e471b844f08fb14142818d0b1a0a4bdc27d81351719113e28283e31c5e12b46c2444d88fa0ef43a1401389be0e4c6ce881521921d3c3ce8013090d09ee87a888881c735646a28dd10e221c7c350827b1c4238b47138681089e11346ef80e31bbe389c10485050e3e140c6998a13093e13548968b2f1bee0c0c0c18ca105ba3812071c563045a1a042a1839309be38946c380e30c0a327a226ce2d1c4e1a042a183931a7a14142818507231a387c2b0844d0b4a137c712839d225a361c6fb80e30c0a08c464f45a58a0a140c69984d5011a2cba226c5050a06141c226444f9ba238b47138681012e0e4c69e871f0e221a8428285030a0e354401b85a51bbe463470f83fb089b33f46858d05089e1134285850909c6138425a84b3227d16967138e2d0d02150c2828503045a158c02b858910c6219c861874310f245ec24f839d225a361c6fb8605052e18f213dcd451ab237442d2827b0d02372213dcd8b04f516a628285071bc2463471845a59ba216942b18561173916966e88e5d007e15141d487f9221239046c187fb10ca200c3b490db071e09ec343867b0d12386424f8d870a5a16942d48de509b2094c9788d648b53134c3b045a59a86430c6e885050a0e2e7471a822d10ae16b42d285a90e121ef45b883d922620fac0288d650b0e01ec89d82409b17158c2b08d2f8a0a141c6cf918d1b712e7628285071bca463471a427b807e15141c785050a0609ec72083a90ff244246c1849f073a44b4701823110ae16842d68e6504f237d2071c5050a0e100c69784fb09aa2e7409a80e29b0f1414281939c9b071414281851d0c0a36749ce8e5284f700fc2a283a90ff21ffc43c849f0a8a1414281839d225a042c24a86050c721b5c36d8545071e36f46ea8da71b6208c442b85ad04f6368a6accd451ba239842a18d591b06361c71483a90ff6219472a868122b9361e6e88e610a861c4438f84991c9e1a8472a86811ab214142838d87095a38cc8c693c51bc6357c02b858910d21d9c26a807c9b0f14146828d858756347a6c1cd590002001401f80371c52357c24c93c51c9e3954719860b095a36326acc5050a0e158c2b08de3231a38ca6a2c0b11ba207ec1018d451b26361c0ed80971ab2365c6c584971b0a151401f83a910061dd405f81c504fe360a6c5cd93016207ec10181db0a06363c26f827f1b0607145ca8d8b086e12826bec4df09b9356604b8dd10a8216846be8d8f092e361401f83a90ff2200c3fe91090eea35626bec5a11ba2367440c91090f6621b46f38d7d0a821bec36e82751b05379e6e8854126761bec19486cf0dba0dcc6c14d459ba2127424d8e3f1a8a02541178df11caa393c71e8e29072a16b42a2803f07521fe440185cb104a379c9dd8dff0206185c242801510ae12b4028855b226238ca6f8cdd1093a126c71f8d451b7a16b46f88e2509be367440c88150f661d3c26e8df71bce4eea6f8c5ad0a8a00fc1d487f9221236746e24ded8656451a6f5c109056d379e194915a9a8b1c641018de91bd637b46f88545007e137c1d487f910061fec3fe9109104a1dd443288711b3a13746a285191bce37cc30f8109056e0d448a0867722b938fe24d849d01621c44282871f0a0609e42238e3f1ca2389c7128e211c52137c2d08d1b1b3a13542698815163a34943a786a9064613748528df69ca337341c783a50ffa21c440187750ff2) (ReplayFast.packedGroup 6 0x4f92650c11f06c63282a0ac4cd0992056c1ee5413873a0e642645411846e0e74314853c80f71c3c38e859b0d51014e029807aa81f0b347ec540d858a3d82a05c3e100da0c0a37fd0af099d1a56245914e8d231a5437f8690a813122c264540789162012a02c219147d1e4e35881990dc21e4c0e45403880249d2936c31924d91d363e882ec8e971d2c05f468f8e9a1a3aa00c11f27f14ffe39a8510a7fb00a401180eaa7f705741814175823e0da463384ff109a212c3c4911b02ea07a445553f986d207328dec4ff18ce0da48de53f78e1e1c7435047df86f61f7a8c1d1830a1d4fbe78693ef1fc54fd67e48f05058a3d7a9f9cd9700f54fc608f8176a7df0b147b253ed83fa0c0a9f5c1431c5d1d1e3558746a1db1cf48768e46a7d3195c26053e78e7214429f2c36324554f8e0f7815ea7c3136466753df878a17d29eec3b50ab1411636e86d920894f6e368885ca7b3057418053d586de1bda9c4c56927114f4621584f4a79707a40e441cd89fe319c88e81cc8f1f1cbc3c74d359666135469a4e6394e60c2c5314a7794ee398c188831714bd29de53b8977061228da9e2d3c512ee30941888ae6a78b4f1418b830b15e94f16651830916654ed6583831719d14e761628ef69eb73ec478082c51eb54e5e023808e9a3b34a42698d1ca71f06c41a9407fa25201fa51ac4d914694e1e9c38e9aa5f718cc97d8510a7171364687535b843e136432c81430e6a4d6a9c1c489093d4d6e288884d0f121f444498e2f02ee0b1434753458e5618cc34753318e6a087c26c8510a6273f2415f8f5e9e4b0b1479253078d62217297bcfaf22694ba63d3880b0ec148ae112922aa407006490152b580723a22936c21d24d946a68d48510a4db1364915525f83de04ea915c73d24da391a911c05726c503060878494817b030400180bc905b0fb4032882ca42b44a444d5213a2fa144243ec89310f9480e010808ea3bf01941ee51c782220ad28dbd38d0751424e1199092a36b151490151a1872646d241fc365107d459610f9164855b14e415650b78a9242da71dc66b1c7546662a192e89c0f08847035189812a4f5a6a2c5471a89450627c92149a9f17b46a7510b83ea442a898c73b244544b6110922a8f1f0d7c3c74e138ad6384a6b6c2231ad9072e27d81ca85e3134c17850a98a8a4682850c5632715398601f83a89cbf152437d4e5586fa4d6a729c22124bd394611191de9c1705647054e4f82a24e3a726c361260d392e10b921298cf086463343a5871e0e92723c73d0709390e28190a89c8306941a94e3f8a8a226a71ec54b075138ee29d8539215e00cc1e684ce9c73104407384689c6f19cc95a4e358ad615b43934e338aa24d12718c4ff237d38be32c82ec88ab143c40f84549c531224712c1a709e538861658e9a87b701b41ed4e1f83fa07d40ed4e198b6e10a2709c5af0a9a14f2706c069041d382e12283009c133c241608f609c0f0e0c89088a09c07188c15b4901843a05da47fc8ff120214f26ffc21704420874510482f89a620ba6f1c4d5140d37861ab835916b9364e14a82d29b0b17c429e4d6d81b24b548d748ad8e7a22b26afc0db0bd611526aac70f0e2e1bc26a0c73f0d412c462f593a6839706640e548ab843207220e5c219039520be39a92f4897f21543fa91ac889b140c5c484ff1a190bc639a821f105e12fa06fcd2f072207ec10185030a0e15fc06f849705e222ac6b78e4d002600f408c81db1caa07045888d411afe38ec9df84231bde024411780bf172a2e44226876a962315fc0098e550382140c1d58e4708564f2c71d48ab9b9a34bc17880df03f6080c45584ad162212740ed8d1b9a82141428184fb1a3535062828b92962312b428281fb04063504588849d03b5350625685050a060eac699c4fb1a012c461d58b869157037c24b8dc485e3037c24b85571a5e0bc44558b111a664f0c7214d3f89f22c8a699c57f01be34bc24b82f111560eec98a93b507f92c462ab8497093a34cc6bd8d850a0a140c2568b11278634fc71b4b11893a082428281fb031235045888d549a8314142818d3f89be346a699cd7b041214140fd8e4f095a392c9e181891abe2c460b68b1a9157361421c8e4b1156390c26f8e36915714142818e43095a0eac68042f181be0bc423ed3b51c8d0bc621c8e4684a703fc99840df9b9215fc06f80131ad20bc42bf80df1af6126c6978d931b6a15141dd8d8b04a637841c88da71b8a37546de8231095a185c08185a11bc5094e2bf80131af634bc6cf839108fa094c6d38dc5115612b430b8103238d22ae4558d4c85e315fc06f80131ad2037c6bd8d9f214a0bc46d58d2f077615fc06f80131af6126c6cf90a505e211f46f08dc90e3e1c443548dc51b7a34cc26f8dcc88fb1c7c2bf87110d5237242828503162211f43448e0d1ada12b49e88d011c12137c709447d8a0a3414256847d1c9d2c462828e0b0d1234142568e4291e3141428184e58c3a125225cc24f1b3d0e9e70d827f1cb1037e6cf824f01be37240b68d4c81bf04640fd8209031234bc1dd857f07f636d42a280410752200c3b487870ff2367c38885050e3e140c2838b1116262c3c4788dff074e037c07c80ff01fa39346fd92f70c3e368435440df877a0e4409180df0e8608640cc840509ca35046ad8e4d00f212e4059928689cb12d42568d3f0f52))) (q (ReplayFast.packedGroup 6 0x383c107554b8fe62144a1b55498cca198c29e55478bda2282a51c5d7294555162f585fea613088498455438646486aaa0c6670d4154fe333953d878a43e4102846c8f431e849bc5309a61203d29f4c14509ae4fa23c5c78b29b154de2c79536aa771ce4a1b53738e6a0c549b9882eaa73096c35355378b2a444aa9ac73f0de154ce3999437109a213c449887f0d161c1c3005531863246b2a97ceb9058a3b129ced39d1e7954b60158426aa57131403683de89ef199c2674493892613daa94c307255d549e2bb8726aa4b38d42ce551da63e5472a91d14b03b5548611094f289cb12a427284a0aa3f08841c4551d99a20d5c65b551b8bde49d49108290aa334c24079418782a2061aa8bc56f0b3950ee298943aaa2b04d40ee551387be01a4235551186e2178437c550f86ca1cc49cf92e6aa1b192c37c550b849a0c0aa84c64b1a81541e9389275244320843dd40df81be3742095c73b24420e12092c12b000a04929d7c739275d54162aa84370bc534a61cc8d28aa071ce43978ceaaa0300e41d454e38b86538aa17c66b285d4fae18893eaa81319aca04523b8bde48ea71ec03b1c79505e36194168d2b19ac34a53d98ce64f62871c6c721c54b6e1b792daa1fb0e6487e52a9a55a4aa290cc4712431455ea639156a2b3531c8ac54e1a9c24f9aa7fcd0909f62e2a694c5730a7934966928d289f5f3ebc1d0483390660ea2692c4d9163d1a1e3438d249bc753fc6f18906a9ff136426988fea88b511440254fd81520d0c08881b2a9f70f1471b54f983fa13ca275c0ab09d606ca05cc011017153de57f84d519a9474639c91d10bfd4dfe9bf94d8a9eb15cc22e85f4a9e747c49bfd1d529a5357604d8d5ca32346449bf54f180ba4552a77c54b1fc553b648284d5140953ae02b80591e5953a62a485451fc144ae01d912aa9cf182c31f47ab86b21eaa9d6c7392759532ea658cf495e70c3c57954e58a823f52887cf0902d63dda231c463221d01fe44d803b00fd3fe602c80571ff1538e2a48190a9c31ce49d251d78e76475c8f947ab832e1eaaa6fc31119011a3e188868ea8e31c742b9941528e153760cc84fb1155536e49784fb141d536639d838aa9af133c97c54d5861e0c6457854d38e7617fa8e7d1cf0bf9534639c91d2a99f089439e851121d247a2789c16d1e2517ee39d85fb299b47548f854cb89b22c32a64c4d91561531e1cc839707f5531608a84a4a9871ac40cc84fd09cd53062a98df4a7bf15cc9ef51c786a2471c1a654198d2a506297dc73525f552fe39a84d3242620baa5ec1fd040a02bc85554bb8b6e116421054b99c5e07a419b54b7834e4802a5ac35f195152ce1419344a9632a141b48a62a95f01741214caf86ca32ba650c4d719414f2e18b84d927952e061ae835f17014bd637f92f8a07f18cc3958221062a4c8414192f4a07b40f4340903ea07340e483dd07f0d0641eaa56c5af0bc552ae623830b19112dee27c8b7aa9532f945d6835f178d529e1128510a94b06941b5834e995f0d7c65754a38bba14f2a49d49315f9527ea4f94a1a9422a0c18b8a28a9430c4c18a8a36a93f25dc531831914494b6618a830f17512f0e1838bc29cc74b647318a82a5b34b6418a830f14bd4b6696c8976a93b1cbc22a549ba9360d941b38a3ca93729241b18a70a83b1c74a0e8d84981b13546064aa382c22a8aa4cc10b093d525e87793bb094152561e48070a6af005c9ab5493862e30e2a3bc5a3216d3ac67589477207152461ae8ca6a91f09ac057548da77243bc252548b89f6335a175c14305d534d61ad8b6c965734d426c84d3165552262b983e0a90f430c8bd54859e1e0b147b354838c3e0ad25becb73188632bc1ae8b7ca9031234266547f844a086410f8aaea8fb315427c8c4ea8f72d7c27c8b64a8f30da4676547782d63c7aa3ace3725f151ce2a7856aa76b4ed462154718ae60f62a37c0250042005c12290ad00e151b65578369161551ae38b870f0c8e1bca673cb8109f6339a156ce0b05591bfea0986fe96eb0d5c1b1836516e93fde2b18ff699430514650546986320c5456e5467862a32428acd1590ae60feaa32c4d317d5518e2698cc8a8c315342b5545f842e0d8ca1c8979038d51761b18365174d29be10b836314de50e2a2dcb3906ce2ef2a2cc36306ae2cf25b9cb7316c20d646194b7386c60d5c5b9544f86c60d945a747238e4a1c5c391870f289d515e2db8424a8ab027c04e820ea8a7005c00c80eaa8a30a54955544f8aea092aa26cd0f09a6340a9fcc21927f1512e25084a90c3a1942a24c39d072e127aa23d411093d51160ae9411060545368a68650a88708d411b89d1271e268aa20d41f131150fe0cc81f098b713e462d47c189f606643e04b7196e20fdaa1ec8210fe550ee01283dca873085c1b18386a86f088c28854358a5a14cc2fa468f828619643475433862625daa18c65121294f2e397811f09fe4f2a407c31925ce18cc407542f89161332a16c65706f150ae0fe8608a853132424b83faa84f0eac2545425878a1322a11c48f081a13baa10c0490275507e119823705f91a468be8690a797084c286884d10961e2488d93cb02ed227e1bc86b306c2227c370529b9c9a0d840cb929a8ad715ac2ce541d878a50226c2c5f31b09506e387871d0b361a82a0cd4130a79505e2478e249943087465053e5860e) (q (ReplayFast.packedGroup 6 0x258408183a30ff24424412874308120ef49964961872e3e7401f827d1da924761cd8fb50b5a026c1ce8fcb2192247420549438b96451a48ec4df1fa523be2a4889a9197485403e47c18e2a1c2c35247a989be4d3a257c569295d00b638a86f2804f12bc4ef962d13a61ea405889d71286232c0188027005a007c6b684fb2b72033c48e47a9940212bc4ef85e1138d1cae06c84b7844603ca257c4b7095e247427c96268a1b02c407944b7896e170c3978943140202c428688ca896f12dc4eb450d81b212ee11192d50a1d12de257891d2c32274c27c89430bda232c258c22323a112be25b84af13b61cac4c5894306fa0e6c1ce821909fe12c4286884910a221841bc961c896f58d44a144b189a613644e7962511dd12be4e389a512860df4397821909fe58a44e7896113a6066435884bb096226fc44187c1139617bc43084af096e1ea427347c1872e0e641cd847107ee119c2bf85e50c02275a25dc1992c52273c10c894306fa14343e088491072139c25d885d2c6b17b44eb49a592860364465496187360e7491989a50f1e2582500c3970736111c4e349fd89b21354500962913f9531e2cd94c68f2f050c1bd8797259158ce29c8527072e0e74328849eac6300c41cb801f073a04ec250562f8ef603d2b16c39b073a4e02b15c5eb29a158a6333941293170e641ce86590cae262c66289ceac4f58644e9562587320e74b11c153099558863bd80f0ac3f192ca24561d934a1ac491989d2ac3707f40fa81dcac33069c956524192fa49049385617a77243bc088860898db0c8c63652e5844e4b9299fc36716a52dd65a98b75267d5856b0a8f1105863be2b0ac2c1059a3da2b09c4d915b9466e1b5919aac23117ca29560f8aee19cc9a8560d835a523ab05c21909f6460ab04c0ab0851581e2bb866726a10f7621583dcaaa7554c7d245af8b5e16c439353cb86d24f2aa22c3cb0ce65112b02c5df0bb214f2b01c70b0c555806334930aabff1cfc3544d538a46354aafac115100957c6af895f5061a0c2462155fd82ae5772a40c667290157ee38e870f0d51578e07395e2a9d353a47d185411f41192632186490a7957e67ea86831fb157de585835f15f157d65738307160d57ce1b48cb0abe3309457a8313190957be0eb9420abdb3c341608f64a80f0e641e594070a7957ae1cc83cb0d2a14f2af4c4d319a9579e2a28563236d57967bd86811efd578e20e846aabc343bc44b55df82a6577633384ccabb7066441d55d9843213ec28755d7907207ac27355d5ab2655029ffc22327fd467e8cf8124a7f719cc9fd4d519aa238fa9afd35f2675574e13686c906a557462b18c82ab9f05cc978535380ae4d4a23fc059072a436c3a1847f266d36662bd824d112e092a656cd9725e10f7665684570772005c00c8d9907b9550e1f78478a87f1e14092445381b6085c1bb94d927561fcca1f8452a1a719a4aa144538fe221fc3f988210ef61cec11095450bd6036c2a0845301e6168405985d121a62ba23cac1430f2a4faaae6c35923e5572e186937e9077086427d91371076139a8a2c08d14492dae8a2865096a72d4c5ba8b8116d54f5e04b93d6ab9315342f152398fe620842f580db2472036c3f987f10ef621fc07995450162170c22255c7852a404293bc50524ed571629285e2aac31e3c4bb44c78356124427841e7898e0f8207bc0452ac103c607881e701ed570e1bd81430f3157060fc8207031156fe06d931aa543036c9508d5e89d3143c41d84e88e071c0c19b51cfa39e46baa5cc35f297156f614081deab7717b49d2c739274a54eaadcc9c7138600ca47dc8fb11ee00caadbd5b728662c82adbc31506322b7a151c103054556d657f8c7f061230eaad9c5910b2e14f29f1d3e3041d56c611a8284a9df1514a7755af8a6e14a42f155ad8a56148c2ce55ab8cd20bfaad4c08d0319569e01e81bf017d161e2b18586ab4b0dfc1c082b0aa97136439a954aab47168c2e85273a4e60e8aad0c22f012a1d0aa78c22d29e14a2e945889aab3f12b499b559d8c16121aacdc555268d55962199564a9730c2c14a86b30c6652e43e482d0ab331dfc09154b98f9e1f74a5c50e9aa7643a4a6c559781b24a1aacac6670991564e32686450a790f662b783d8ab2318748a754f9891253e49675579835e55e2ac7c1532b1b089c0c4557faafe1b7aac5c48909e10efe86d83beab13095c1ff55878aa6178aac2d56f0a7a106427a5583881a10faac0c1b10d960d3aabfc8a70fea0e22abec56f26a155ee33390f8aacf0e6c2a99566aa7b1c3c386953caaf306ac01955778826175421f5575882613baab9c70f0ad60974352557189961324102871d08d954b6a96853ca523119c2348717252148ce0d89232aadf1b0c363853caadb152c730556b8ada19ac29e55698b6216cc27755678b6614f28ccc2cb2331559602580d0906b209441a5563906e2022ab0c10b0065557e2e5809904d2066c3a1555d8aaa10dc1dc42a38c2e0a8aaadc6890b192ba62d0840a8c2b158c02b87f90c2a430c96544c1a7ce2ba4260551b81ca546a876c22521d9556632186491b09555e1c086690e4d4df6056937caaab19bc26755539dfe0b147ac55518c460aca312c6250c421c9a268c66b0e4e1894268554f8c36186439354238d86508aaa6c6c106a5472e07291ca9c230d9ca6e4e0f9c22) (ReplayFast.packedGroup 6 0x26dc3f6888b0fe61fa43c887ef0fa21b8c1b38233033213f435889cb22be25e40e484e712a2237c162847b21a6577c49c92ab12950a7e14f89370dc724fc1198313062a0c1c46f895121a624e214fc955129e24dc14f827d0dc61fcc4288955127e23fc49d835b01ae253c39d88c11ca250dc27c894d128e069c90088df09aa25144a583ab27051b8e4aa893f11fe24ec1ad93a3129d0a7e49f88ff12760d6c9d188ab11fe24ec359893f06b61cec3f787ed0fe21e24445887f0dbe1b8c319895109f225344a381a7019e48040f090a311be0464aa281cd12922514abd894a81af253c06b829e914f229c3fa8e4a939713f44e9429f927e255449b83650a5214ec328862d046e08cc112829f121e23fc49d86b3136e1fbc3f687cb0fa2222c8a884f9129a251c06789cb1272273e19089be939724fc0d3920111be0c4c0a182951b26514417681191296194c70f92ce936f24fc1b28237046622749738305060e237c8bf893891ff08dc11a836b13490a7e49f925d12a9035e49f894f0e76272c4e789f5121e085c06b836d127624dc4db88df128a24dc3168233011a0a7c4a888b5864a166c12f429f927e08dc1198315070e1fbc3e58893105e252c9fd9311127204646c940d793ea253c460890f128e24fc4e7873b2a3e1fcc3bd8791046e08d48c0893b032e085c45a82330bc256c405881c711fe49f446f8e4f12724c6c0788f91007208d406a80d71e8208dc11585a304ce1ec43a8829f1ead27d61b8894713b7178406795b0939f24fc11b823506aa46044e7893a9397253c49f8237046a07ccaa6893b1396273e1ab8936939724fc4e5890f044e237c936864b12a1272e11b823503e6553449d893f1182394427d95cd128e25343f986bf18e613d4410922d129126de316893f046e08cc18988ff1c8e1fbc3c487cb039a364c4a593fb127123fe08f8936915708d42e18285019e251a381c70305d906c60d888fe804f0d9c27f8219004e3844455893b129a064c47f49b38e6e4c224d5c2a906a5268600f864b0e2a54dc6a0499d844a26562f588e0839b13540e64985814648a24b7c04112dd25ce332857c92df44f41d449538e624e7c1c2493386ca2e6a495c4ff1159248613a8352921300ec85b490386c2311a480cee120a2070478b48ff846e08d4365835291fb1224aef48eb842e085446448e9805e00744b495b913e2269c4fd931d1321239600f820501ce03a40c780f70315238639d93a88f1708743c5890091bb088c93148a58e7a0e7242fc601047215fc12f4473888e11ca41ac46f08ed1d1e2f687468fa7036c8dc94368f1b1c5c37a474784720a422d6c669060114e601d88ca8a5f1c5437a45278e8e01f225fc21d29b10ef618791ac873b12fca53439b843e46a21ccc371072f0a040f0438d86ca0c5472341cd828a2402018c2232371009e1b09184803f0e340188397003e0e740139625094204ec01396292c66009cb12962907320e74662853900620ad496d8ad707320e7401384cb2826589438e839b040a11bc47e871509de04f43299629198a0734484899d142625dc4d9821f033e0a5417689530fa507361cc839d004e132ca0996250e3a0e6c102846f11fa1c54277813d0ca6331426c873511d2240c47288eb06f61ae414a8e2f0fa2238442f4027925623fc29c8527072e0e7426981cd1266127c250811912ee1944b168a13077a0664013873d2c15073647f852f039a42fc49041cd839a16b401383632c3e26120e6c1cd073a0e5c24f862d094204643c684fb033222ac88d884b2c3e28748d788dc8f1b13ec10c872f0f250736a2489db0c9618b42978397073a128408c81cd0f1a13fc41a41cd84320e5c1cd8a1712e607348de80b10b86111c4fa478d823218b41cd839d24664ab427793bb03261ab48c588ab0f1a1e443ee88a50dc226144db92b9134124ae47f852f072e0e6c1ce892b093e1284316811912de08644e5864b141a13fc39783690f26280c91989ab27764a6c8c582951329272e47f892b04320e741cb84a112de046424f85390a4e282432887352c5a280c0cc84fb077a460a47fc8ff0a5d24362f594f291ff0e5c1ce8135094114be1cb839d093e18b429784d513fa58c43259619121a23944e784f90e5e009c11283650a6b274c45288510a1d14be1ce8397093e18b429c85270a6a14bc47f84d9141258c43259619141a25bc50184f9139527f626984d5121123f64fe88fca42b11bc23a461784b60fe2152c6170549432611381d913df07f40c54835a17e27ba081c4db095a040c30b8835090942fe04694c696eb0c94ad44a0185863b724efc73b0c0123862f788e093b71cf4013497986ce4b244bc92e69397272c01349d7a6aa547a4a9ce5512a5274e35887310dc1273e26a8902939714e429385350a5e23fc5018a0d0d62543a4e3c2030e4d26fe33482fc8657430c25742a582060cac15290bf228d26960d2834a9317060c0474961a67e2dd248ec80709dd16b61b3802688130c8c15a43bd86c6009a1c6c38d1e960ef42048f8b073a3f2c1cd8fb5072e3e742d68ed5123a4f5c7e9491d8ed61dd48848803075214546ce8fd28b5b0e3413b8f4a88130e5c7ce803f04ee3b521dec38d04ea3d2a1c6c3991f520e747e5839b1f6a0e5c7ce853900620e34117809b0b5a24743d8914706520adc7b0832b1f16))))) (q (q (q (ReplayFast.packedGroup 6 0x25563f58731004e0df41728a1911d7196442e42ef8fd61cc401382ef133217b4172410183ca1cc40a4830507161fac013810105de23ac2f68305128f0b941c548eb920a23ac4cc42ef804e08dc11988d7118a17b49fd8979139e234c463942d11b104060f2873102920c141c581010fe60bbc4a388bd0fe61e440f281cd1186283446381b111fe235445f894d89fa4b224a3c38b0fd6009c1be8cc510b90bbe013837d0bda235c48280d9028607c2080c7ef0fa207940a48305004e08dc11a81e903260d2c08087070bda26bc46b890506b623ac4cc82ef05123d02475c23704664fec4e78a05143225d426b903e820307ac3f5911f03ca1cc40a48257004e0df4148828f10ba159c47589470cc2196c0e6810084cb261c4e789b0820308dc7438f57259609941988101054d251e46982e5140923ae3f5911f03d6009c1478237046a064c1a5894711d6231a4a3c23704664fec3f5911f03d6009c148837d0e62217411a819306960b944cc89af05ce0d6c7ab48eb86b60cc47ab42e58fe221fc3f9877b004e08d4a6989511ca507960a4802706fa08dc11a89d5114e17b439681e505ca064c1a589a3032e246c50982850b86077c94291d323a2089c3298e2f126d0b960a481e513aa1cb401385ed11920364453837d046e08cc172898927f6273c18f89cd13b223b432b8145227d0b964ae89d51192229c172891b06d228344d181b113a213f44aa42e591fe268c1af8a0c83cb2324475821b123623b447f831f064a268c4c4895d297227620a4c02706fa08dc11982e51406052446489d512ba273406c85ed0e5a27f44df89890cc2052c0f288a7044644fa453c6ad0d621acca2141e58e5a009c2f68237046a064c1a589a30d66065c957891b0612284c90088ec8293280c0138237046608d439881cd0292230c4ba82212a3e17b43f987eb223e07940c989d306960bf44a3895883cb009c46180d906fa08dc1198a17129a07c20a4ca03039a0b9411b8233212a27f431689bf03ca3904398802706fa231445b899913260364110951f0bda1fcc3f587ed03e2447c44581492276228413188a711fe261a131c7dd0bda1acc19b837904c61b7c2e390a683cb08cc11b89fd137e42543168a03039a1cc41728025005608d40f2819307120d2c3f6888b1c82261c35981970dbe245c2e18285019e23a2501c2e5004e0df411b8233046a27744c08a1b11b6282c4fe80d9044226fc4cf8307029653643f787f30fa207c4a288193069626d2172c237046608d49fd8e1105ca064c1a58e4d1302267c4da83571405393611b823504664fec70882e503260d2c0f280270e6207341c487eb223e274c4fe8e41118a261c4cc913b0662067c808899706261224aef88e69c830c1c7b549d3a23e08dc11a81930696009c1be88c312ae25d44ac913b0bda1acc198885d11420b8480842e59c2208dc11993fb004e0df411a89d31302286c46d899f0bda1cec110830729b21fcc3f58cc505ca21741ab86ad069a26d24e9ce11046e08cc9fd802706fa07344e982171c961fcc3f587ed223e222c50b909513fa18b433389cb05ca23144cb80d9259e04f40f842e5804e0df411b8233046a0c1c8088fe9200e0b9414381f0942f009c1be82371186255c4ba80d90bda07c414882e505be40424e9ce11039a1cc411b823327f6009c4e990951186255c4ba89132a3e17b447f87eb198a0de44ac41cd86ca07324e9ce11046e08cc9fd802706fa274c48988bf122e285c06c8221060e1fcc0f8901105ca3fa24e9c62d0e6208dc11993fb046a23fc8f487eb0fda1f744458e410dbe170c14280cf13a60cdc4b482951321390635686b10d6638a44d64e1193ba23244ea895d13fa199c708891b11fe268c1af8a131c5e1acc4aa4e2f89f2274485192ce9c2308dc11993fb131225741b48e1102a623b41848f6a9c230da411b9095259e13344e8849b09fa3dac80e82bd1e3533163f5911f0fe60df406c82211142287617481f0942f1cc4a8f8e4b117d229e4cf8a17114e245a50bc917130e272c0d889969427033c4e1494f866e253c19c4a0d846e282614a8f5694070c1cae349fd8a7608dc2949430839b073447f836506ce244a4e7c2370466273a4fdc225043e23b24fac2272a29274e48c80cf134d26de01f933c92f308dc1198235069a0d2c38a93ec92ab009c11a91bf1ada25462e180b10509253e13190a6929b04f417d494b846e08cc9fd853b0a5214dc298917f137e378a4a4c64b0d4d251e3298378928b1ce42f591c912f924fe1d58446916b08cc45a493b89f6492a199c33305ca0b9c89f49398442238249bc8ed09aa2732487c0db261124362bf88df87560fda460cf5f1ee60af478248ab846e08d472046e3844253620e6c95d13020d6c4ac40d784422432013c0d7004e07344879511128d073649f893706c6073472888c0839b24dc0e68119127e0d8c06b894f046e07044a388c12b7e25249fa84711289073649f893706c6085c4a7873b0dc60e1c3f787cb004e0a7c49d81cd059d0a7e11b823506da46020e6c937052a24e411b823327f6252c49f8363042e253c39d86e3070e1fbc3c4802701ae07344a388df0bc205448bc8302839309fc378402781ae24fc4aa829f121e085c1b38937136e1fcc3f587910fba07244a681b112760dcc7268027058a3e4a0e4c93f042e) (ReplayFast.packedGroup 6 0x17bc0d8829f13a22774303819909f6319c39788a7023a4502090c1b1053e285208ed49d25622124274960b0b42217431b8631142e1014090811d0aca53c2872d275247649c48e5934f103220443b490e525e213543b049ff91ae496449789d513fe4c8450d872f02020d5401394cf23d2492c89687f309f202c44108a0f24ea069c20084f124021224a76532186e2040292cc02711ae27fc080835524b2286c4ea873d23d244b43f989f7016220842f09275080224fc4f2525982020d5427f8929a4962752370c1450286162a303c0270bde244c10a898102020d541be837312ba0ca40d887311c9625c43f987eb0fda1ac427e92590fd2208488f885d11161b842a39205247649c42b2860712514ba62f688e0a5ab38bc0c452d3892204c42504e0d80da383292bc5950b1e14f28fac73923e91b7e3968633062a1b7c92b93a2a5a3191c964c48f093d24e618a8938a57b444c0ed52b983d607b43814435886a109c2dd86f6a2df089c8b781d8a55b21543fa9530a5573e4c1628f56a4a703a40195007a4a6401a944c1a713e948f606480c31c21489e244942b259d13a60cc821909d146ee11191baa4331544025843307ca0ee28e9c4c91c6e19ac15a51c9a6c20f02298c5310ae215bc8dfc071006546f618f925e8b1b0dc40f0458ba5d212ba289c58d0a26162a1bac03906e946e62b99526a367209c9c44649862a52cc990401f803e19228d4c01f2c09468e00f94a2a343007caea40f7803e03da8c2c01f2b65460e00f9592a2bf007ca96513d803e5612899c01f2add448600f956aa22b007cabc5113803e4a22885c01f2a9143a600f923ca17f007caac50af803e4452856c01f297930d600f8c34a157007ca0e50a7803e51ba6c2c01f1b09384e00f8e12a127007c8d1412d803e04b281fc01f25a1407600f92bca01b007c8855007803e4862792c01f23653c6e00f90929e2f007c8994e4d803e444a2aec01f0ab9390600f90ac9c5f007c8554e11803e42ba019c01f006514f600f853c9bc70d7c95d47038fde1fac3e887028f9f065c14a82cf0f921f3c381c7dd0e0536665718976994354bc76e4c738a7614a429b85311bc52466080829f06e224625c0c60b0f8f395c3e38d44942f08dc1198f24912308dc11988911311284e1b5813a91f700bc012802b003a23ec26a89f0941b00fc1d14a0b807e3b5a4e3c201138d280e110838a93970d9c4e549df8bda277a4fec06f1b3127ee35f86f093b70894874494b8e6e252a156c53b055926ae0d489aa93a71cf4a5341e78aee079a4d4c0a32ac9124e218959a835706ac24949878e7a540a4bcc5f12bc50f761f183dc92ab0424ad249518432460a3c9c4fd0f2505d610c817492970c6465042ad8cda0ab2407c731101d24de1099400925308bc8d048e386f64b4a41fc4f9107d0bbe1ab8b8085cb03a4a4a41e5862e4d6a080c101119e04040f289f704420bbc01385ed05ca47c20f2c9c3020307944ed81008e03447c450450d84421ddc858911f0fe22284380838a85df1434013892906ae230c4ba822505de17b417294d9060a252c4ab830d077a238c4bb88b512c924a62868237046a04048c08027118e26bc4ac82210bda0b94a6c8315060e099246ec73911b914364ea88c90a1a15fc01385ed01b208dc11a81012302268c1be873904461804441887b223e44ec450832f065a44440f882590ca60ba4a20450d8202232417789290a1922d604688b49253079409a8a1303c11436476893709b22764333950885df088c01385ed01b208d4a9d94d1109e170c858850d05090796177891b03ca08dc11a81012302268c1ae895c912345fc47642ef83ca08dc11a810123020bbc48c835712250bbe11b8235020246040f2835906c625620f2c2ef03ca262439e8101004e08d44c885e1050a02c489688c483cb079411b82350202460449489a3004e2244143873d046e08d40809181134e178414280b1244e231a494c9291121251e8f49121052124a60f28947046e3d5c013828705120df419889290665251e1128219123524a639e873913a90bbe11b823502024604177819311d6251c2f08285016247a43f9877b12a2246445f819f12fa24b4639892892a3064c11b8235020246040cb8199118e26b44be8c731351251e11b8235020246044d38197124923ae4d1819712350bbe01381e505de0a1c448c2331e510bbe08082ef0bc2170c4e18925004e44c44fb42ef939e08dc11993fb0202009c1be927d0df20c0c17e8e4f0c5a04f418289fb0eaa1fac44891e9139a20bc4ec41e585de009c11a81e51192246c4ea80d9042a1ce489d87bb223e1dec43d80f312a24c8a0f2c027046a08940f288bf125e03642f6913b0f76447c3bd887b01e62544a6941e586b20792177c237046a04048c080271232268c10c88c701b226bc2f6913b0f760b94428877b23d246bc0e280f283cb08d47a041cd8bda1ce489d87b50bfd05261d595828203009c0a483050202277450d88db0bda1cec1108946820305240f28101042e088410e88bf117a23fc18f8325118e231446194b911b104060f2873102920c1411b82350716040435687050d660d344d782e5118d04060f2873102920c141c587eb004e0df429d852902020c7c19281cd0ca20bbc4bc895511d623624bcc027046608d42f68a1912ea18cc80682891fe5)) (q (ReplayFast.packedGroup 6 0x203c46d4287846e08cc17588bd050e0c5c46293fb11a6135c7bb42eb846e08cc8bf88c50616159a0b8c4b5139e23140b881b1118e0a1c45a88cc850f0a541998101046e22f41848607203609fc1b8901911b61b5c80b4171896a235427189cf118a0ccc0808355004e0df411b82350f821a9c455825b118e0a5495d819f0fc21f943e89251117a0c240a182eb1d46401480a828702e207c2271c9cf118a12d419984e304b614dc30387c10b15181e45f802f003a22f409d811f1df5162e11b823522860d4c4638567852a3d5229bc9cf118a0c1c46444e3896a0ccc35344b591ae04041aa830504b223249d1827f0fde1fcc3f587ed0fa21e4444584b511b2273c19288c5117a138c46381b1053e0dac46a88db117e139e0cc894c89c722f40a187eb0fba1fbc3e8833302020d5414a92bb28a21c0c46a88d3032e22fc270d5410e1638a225ac8c90e760c1401385ed066604041aa84b5063e231432c84e111a6138c46d836d118e1f7c46a89fb0e1a489a271c101297218cc46381b106d623544e588be89c3009c1be945110ba231c0d8829f11aa1ac446d44b58cee23240808237046622f419393fb11a6195c26b894b101e181c45f447f816244b21e1c0cf24010cce080853b0a520f0c328837102020f0c13f862d08fe12d404d88cf13f22494111873302020d54013823704660ccc27d89f30362269c4e1951f225a0c549b987ef038227c43e58d9327f6264225ac00102020d5449484b3a9b627dc0a4c471029111fe1e1862d08fe26ec0808355004e279439d88cd123e279ca8f912d03820c543f787cb05b111fe0808355249626ea1e1c64b078627941e1810106aa009c2f689bb249647a411294f3119a009c3f8887f13be27ac27f8630880b089c900813513dd100e39c8600878700040158537116a026c1e1957b078a100c333807b25da0814213846e8807166c12b869928510cce1998100878704041aa89c311f6533a04dc00108e2026a199c355249600bc012802b003a56e2174c0d92375026e9038100800304041aa802706fa27fc2f687390136159c06c8223039a0004a90931b23d2251c3f987eb0fe21dec88f887f108e44ec4ef803700ae168c2a085630ba221b443a886f0b96430c3b3877310ca4cec8bd807d267a16240cb83330f29073611180d90e7217b4411881b0f7a1df443d913b052203d407993230c02015c01b85a30a82174443688750b96430c3b38773267645ec03e933d032e570a000c9ff0136159c4e48223004e1ce42f691dd1abe073400091d129a21384271858a8003009c45c8403080a0e4c06c822b000246bc8dd8d6d1622212401b80590a82158441c85d1219e21b435a955f08fe139a000c0271172088c27d84e109c600044be84b52162213c9f340018726088c01380d90e7217b4080835506fa0004add93e70fa61504424803700b2447c3ee885d26be253c148400187761ce401385ed06fa08dc11980010c024444441887b0ca612cc72a911f027a0ba414840018a82158437d886d10ea21bc86d877310ca4cf42c4800109a60f0a45cc4050446036439c85ed227649043dd911f10a21dec43d95d901ea4c8c30080370a824dda2c5c3bb004e17b41be82370466353c2ff92851106194c2598e55027a0ba61748303099e264a25ac223004e036439c85ed06fa25f49438777096a447c42e829105d2162a0e6c56713fe026c4e491dd004e1ce42f681cd0f76220c89d9323023b18042a0811c839b009c4e4822301b21dec07980f50e722144287953b06fa47746af8097117212d40f881bb0a0221048848ae9269e073245cc0d90bda22e443d911f22760a449a790eb0ec122e62f693230c022ba487593368acf159c46447a38912132a2b3c09b11b6234401389ff0bda04041aa924b23d20894a7987f30fd61fc4410911f10fe49d493889df0a824c8445f84fb023b4d3c8849100813727fc39c80270bda04041aa837d01362344464924b299e47a411294f309f21b4c3f987eb11aa2174410865324760eec25992ed11a5026e4ff8739004e17b4080835501b2088c2b3809b0bfe53449319141110621ec3bd8821223e03d401b802721ca272204dc9c9004e036404d84ff237617b46338849223e0a4402b87dd04461ce442881b50b8e04041aa837d08aa0e444538861023a065c4a7409b804e17b406c873913921e8c8fe802701b217b411187a30f760a4489d85c50b8e1ce404d88230efa03d407980571172285204dc02701b217b43d187bb052244ec2e285c70e720df411591dd1abe0e4c04d805d142e28544be8d6d0eee13e4369885d24b6197432d858a942f009c3dd913b23ba026c1c980d90bda0a442b185c50b8e1ce41be822b237613e4369934f24b62184408865521e928563f2810106aa009c1be822b006e4d7c99e86b30ed62184aaf894e8f47171411188510ef6208498080f501e600dc8ee80970f4518c62e385ed0446036439c837d0fe61fac428877b223e54ec28780f501e644ec14886d3006e02542b1863110b9159e01389ff0bda036439c810106aa0df492e95212636492ca6791e9128e171c36987f30fd61fc442e877b223e21fc2b388472276277c01b80950c6319ec924460786e2236a2f7c4d70cae0c5c9a2456590ca090c16d84e98b124d2c03e411d8446009c06c810106aa0df445c89c91346) (q (ReplayFast.packedGroup 6 0x364000810106aa26041b8836d12ba244c4ac822112ea17b439d91f30fe61fac3fa8969223e1784450827d02e225c4206844508e225920b8c6b90455048601288c302e2048401281b10001098e3f8887f0e5a17b492e93230c6218020d8c02701b2112c080835512ea25742f6872d044247c43f987eb0fea1fa488f913b114206c41b580cf12b21acc1158971081a11142e195208457009c1be82370466067c42e81f104c6194c09e830312ad06c6367810106e6244c19481b1114648144b84171804a25a2090c025000204842388968824300944b2409b846e08cc18f917e804b05c4012809b125e0854198899905da0bac11583330002112c0808355046e275413f827d07061fbc3f987cb0fd204841438567135e06c414f8a0f1436228c9024121925e04041aa8237005e08d400e8259064a241409d8143023e4fbc77b851310c6172c16c948519421f3c99d409b866200944cc82ed05d605c4199810106aa27541b5837104420e0c4d78a1b263a1fac50287dd25760cd450740258e720484080802704fe17b4176833105d605c41998001005e0094015801d01362624adc82950652040425983710e7e23ac48d89fb042a274435c826489670a544ee86b3255e273411182650326067c4e8840d2b15099601380d902020d541be83370fca1f8c3f387b91142098e50e8708813704841948101004e09fc2f682ed06620bac0b880d9066600041aa837d04424e8c96b8e070fe61fac3f687dd111609942598373013622dc4cf86b3132213844cb819f03e20de402d894f0c6e098a04dc10102420ca4199817105d60cc4176802704fe0d549d187eb0fba099425983730bda088400092bb096a138404d89e289c3493438a870b11c215fc35044b582020d5495d832906e6009401589f311d20cd619a825909c112ce080835506e21cfc48b92bb13f624b2132c2eb02020d549d187eb0fba0ca413f8331066606d41b9873f04ca264404d898c84cb065c0808355052a12cc19b41218202009c13f85ed05da0bac115817106660d54090836d12321cfc13289a30e764e8c25a89fb135912d63f5802706fa0664662885d09671ab43784121804e17b4176833105d605c406c833302020d541be8237046a12cc4ee899f136a088439d93a311fe04843f987eb126a066466281f110ba050c356890b06a60c94a9c914289670bac0b881010e5a12cc4d18373036a162a259c33105d605c4000844b036223fc2598537096a27440cc891a896b12d439681990b17009c96b85ed01b204041aa912d2a424c2401b935e896704041aa80271312265c48b93a309664b5a29bc02711fe06c439685ed05da0bac0b880d902020d541be8537114e274448d821509fa4a943cb89cd11da577c23d883a8a6f009c2f6810106aa4e8c662810106aa4e8c3f5872d004e17b41be885d0d6212d692e892c85db0cc4175822b02e204041aa802706fa28644cd85ed05da12d44d881b11422276414f873b2746287c3f58cc5260d12d617683310456266c50c82eb02e2000414a802701b204041aa89d904424e8c47187eb140e1f7495d833714221ab490789f885db009c1158a190bda0cc44cd82eb000204041aa81e9032614dc4ec873b27461fbc3f587d10b16281c25a89b1052a0bb4329929713cd181e3b5933c8b17009c1be8237046a198442e94510d5a0d4c4d8453793360c9c19a89b1096b06c447f8a11033224c219ac2370acd0cc6175822b004e05c406c8001089604041aa837d046e08cc13e89cf096a28644ec85ed04421cec9d192d70fde1fcc3f587cb0a6e07c40c98331032e0cd4498885d0ca60c0c0fa81db02320b3a29bc233046e4fec4e78a07027a051417d831f120d12d616d810106aa009c4e78265143227640d888ff053e4e8c96b8a111262287c259c7f309fa066435887e912f50bae115823704660c1417589bf22fe241c18989d885d70bac184831313110bae11582eb096622d44dd8307131912ce476830711cd0bae4cd830713b10a7633386a4845708ac182831506160c5c448422b804e05c4199800102020bac12b825904fe09f425a84b30bda1ccc2c5829d0456422c300887d0a6d08ae2c185810455162e1c8838f11763e947d883e31f9114de39985370d1a160c2c0822b053b009c06c802f004a00ac00e89b31d6e26ec23895b884570a7402b822a853b08cc79d422b846e08ac11a8f691dba3f947a98037012a168c14e917b052e0a648aa429d8f4e1f0c3a8829d10b114de33d8fe289673f644f284b309a62812259c9d50cee04041aa823704664fec19381532496449c25944b582020bac13e827f04b2095c00086350c5e18cc225822b046608d425a8e971fc23cdc7a78ed900ae168c5b18fc51f72115c7d683910ad2472225ac44b0d023b547eb8f331e963a4c5b185630b46015c7da8fc108ae3ea41c891c885d70bac31a8633050e00042258101046e08cc13f827d1e4e3d547be8ec716c63dc425a886d0b96430c99d8295095e3dbc22b8f72896b395c7bc42eb86663dfa143c2351e7d05c611b8233096a05c446c8287118a4fec17e917f11a6194c45e84d7062e0bac3034287850e235446b817111b21ccc01385ed02020d5418586590fbe231c080835511fe0a7c46488bf11b618cc271c6b109fa254a143c17111b212d40d88287118d0bae08083711192) (ReplayFast.packedGroup 6 0x1aa40c5850281bf037c6a684b981f237442a283a1066636ac3fd886501f2374425c90a11b91037e0728507075636d401d80f91ba2185c6c580df1c7e354498788030d0618fa30bc0e50a0e0eac07c8dd10666381471f803b261e200c30b8dda8c7f2e7430bc76925e1141e1d380730666082428281fb031e140e97c8dc8874f03e419987110e3e1aa2106c23904bd080e88488251bc905de27f84f916bd049e16e82a281f3049c1018507105a03e431880e5075637246da8d2f1ab23532093cdb901f3039410183ab1b6a05dc5988da7074e18c407c82bd1af503e6093850501ca080c1d58503074e139407c86311af605bc0208d470fed049e28280e504060eac28183a709ca03e41998177166218c47138dfd1b220af402083a310061e1c093825b04190e9e0bb8b310c62039410183ab0936361c30286171c4e37f472e82bf0a960e843ff88790c7e1b6c36b83a68c2f096c30b87cf02ee361c302849b16620eec31880e504060eac1fc843b0fc2359473287e382e600ec89a912925e11f86342854b07421ffc43c8d450c7a0afc70046178f9e185c0bb8d870c0a126c598863101ca080c1d584410fc60fd4506803f10061da43f047cf81ca080c1d58db48c2f05dc6c385330c0a126c31880e504060eac9df87cf0c2e37a471686850f8e38ac2168e228c2f05dc598849b1b0e181429987cf1b1e18c43f18a0d0c2e200a3f1cd771ad60afc342854b232e18f230bc76902ee126c6c385330f9e363c31880e504060eac01f861708920fd43f0d5cf1a99185e1dd80e504060eac21686168fa70afc6ec47cf9b1e4efc07282030756389c72e8def1ade350cab6803f1cb2200c3ba918904fe386a0bbc2030c6205dc1288d9e82ef03941d581771b9219246e24177893e12846e490db0ff220243a783330e3e082411c8301214a0eec3e781771bee37ec1d083a30a2e42e23e7c80d0eae0b7425747c3a14a127a318c3331b5511362b783e084070ccc1018daa866b12b43248cc32659080e1288dc904060cd4199871f089a4c2c318444d8a06113409a8b1309f22c62318c2090a0a07ec97c825b031d0cd6199871f04120c04282816125f24c2c282850328fa0c2426a8c8c84073724101816f02e6096c6a442038e3e0ccc2828dc903f608240c592f9261603941018503156e4edc0ed8d7b057a369c9cc863109410836106820903f6080c19a4797808a04ea34fc92106e511f623e8b1889d34f042144333849a367c274869f066637243cb8db50f8637446cd8db90a8a0e843fc90db0c92371447880f9093635ec3b084d512de379c13e8df28f87097434f479789d21a7c6cd8db90666125c6e284ad01ca14142818d010f2e10ac6e0469f9b3e13a419982090a0a07ec2818d4d00ae372434f8db5093a125c6bd81891b8a03fc01c816d25f2192c55b81b50f3f01f43c081228d3f37246a68d9f09d20ccc104850503f600ec1d187f921b61f0c6e8869f0f3e4be46dc81890c92360a3e1cd8b1aa21364987479f8a0a141c1ec41bd837a342a38cc5450f3d1ae6020919e89d309646cf8dd101ca0eac12b8d8b1b6a15141d086b910061fec6a682db0ed2219401d805709d11ae61d087f9290e3532324c4ad0ec1113622684fb09f22e3a30acae9002256722b3c4d31a0d129e305860d0ace3712199c2591ba2185431b84a71af60ccc6c58dd90c921ae46da838f04ee0a046d191691ba91ae6302860b1b0e3712324c6db04fa36c2253cdb51bb2046425390a91662200c6d38787110209f46f3463781ca18c621c8dc08c2b07ec10186151ad2004c0e0811903b603941d587190e22140c5c484f9171e1bc421b8dc08c2b37646da8d690026046444a84a70acf2cc46d344b5949213e452242eb85d62e3a23ec4d51a0d0cd67078d5b02d6364206fcdd101be072630a8e3e833f089426986570c9105de6fd84ad1bf10396072817708fa067c38c81fb0406214ca8a847d0a06346c2698686833f1c64282863082ef03940fd82030a0614dc69081dd023204d42fd84d5043e05140cf81770f1221349f38d22833f140c29b81fb040603940ee81350bf612d4189863481cb140c1aa833503920dac1b886351a4212d4112873d01ca349c65d931d192e067c1c387f310a2159c2fd84d5286e2a5a2b3c20903f604d4191818a833f07241b884b50a0618d410481fb060a0c4c0cf40e583920dc428180e51a45067e93d85fa81cb07241b5837109f233040cf86b90a0e346428186350e7a12d4690833506aa17aca948c9b0d6a17ac39e837701ca45944a385fb0472434a0e4c3350e321c440e48566866b0d5428186370f2a1a1c19a87c31a3518de1aa850306e218d469084b50c6e1f0e26983152455072632581c88f2f36f426f8dc48f2b522c5bc4703ab6e336c57f831718751bee54e84f9152d1ad65ff84f917f118de97f8d2c8c6b335c27c8cdc8c63214c6b0462f828a0e6a2fdcd3f1639162e10f8317297d159e281853789c22e6c27c8b9489c313ec27f8d26896b140c259cc5b18c10cd628193c68667150c6ec43318c9645e2176c0cf03c10bae69a8b76853f17542ed910a850f0a1c59484d316490a1e26a93cc84cb33e426a8b0e8457039c074903e8363474c0ab84ca82e31a041d081218ffe1fec43c886521a9009e0f19232804b17b42fd4001804a230c0128121004e)))) (q (q (ReplayFast.packedGroup 6 0x10a6214853c9b4f1c5c37b43858e6e0e122e6c5491f5e17322bac2550ae9368e70f81391b3d23ee47d8b8f09f634326d0c10103be07840229112926b080449a4d9f83fa02bc7204d9b86a206a448d834c91d744544754d9787fa51d26c9c02107c1134626895550a7926be4d78ec69b23010475c4d8f8cde15f2691c1571a45362e29e89ff8cde27fa6c3c37f041d360e32595349af70eac6b04d219a424c326bbc3cd006535be7e08d6b82da3c12677c4d519dd35a6717803303de062a6b2c44521ad038e0718c3a9ac725dc26c8ade9ab7155c1dc4d5999ee2e0c27f8d4da496331a6a4c56d0ce9351e03891129923324458b8aef061e2bf2648d36b061a0c646484c95aaaa092a474cd6311d2535457f48e991d2325269fc9eb05fd34d64f5922e9a5f27ac1814d2d8b8214f2693c40f0b81348e24684ca9a43078c36546c58d921b1492b4d1f8756129254eca9d13552e265c48c488d271ccc3494d1b8a96538c7f24cf58a9e1ba442c49f186a61b144f84ba58a9e20b4328481390261c9a5cfcba509fe13e45cf4ce38e3a1c3c3524cc58d8a1b248c24cbbabea225a64ec721040e133a646c7151919326e88586a0992f1c8410394d71b8d2dee27f8b7a991b17044f54c8b821a246a365c6cb271d31de41692cc989b225c9044bbb882211aa5ceccd1187218cc6674b8999162c340f28cf496bf4634598d5e110092c9600983de953b1c5419f8302949327ac3934a458e2a0cfc17f4a279efe3d541628efa943f1cfc4144a1d89fe4f220d8c1e30361286e08b8032943316c4362853c942328446894a17a4ee19bc29e4a1589fe2d62508cc551632079464949f793ee2992507c65906164bea506cf09281a3f62503ca63144a0c3452f4a059616135467249ff879615f24fccddf00f927de5208a9114564f2c54749f3843e28a24f8c6c90a7923a6474831118fd27ae338866d0a790cce551833293cb445427a49e3a3064fda4eec5bb0e4d276634c869d0e4d26ee7d286811f411fb63f681d503a226ea4e8cc7d0616333a4e6c9d102e62732341c9d90d064194342905c8d071a0c344905e87b738441ed49d9a06240b4340902893ab15f472649d19cf605bc75549cd82d63c624e5cea51e2640a2379c73f0de527260ff81f703b9270e38a870b0d4525be0b6950112de200c006876906e9255e4ab8f049377057c10749b58aaa10dc9a142af855e14f2090c681024238f24d8c545236d26be2a2938d1cc126b621c8752934f50d470949a385963e4a4cfd113041d266e084803293333b6c2a08ed8932f4ee415981551299264e39f8e4d0de1264671790cc931b444c0ee4271855209c40194989861e25da4c0d61312ed25ee055820e92eb44542794971815e00ca4b4c26d0b81259689984ee92bb20946be4959821a057a4abc2cb1f91253e66f830d193925362d683010ada16724a5c6dd0db6421a49ac71b09e924c625684df221220945748011090524be70884ca925b199ca0a49298b4a25da31fd1830c7d248605580a7102d10a687f8428923f0cf41a182849237188c15a491989da1b3248bcfc71f861b747c3491396a6258427f8c4690b744cc27a4349869209ca409d1330181185687791f92731147e2a385a10726137c305885b0a3e204c3a7861492171c9c378837f06e5241e7e181c11da124167638f7903823bea47fc41509e123ee27f84f9171123c60d688ed835200ca469c04902f605fc41d88d301a2073c3f348eb8156109a474c30d06323262473c1f7247d238e956933091b7039c23b48d9a5563bf246bc4892ae92356244930c91a7000441d8049025a0342093c2bf024d23460358067041d233e0ff9123213e17c42364115822a18a46d048cd8a8642ea464c7bf0fad231e0e7820e918b011444048c39c2204e470f48bf8152083a45ec325031922ee21284230b7613ca45ac20f22262202455c8ab116a22e60b988b782da3bea45ace8502de39e2455d10f1d25004e0098e0c914f004c8de4895802646e2448c0132aa12206009925e8b5f004c2d7487d80264b9243ac01327c5134600984d090df004c70148598026549241dc01328a918960098624905b004caa748298026555a40bc013102d203e0098e348c47004c31147f7802643f23f6c01325bd043e009810e8fd3004c63b47e78026458a2bac0130ae91f860098f1a8fa7004c78b475d80261d723e7c01310511576009855c8e93004c3a441ef802607ba393c0130e4d083e009820e8e3f0dc40d38bba8e23089c70f818a8183004c31280c08c7f442c352427b8026073c92f41b78a8609ec31e412981f606dc09440138026373231bc4d919c518c686883a08c2f1a042568d1e8b4b134c626450784b20ff2282c1992c15140e66484d515f912e62698976874f365c32443339462134c51b4209802e4a7a07cca27060e28a2072c045011a2cba06fc6492ac6136a009c3331b56004c104849d01be37240b98d4d097236d2009c3a701be058407285050026127c1d58502802703e410485070c621f4c08c801301be05841998b3102164254af78d6a8a0f0e9c19980f91ba216944bb44a7988213e462342098c6235ec06f816f1b9107ee9cc849e81bf037c07c8dd1066636ac6da81fb1bb218dc2538d69002607048cc82cb287e22320fdc0e5075603e419982090e2214140fd871f093a) (q (ReplayFast.packedGroup 6 0x3b5c3d48ec29e8f4cf405f80971e8d3aee75d8d910746200c3ba938f276f3c0c9db8eb8a77f364473252738582399476292731e794ede9eb8f0aa1eb1a6487a53a9894a078c46c508ba1163f22939d27326791f163e28fde85873e2c7ec82c31ec14e7e38a871d0e42285a6c3cd8705693afe7c58ebf1fa537962d9845b1bc94e767c68efd03823b229c7c1bf03863b5a8e9cf871f920b347824d59a3a635629c6c5bb22094e264bb8ae1063230f29bbcbad17c60c5c562527786b6533a8b7c13513a327448b748cb8076015c4655213a95633b2345c73524261cd434547e98fd24bfc93b52f783824d7a8b6ce2f00e130864f5921a8b9f4bdc2e749d18192030c717916c917f274461040a5814a22fa610c97718420c3c61c52778fd249da9b9c10910dd4c9e1ef8b25004206ca07cc0f9140d364e4bc8d929a8f077c84c8d46a4f7008c0758ddea08f199493d5045a64e379c57e830918f9410e235920101d20f7a672c42f1309322682290470db6410a40ecb0b19122f946728ce10286207491d536b8e6255fa964c345259137be9b594691bde25da8d9d1b3279d28fea4d94b1147d36f68e58dbca6d7524c66753698b464d626cfc2051b3d4d8609881cf002600ca8f7c0cf23dd4d6e01d8e84a6ab336c26c8afea69f16d4a1053458c8e193c29e533f8192030c6fb532d9076034226ec4dd12514c867ac82bf1f494c6e74d82bf1d054c1e61a9302a5ff09b429e52f580de37da972c40f08d54b7ea8983d8a37f02bc85691be9e2b3a9c0b68f14a59316f436652b182a6285c268871d2b2234a2920d2411eed4abe9dd922ea0d341a42569074a55b15bc23752ab83f2081c0c751c183ee4702952c3cd00e14a7e2b78b24a51717b44a352878e4e203c2fa528593d60c0293dc66707bd49de933853c9acb3594221525f8e4e225433a525b93d60bf2320c43908f116e62dc85bd0eb90ae66ef82b88c77190428b863aa4b311c4a9f47818f0204928e2c4f9260246ec42481eb1072471292bc5ed29a149260888350a4833e2c1648fd8a47f377c15b520f856a078cafe5207a61a078cac052059236078c08484a2a403361423351fda96a3372660c35706ca33028e5d1cb19a20da45bb519d8d3a20b48ce50bba61a42ea8e9ccf7198e0d9c5c151cb86ca0d8c5c751c999a213e46654d019a0e13e468051bd8d9609d4ac051b9a63e547462a40e38966038a8dbc5f50c49467e2f685eb168924ce4998c3b16b20d9c630519d8d9a27628ccca2d09aa2a528cbc2f3067a083a7d7cfa505863d6278ec5d71f5d3b967ac8f9b1e860a947cb48d9ac2a2362499c93319ba0da45bc493386c624ca071cadf18b213540714ebb9e3a3b940e18eba9e3b07140df8f1ca32b1d042d74b039606134c5845189878e103c29e41d983fa07628b4c6a7092e56528b2d13309e5458e39087130d41323638e8c8ca2ab14848ce5141856e50d44374ddf821a377a894c9ff1c99448e77a81c31e6944469ce8f52a21f40648c15101944a135453450fd95ce135463542c59e063ef41628f5ca1eb16bc85c50eb914a30e2874d1f921dd4396a41861f1b0f04440868d8705654356877849ea19b070472e50bb9c4a0dca85cc64b2b0d2776a1a882c8b6f16dc4ee49e38b6e17cc4f150a98c96124a84fcd532b0d422e1618f5ea10f0c64a19505f89aa2fda816c10b0f2d406e08494c4a03316f42dc89d89c5b14848ca46038d3a38b2268c60309a1405e39f86f4a02b0fac90a4a4987022922802d0511dd206fc7904faf8bba36aa211d457084a108c36389d886870d0c9b482b89b2300fc6c84f1f8e2a1c2c3504f139e262ad278dd37d2b022ad278ccf1f1dce06fc8274f178e3a1c5c3158d849e2756049de448f891e2592653c367194d3aae96491a89b571cfc6d54e3b9c7645d48d44ea59b0a11b2751c9eb1bed39ee29995c49ccb3d6477f82c11f013986784803d1da938b634c85af230507660fa81d884e308d4138462f89aa18ba472c1f711c9087610e8e2c9917081c64543dba8760f6a094c03d0251397601f93d291af1b1c46b48ff835e23fa72cc3ed2af926d61f889b482af055ca4041e780da079a0d5c6c30355395e04580851cab00040194575847215d24ebc21513ad38d601d928a91e723cc97a4e2d8bda572a715c22f2abd389e38e95729c47511471b4e1b844e548a61ac23718690abe0d482ae9c1f4e449cc4e0dabd2336a6eac0a50152205a4abc9571ee51f161618f6289bb37541b1836928c633b2151c4dd0f8a0a8a702ccdd09fe2de269fc2ff283e390217dcd3f04660bea701cafd023e2dda700d47916fd37f65ce8ccb16ee4ac46684dfb837e2d526fcc2fb060208dc4f54df7a83e43a26f9c36d21de12826f7c313162d27464e8830728cd37a661e92751759326664c8c23131230ea64cc9e71932336c9f28b9893cf0c541858c7e91e7279c26c88f29bcf4c9c183831315dd007e00f86a4855f040415783509bcb23ac1074ddf8222083a6edce091f150abe13682af069d240e4818c2a9bb30bbcaf94dd5970e134c5c64dd19c2213326e6c359196d37269f08afc9b8b087c57f4cb59a262e34ab08cb49b83128408784e49b7b2d5c61c836718a933be6778b0c9b73199caff4a17942e1c9a6dad10b2a1136c67af8fbf1f663d241528f869b57442c64d86e70e4d) (ReplayFast.packedGroup 6 0xf1c216891312e21d2415282ed1d762d845aa919f1bfd0a962ad849b054a26dc88090fd134a0d2c11481ff110200d477283a3236a200c76c91cf0eea49ca3a4d009093626dc4d2834b045207fc4408035103a1ea47cf8ecb0e923e5a40ec36306d2281440e49b792064f4c3d749719f1e3e046a88e86836f096412b83fb02b20c84126867702e209fc08082790502170ca0d8f1f12e238c4216847112ba127c2548903256e042c0da9211140206dc30291a913fe12520dbc9b71f4a3cac7d08563036d26dea7783a110061ffc3ba88790c7a3b744db8f5294031f147d794ef07422804401835f06ae1dd46758a8519c249cc89c4a01a9de0e843fc88030b961dd47ae927314013d1e1af8357140938c673d847509520f240808af705de0d3448149718cee3e4c4ae84a9256e376474389710c1a3d5a6ecc2c31f1e3ca42b1944099630b047824b5385ca5072481c90316a625846ec4971a2563e024aecf1f093e078c1a6490392c2240c5a94913a14a078c25047499e8e1ea43b58f5912ba3e6a2aed40723190bbe09c8131222625c20acc27f12261d2412c8159064e50ac17781711c61056613f8101122617642ef89eb07020bbc3a4817104f20a041268741196245546fa855d060607f40fa815923fe40747184cb182e20934177874904ae09fc13c828105b638c40da8cb09c6336f47c349138e9209fc14083051226078409a9394922705c43a48d5889d7494c23742ef82e238c421685d90bbe1d2413f810104f20a042e1830508ee0bbc19389eb049a0964275852d22aa17cc2be83d125f2512c24f810b0c2a125418182c32722428c7c58913280113ae08085d90bbe27ac8d4942324be428c18194c10c52127a177c74902e238c412b827f04f2170c182831f2856511412c855b22aa36f49ef925f1f264e442758b9d05de2292a22c27f1c6250ac080874908ee05c48d4942324bd50ae09a82eca4bf36f4849c8fb1f1938c63a4847890c317b4430474984ae1d24a154cb19da23d247cc809528911d263a485d904b2095c1fd94f502e21d046588c77070251e40b0832699631d2421685d90bbe093412b827f02020a0424f8cb12126428c19389eb1c4618541814cb182e21d242ef944b093e042c2ec825904ae0feca7a842d0e82093413c827f0b860c146588327041208a409d83811c46455cb0886150ab603049c88e31288a3e2a718c2ef1b3132c60b887490bbe512c24f810b0bb2096412b83fb29ea1d0413f810104f2170c0b0831f2bd6078ca3c86252352125492f855b27221ab465882c31f16244c7e94cb185de25dc2698e3085df1f14a208b5312c20bbc27f8cb0a8f309546d9930f1a951d2623a817104b2095c13f8748a8df51fc65e493585ca37923a4ce7b07f6117c22b83c9078a040418292cd093e12a408584950c2a24d4a378d612512060481f8137035e1d22a37c2c328ab229461d4e3198de2d745348c3118d60d847184d3b8e6a1cbc39c8d3aa28f451c393525381ce494aa20cf8f1f023e4c74386811aa132a62d794f50e4d05c612c827f0202175c2ee8db502e1237661d8b7906ba32a20b8d45528821bac13f810102e2178412b82790502170c46e8327070209649c794699b2e3f0246ed467060a0c7c0d48f871f8623749ef5467826a16325b6c35716d906a68c093030352520a46ec8dd198d515e12b942a9b1f36146c75395a9964e52a2ac25902e25622a24d4ef07421fe440190c30eea49a476c8e6722f63b02a22d47f2875510618282570bc205c4a159395093e09fc297824d0b8651040f1908b27bd510672794caa797474c6f5908a82e3175c2f0825704fe04040b88259268a4f2c23c417184b2127c2eb85e10bba1b3c12b827f04f2170c182847908ea0fec9e583c5282246040b889771876316426988a482e312a416187c51c1a358409a88dd1f023e4c7c794ef02e1237646e835716dd1e36387878c997b2294a204a799c1e43ba46ec35d038a32f45e588dd14f1510e66383631705510666c925717b150fea4387f8a8772df445294d10bda2eb45e3835d167d50de8988be695332a6453e913114a514be386852e854b0a947c55395998e33cc4ed8a869bff37fc9bf5191a3224e526c7c3d11b1d50ce2ba91a2a7bf2ebc6288a6527be30e2a18c5ed025506ae0d582b0a8035004456942d84322d52a00cb7d115a5004a68508ba1163e1aa15c25907fd451e2ba85f49ebb3d748a38f3ca85302bc708541da3fe00caa0ac47512e30f2422f845712e14f063a093c0a7bf08849ef5413a33e4dfaa06d2b715ee189e31392e293ab04042ee89d4868f083c1a3923e9c83390418149d58dea1c5c4ea54018bda2eb2894c717225137366e68cd0a7cb201c71253e382a613349f0c70d27992b6656c8aeb06b62b6a9efc5ed26fd4f4e0d384f0906b10b441a53cb87fe4f2c1fd53cd8e2a1c7450b53cb878e11d29e4caf7056a05340c453c18bb20f2c9ef862323511f163e28f8c89d74e449634113822613aa9dfc37d2b2d0a967e58f4b1f6a0a947b053b78d023b626aecf851aba3d027d8cf3b279e3ec2413c827095d4e3e32386e7112a468a939c03f038a3d1a804d3bf1cca0e8c401877520123b249ce8ec2a0134efc73283a310061dd49db82c124e6070c7b14ec3a67a02fc04b90088f530e8c3fc880322121dd47a38ecf1da6))) (q (ReplayFast.packedGroup 6 0x17ac2f68aca81c70a04204827f03c2056414080e30812178c249827f04f2522c24c813510b63d74190940c90b748547e045e38aaa178486b858c881310240ac80e3291609e413f8281060a474c2f1890112064e4442d8de128f5216e7908ee9115a37ea2f1c15901c6522c204827f23a6142e2f08c488813038c0ac855521ae17642f0843109320134a45827904fe10242858325165d142e0ac80e304fe522c2e1908b060a4f7a204d41d00023d744aa8b2f27c606044aa8741063e4f2495b9205065250d4225840909ba402c451904a881341bc451900e81c709fc140840903c205642aa850b0756178c2d8827904fe10249718e7b114e216c2498281060a126409a8deb21464844aee80e2881305642aa850b0756178c42d88a704f209fc20484a31e320c840f14f198b92388e4818f868813056413f850b114e216c1d583b31cf615542f184992ad2388c0848409165d388e18283250276055c071d08b01c5216e45381590a16124c13c827f00021554182843707c6541465e94ad1c5a39ec23781ff040a499cabd8321064a0acc1d9885b09d6388c46c80e29c4704c46f2c9030a6e3e3265ec43708e9229e0ac83ab114d27561e385f308cd250e0d180ae914f09fc14089d503c2142c13c874102b21554a5685e3114e096473d84930b860c144a189b508ea2bec105921d0b5e0c9ca3782f529f6467a4eac50b04b239ec0ac85550bc652b43a0849304f209fc182804d093255a445389d5026a04c419384eb100a4f2c07149d59cf615542f184992ad252b424985c313aa250a453c5b106fe17244538d9a9287240c9e5894293ab0134000847507c62bec275822b1a4651bc29b9498928752044bb48a787020bd42d7450b800205642aa85d704b2142c39f8c9a8a1709fc29782570bae178413c8281000205642aa85c3060a142c0f088a7063e452c8b0944911b225dca2a84d3126a57ac9594935987e2ed46358c3122622d72453c27f0502142c0f0878d0a5e096412685d70bc205642aa85c3060a0c9c71188a723a636644528f1916a9229e25183e30afa504446c8d992875142e13f878d0a5e096412682570bae17843678279000205642e18305009a1264453831f030205f409a812f229e24d44ea83fd197a0ca41bf86c12722366c84d903f084e0f247e1850b2902412c82990572016250c415450b8a164f1c68e8e0d06c6504a65ec2b1211625dc7c384d3186127563c6852f0bc2000423a83e309d60b944ea87131bc924d60008dc71f8211d449a84ea914f17840ac85550932013413f8259049a095c2eb82810b860c9c1c08e23114e2cbc17990991af6013400083051f8211d417288b5042232f2a4cd47f165630342f691d0a92b134c62c549388d611a42f983dea91710dc23c4901a3a624045ab5487970e13545585481a09e414c340905695f72bec23c54798052045c2488426a8bb3614235544983c6128aa22d09b0065510687784a28f0305b43c0543ba8fe38c28cad1950bc550b67828ebd807a3b426f0cebd120130c66188de1187d4d861f18e3689d700041f184eb08e90f4eaca892d07a62eea90ac327100a4be257dc3e32429229e1c0852f00020c0c57d81fd03ea08149b081df114d2bee3c68afa9aff07146bf4afb8a5e15f457d542383aa07443f3541d830608244c5c0451315506e6e581c11af1501e2b18718a8031a0446653ed85ea0cfc39353cda4a611b29cad25308e94e3e1bf82b0977700cc9298bbaa6c300049a780c3236d49ce38693cd0aee20f292fcf87038a3b428ffc6eb271d33ae6758902892b127c7cd8494a39f28943178a68a243448495951b783a64d828cfc8d91b3145b640e8daea2ab11c48db849e9c03189424f4c0d981a38045694c0d89b23032013c027056544e684c90a300e101a603480eaa257134c6354ebd8386071475e4faf8dce1bac42c4f9ba93212a27cbc6230c4a3d768458db09dcb27ac15593ed22d53aee8b680328f031e0403e4eab82ba2a1440244c5898a2a12718cc5d24ae2ec2700c4d309b22b326ffcc5718ba299c06b8c3a95332a645214dfd8076010473c455d8aba385a6ecd257188532ae4528caa9b9b39ec71685532ace52b42374d2f81860324019412d81860324113812d25a933ae0249421165e041c1a546039cf638b43014ce1914a50b4a1d4c2d985a30e41ac8b56997f482465cc8051c2d32ae56d862f187d2be6655862f15f1329e6fe8c3895f7468c726862a950b45d424591a885df0f241774a059aa634bc1934a0187fe117c1fd49ff84560f2422b960d207d26de65f8e0d09a6378465c4971a1de4eec24f495da2924b323d4c2f305ea0d1c4e3820e8c07180c96642eb85d637343d48ca6903b0dfc48147a986520d8417547498776357a1d1d45d1c0106de2568d0682e33e3c7c586811f25056612b815904b206dc1ff832102e209e413f8281074636f48dc89a5281a07821d1c1b704fe3e1a152d5f706ae0d9457d41b782b20c8412c824d02e2095c13c827f0b860c140db93df08f20a946de91b905da2694852895c854b19dc0808daf12e2156c30191a91d56127c6ec848b273106de0b8827f050206dc10081f906fe36bc0ef8902836f05640db86450d321a742a9825904ae0fec1dd83250642093433b817104fe040413c82810b860c1430190f50b5e32a4694855b13fe) (q (ReplayFast.packedGroup 6 0x362c12f85930a9a37641fc8137025e1d044d384631c01269e3a08133000242b45a989a71f2d37663a091549b47166c3534d8b800208e4128824f04aa463c35383ff07f610ec099857b1c2e17642ef927322ae4f049174d7b9bf60d1c8c84d398c8e1b9c375943299eb25744814bbb9f321c647e2494f9bc2253a13dc20104f52e9e156941897434b74166434381520d0a5c2c0c525c1102e3378b84800f00dc01d8ecb00e6423476c8ed107de127476e84991da6182c0028035218a0ee42158ecf1dae137c243874f0006001caae8edb0a3e146440a840a933708dc4cd49978c3e265a571c2051b452a163768cf484f707cc13d4435814610d236fc3650dbd26366bd92f8918b020c4c645e78bce17a442b44c588e21312245c48b1b1510ee09983ab087515362a688138b2614f2262cdd9177510ee13c8281026610eca2b85c30002509c24f84c510262b8a262ca85098a07d41028207214623141fc48139b3242543148e0f1bd517d669c8ba709f22e82038c3e900e110ee09985e10e8209e421b815908e2170c0008ae30876022c0669453027208a48b6849f0bea2b5c0f18f6b212a240c4bb8f792722136499545f58bbe17644f58eab1eba17d4409443b887610dc21694271f36127c09d90992146250c71d8d990c2a425276fc2cd165e425273ec2cd15ee42526fdcd9f25092b8e9208ae31eed286650c92e29bc30c64a6f4dd987924f326bfd47f0a21309e0fe82052851099e04a933d184e099a69bc0191a6d358e09c8131006534e627f84fb1a71347615a9249056532ae6f09004995304c472b4ae392ee527c4e88dfb0446495a066c0cd009d29e68128edf206a40ec6bf903690fb367c17f416f82de05cc73e4111856a0acc08891608fc301cc106478d9bd62bdc0a8887c8267038c09941fb847209543f0413383f61e3409943979ac65152099ca7912ee1c0c1cb8119026639ec0fd85c300021cd46548deb15c6225c10e4ae395c6473c11188b499530a0413c89771c5a170c4d281a51a3a15340ef82112bca22d253cc1331cf60e5c84a8deb1c5a00040fd827925c628642aa81a524ce572438a828115ee425408490a30602093c09c93c893a33c644bb4397872e07ea4d1cc6118760d6c61748b5914a37645d642cd859a22d44d18efc916b0b241638f10859b3dac7bf82cd1df504ce07181328f1b00041408135044e27448bb92f30a5f02241ccc08300650ab6386939e826707ec09981a3811a4942099c1fb026625dc39a81a30502170c81c8119009a12642979099214613346cc82ad15ae32aa156cd991b8e00041808e0b047222d41088a78826707ec0d1827925060a042e190950732326492092b702660fc41f7936107021e3412f8c0d16560ccc9b982390e52353a0d1c1fb0502068c09a8279050232a40d181fb2506170c29790a312e2403a0d1c58d03f504ce09982271bd64adc15681a303bd29e6a2a89770e6a527c6fd8a791a9e238c5d65039873207ea670c22314c532a60fd82792506435484a4c999ee63f241648f8694f32b9c92b8abe88bf0fa4237441ba07240f4342868921090d1e4f5853d1b0a164c12383c70af907ee20d80e3193242540fd93df29f609e453c84a283f7106c071909519c208a464c8381165e039402681fb0a4a16642ee825f07fe0fec3a082f705f211d4654845f068d07ee64c80e3083642540728f5d19c22cbc026838120f639ec8ca8deb04f219cc9c881faa0f7175ca234e3184465012670c08d08363264071908f228609e41409095021204dc83d8c99011a423c071841b04f2425471892411eba450c00085c31a3a45848d18ce09c633264046908f0836038c84a8109050209e48a181371c6241ee2cc8555279138c664c808d211e106c071909524823d7413c9143000234742eb91612346308412889b70d05347673d8741295a1fa46f54ce19c1a26dc68e8bfd22622e6220dc5c3083651fc6b18e308837038c046818d1932038c13c85c312ee106c6708f76a0cb28641a84ce1811a450c00084d319c2579220dcc99011a038c14082790b8600044bb9065083616642aa85dd0d0641ec1fd890313fe11d220dc151011a038c0c782110e6a170c000827905024194288884f10fe450c8e093cb04be41ec1228475207e02bc20d93c71fa54f2e13c85c30afe09442fe8c211886175c9338961299d4196046914300021a1434484d3025e04dc8328ce18b3209446705065a79242149b08c5899c34f646109267126932660718c9904f23384a24909499c3425467081e3165e013424f50299ac23dda670c08d031a450c9e54c998b8608742e1897704f2038c000808d031a450c9e5834b19323384269893523464812670cce120513266071808d031a09e48a193cb069604dc09791c10b8625dc140800119321a1434484d3126a468c481906520ae166412883e9268e46fa9efc47512ad468e8c3869523454f2e57b92b722c239ea9e4c00107f650541ff5215855e1724902c9031ed50abe15a82af0565467e12893d8a01f0bfc10e500b848e0c027aec5931e43091c12f4f19a6ee0c6455f4ee996aa0c645554dfb98860c645734d199c2e097a68acf8b281e3c225c2c3cb0991240686b81e0843b2b7c6118c3b1762087462e43a3874625da453d50b064d04ae382812a91471f449f544fd9a322e1427e8d148813) (ReplayFast.packedGroup 6 0x1bc285cd33d10ee568a6c3d5e50d121a147f14aa78702458c1934a35946a2a9a3d4c7a91b0d26064c090eaa153078c98692c6a10b0364b17507b909e07b48ec49d5aa9654c21d6c40d08824a744ea83ad226506a60d483fe85fb507c17e861f0a7941b62db9286a0cb168c13445a9807e16a281ed4cd13bd40e64ef91d523d137161128dc4803f1cfc14f85d5003d40d618683131845369e3878da69b174cbc6c550258b2a468280dd0b301e1405639382f511213fde93785369c93392423c498b80ca262a6f0cde11fee41b2807c1ff184d0dee1bd837718f90f461e88ba6a0130134aae5005a9922e32801d23b244249c27cbc70d2c053d7e0268f18860732341814f4780ae3cc278cc55107713ba62f694f28ae73a5c0b68f0c88c715cc231415f80da057a5c3cb8d170e135c5584ec38c464b243934eaba77a0d2a6f0c5610ad2400a310c5630485130e26185770c4219d2616cdbd22d61bca5b6c89507bd1bce61686939bc20d8c5b645bda2fa1a4a276c459015613b44e343498d821bca054c0a9138e16f41a44e83a8863122724c1590bb21784a824e3b90e2568a68dd4851fc9064668d81909c4708cc03780329c1304048324e01a99e3332212c0ab084913b627684269bff040472690169bf7187c0884de1a9222dda6ecc7132195285650a8c609bab0c1c18a8ca2984b44ac4bb498993123092198c33126153536af68f8e99e335345c184fb19e1373619895089b6b38bc81f818a9b4314dc7244d8fa726477c337914e9b17482412f4cc18a8633026bdcd7b1fc2151c7f14d7b8a8615047f24d5d806e355a699c8ad188533d64568cd099cf3a0c74883351d15330634086388687083c6ef834286a707f41b98353046a09ac7174cb19ebe32c47c34cbd837a134c6998b8698df17dc9ed49f3844a27ca613c205022e494a5ddd0e105ea56025bdd49512ed2d4e66091fc95f32dec6734af3805212346e841b19c6e06c254cd01b12352a569db8edc93e7088c4f9491ba71e246a53cc8bb09e129a60e8813a9437135463749ff86d64eea4f2c9f106e527765798b00936f32b497e455d8aba25da4d3c27f00cd250e2798536926b020c96a48ed89a62a522bac575049523ae34491b48c33444c50d4603900a502a2e4c34b113223b22c7d2ef157515762698a688a9b1c9c2be913289fb106c64c897683f704c40fd443b9dd225da177cdd5207d06a622683f881af442c354858f0c7d019e03381590756035a099cc270995035e033815901c612742aa825704b20a0400081e101ae175c6da813307fa47fc1c095c1064d04ce03380e302b2125c000825904ae127414081e101ae175c9a2840b0c8e15546da86e7060a09e42e18133064e04440d4914b09e60bbc21d8f8b1f1a4e7434384d3172510ee4db8e0885df25dc49a84d328a904ce033815901c6000424e828103c2035c2eb86470aaa0d1c65e40d7a2da180a033c2ef07560bbc03383e70aaa0fc40468047010a093c14082790002035c099909f093a125c0f085d70dce191c6bd811115ae10ec2778a78887746444758d85279a3a94102947881af0bbc03383e704b615541f88047049e0a0413c85c3000257ec6d18973215213848a9864b0c8a42e4233849d055e07842e48903213a37fa033c00100ce04cc84f85d7268a34e42c9825e80cf0bbc2aa828104f200042cd93292bf6368c8a98f1d093a124c71695871cf60ecc0f08067242a07840c691532bf619a44148e0b10fa108448189cb25d640aa033c2ef0b364ca400095fb1e3a124c2aa8da3092e38b44b28281093a07841d9818d1cf6561c12f915304f2170c21d8e1704960abcaf880670b9237344818f8d09fa56d406b8a98887707848a995fb000219a44148e0b10fa3794210c2a928890bbe177843b0aa60a0413c8001084217842ec89430aba094430c818d2382450c09a8137025e33d42a68f868c33000421d855305de10842f08df50bb2250c2ae825124b615fc96686190c3a09e44ae828115ae3ddc7b58cf521460bb426681191b320ccc7a38b2b181a34ec11192e915f1250e2f085531bea4b342ec828104f2093c042925b1286023456b8cf51ed5250e84c82ed1b42358c0fc8741128610444ee455d84be0ffc1fd84710ab91086177843b0002427c2eb84210b264d12210c43b05de427c2eb8553050209e40008d3904be023404587031eee269c9a28647084237ec48990091ac2126c20544218bae35841568d8f244e10824d3c703072d0bbe177824f0b360004afd843b134e17648c1897307d600048c1855b0cee2eea4d3c2ef01160234127859b26520004afd8f1d22a610ec2a9828104f238b473d934709c20abcac385c90002154c9a384e11c5a170c4d3849b201208724d3c0012bf6269c4f28c272bb927965b8846b2132388a4d3d01507d64264440c9031f163d5c7948f83066a3e22270cd9f0b590bbe2cd825f07f615ec21d800105de17648c142ef8b36454cafd825f07f6385c334918f07fe4ca40008f1d08760a0413c847505de462c5ba89ff27750bbe1ff847507f60f142a993472b0e0004177804f094227949cc887c85df280422583ff07f6000424d82ef2ad208a4440803512663e342708ec91d861dac8848d5c8877368c09985e10875153621683e9237d10ee1408da3087602348a181330bb24aac0c682790002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204a2edc7330e5a344a00fc5db10b2203c00f517da3f623ea897d0970a7a091c15a402584420092741c9a7225e3a0c6638cf322fa2e0c2e19436a2fb131414084049d0745f40ac8355198e33cc39d85c31d0613141128a8705022f9c11385ed0bfe220c06c877b214603d4039818ea2fb10d4741512f998e33cc39d85c3150e0884182838b0fe221fc9918be69c8b089c95e459581ea44bc20141298c9a165435340fb81f63914094516d8e6a1cf466751558446490c25b513d9f8a15147cc4d2ba27a1cec3988d2aa27b33643968cdca2631b5c85c5031a2a657ec2e04011807a0ea44018787002216a2817c03d2b4e06fc008c01102451a3e02b803b0a9238fc2b187f92bce4d8c29c8d51218617e410d868f22f540ae2d18e2a95031514540502784b609640c64fefa1fe44f270ed5d1221a4d4a14dc68902e6459a0d5c29b0029009e0f18027246606aa56cc2a515b1379e4338879198136860ff81f703b5325678b846e83933fbc0e49026990715ac956859c98e7385c64a49d1a73618e22b2c7f910061fec86187690ac920762a485388417082c05880a08417274412b820b103a31cc4e88c830e36080424c83ab1bce13cc38d8713134e1bc46d0420b98e62744392820b0872379c6728afa9bcf081c1c09127064d207621e8c731906371c103871b0e4a1c4c10087210932133437884f325f204d440e890b11f63872639c9d119061c4c39082590d412746641932513a2320c103871b06fe1c9438983810e4212646e384cd18e6023409a843d256e242c84a892898e726346e349d184aa08e412f8551040e07e40c790f71b8e320c38d8725041608043908499099a13cc97c8c730b260eac1f2846d224a2554315853d0e361c9414089d09913379c2814c838162127405046b7991240c481586d7205d145e28d8517190519e633c917a85431adc150928ca25725dc614830f188d43ae29e8faf848e30821ccc5531f5d04b6000812c83bb089c000808901064af20d0c227000207740f0914b013e06840218398a17b089c09a83250316089c000836b233645dc0648e2e9bbf33dc663836518912a560d2940d069529a60838a688f532a5476a46238c461ea26d5d5fb1b55284e166897692f7042450992b685ef08cc6ef82f712f600ca814c8f122c1397e38682f5123530be39d8377061e196498c86e296df276c52148dd91ba30bc5b7835716b130be1ac8363185d270e8c289c29bff02c493f4db9a7c213226bbc1f7040a062a544ca8f09a62a226a3cd9f191a0c0269cc9fd241134b60e1812499ab01941f3808e971309fc84a4a81a6c6002c71a427b8412017c00b827b03a61f9a4b8c4330ea50d8604a90bd0ede21c499d80bf06c2568a262c5e31eee019c4b88db9098a030c06480cf0a160dc4080927d0dfe374424680331c460f349ec8b8892e3142c1b8927d12e1274613b85c092e3131406780672bfe3582262c9710a16019c1b8810124fa369c85181e12bfe04e4098849b1c8613346b092f9127e13149de828492e3142c8794877812e397c43b92688dd70fec22b83fe8bc7178c56b83710a1654322f1c50b06e2040437c864f24fa192c70585e3048e393437b86eb019e1c0a462c9d126ee0c541898ad28dd70dc4285927d086a04042c690a302720bfc21089708bc74cfc85183008bbb19a499f90a30b5914c68f0913a8a1717844d384790502163413c92830a16093c4d392030bc210d40ac85d70bba170c1b88101008a3a8c95b909d0439142e1b8810100ce178421a815904be269c23c8d391932142a21ac435134e178a21ac371020243cc2ab85310dd6033c06487532c3610d411388c5224d10d6375837121e6033c2ab87530c96125c298961b24fa133421a83e30b1726347e0443586e214c487986eb1392155c24b8e4324fa191c6d380cf0ea6019c080843507fa11b48928277049e15f47268d2c886b43cc37584971c860dc4298961b24fa1334067864b0c5a351c21a8729016226344f98511109e215485887f50b1612dc06c8a810e0646b2540ccd519b64ddca5f458ba93e22945318a811506162c5144d478dd6033c1b885311392369c57d49c784ee4a0a375c58d0a631274879406786e2019c29886f888bf117c235453180ce0dc429886eb050a369c2c690990936390c4e3937d277a11c422483e508d9271e1b881010a62164c03386eb2146163493e82850b360964128830128ce4d1409c8ad704de271c62990288dd709643754691a662136434849c789363742375c37100ce49f4128933f0dd6040429880c30192033c2cd8ad7205223ce37f8af31aed1bae1b881010a62030c064808d1c5e449a298c64b0a9e16742b785710ada56b41b885312146519ca6b810104b24a1456b8f768a63033c23c80c30192153c2ce85710ada0dc412c825b0dd64cfc298813519223dca298d61b0a620772375c56f0ada089c4798fc080cf0dc408085dd0bae351c37586e700ce190c999946110b215b44e381f92b79190e32191849a8f351c06481390b19351e6a383710bba16446ff4d4786e217840338f1902b211e464c82810bc20dc40338f1902b24ccc2b785710bae17742e1810121464a1412d8d47044e0872016c70d0059178e21e85e2a1c31cdc346453183fe068429850d58d824f52865d0a7064d431637890c50d7a1aec8c250c59386) (ReplayFast.packedGroup 6 0x40470945b1ab5e38b42d846e787321b9c3ae45b19c26153c999853d0b621d72068c0d102fa060441d47d58aa215c42ce46af855a4bb214cc2990d5e1f52886c9a704da0a1287ac27f03c124d600b80211269433e371943d1abd4286113800122ee4b520d0c135034141b61109518933f00040438081133d386e09a8e1a829f04d4ac68e1b029e04b27fccff900f940668c29152a02b18b48bc4f1da5fa01649f94ef384ea3232761c2572119385676e81c11fbd02861278e4f011d007e050801e8573028415c42f781420bda6d5c0a11b550e660508398924302844904dd98142508a052c0a1014936e60508db89baf02848364dd3814240525b6c0a116d9188e05086229b9f02848cb4dcb81423b0a6e3c0a1221d370e05093ec868702841a142ef81420bba2a6c0a10a993706050932c993b028464e4dbf814247fa6ddc0a1228d36de05093e29b67028478e4daf814243d26d4c0a126e5369605093269b2b02849584d89814246726c0c0a1247d35e6050929e8b7302842dc4d75814240622dbc0a10b6d108e05084229ae702846e04a178142285a6b4c0a11ad12a160508a84964b02845924ba581422e9263bc0a118ed1fb605087ec93b302844ec48d181422342060c0a10181004e0508012912b028444a4891814222422d7c0a10b5d21d6050887490df028443748598142216241dc0a1107518960508624905b028441648178142205a407c0a1101d043e050810e8fcf02843f347d381421f4a3aec0a10eb907be05081ee8e4f0284393420f8142083a6b8c9a70509359e02c85389aa302848a0802924f5352e05080a504e50446088918082df05bc75840e781ce358a65dcadf060e2bc264bd0352b692a9e35485970c7d277605080a51ad1267e0508227133d25564ab93411181253e33392ce897b0fec26784c9093212f2485d5a10c0d22bea618cd68553006c1548d3e90c3516c5d6444f8d02113a392d18928b91c86238844880230704008471b81421c3438a871d06a24dca389ce17100a4632378d20902ae388a33cc6811e21150e0028d8089af4cdc97884d721b10e060268b2e85770aec1638ef886ff0134024844884ab0df443042079b0e57e47bb42018ac619e20fcc081010e23c2038c3f500e1077e4999050817332ec71140a183be080405c88af0142081c38d837f0e4a1c4c0fc83810e42062c24e81351c2a25dc5d0827f1215077e10088af0172077c05082550472325c66a825e840302e445793288173080412b80a1093a35e49b38d4b0a86359ca0d825500ae02e46e345438142077c2ab89ad1b7d08066eb88af1b9e150c12a856304020284116871b0e26253c6e98dbf0de2372c36b8955085636ec1c985a10a3e370c9a48da50c1a433a4aac1df19ed253e0ef80a12aba36fa100c0a1009a011c02588af03be081c0fc82011b8e06248b181db200a02840258dc7115e458c390820703f2011c026818903be4be42668489076e08040ed894f08f236224a7c8af1ae235d46b986810d0d22be0ef80a1115e36fca458dd2915f096c4a7857f03be02846b38dbf1a96001c23c84770856112c6e58dbb012e4de42d0881922121dd443680bf115e506c24e8dd6929f028487b8dbe895f253c4ee8b2883bf077c6df420b895a36020efc9a703be02841f183ef07e2095411c825f1b8e0e046e78dd31a9636dc2a0820b1af236540b6933922cd082e050849d154d077e050820707e207e40c4820b134e12bc1bf81f90402077c6ec89031b5d12be0fc80a107e2081c0c4849d134e02841f892ab03f2081c0c4895507de1c6c1008d51095e1a7a6a8c71b0e261bc2257c207224e2a9a106c081010e00ca050c4af1b9e028412b820d1a9502860508da8841b36cc257935d1b9e01cc10682550ac6015c1c08d51269614e2050c4af26ba36cc0508255007e371c33fc67f21410836257820d04a912be12c8db304aa0e046d4825b1a963bcc6df8dc725563b943af8c9121b6430c1f48db7095e192416e93649de709646d483810b36411412d825925551e0601c87809b03360499a4eed88ea0eac23b479fa4a611a23b8c2ad1ba102e601c816d0f3d01e601b816d00f102de02b83750d0244344664079817201e4005800d0ee202da05cc7650ec61e0c3b780b9024530c68e18122897312e46184015816601d400a4ee39dda3b8a778cef10db23bca777c449088e11c49de4eed9dde1b6477651df9a76143a8ecc3cb07f50a462f68290a3ab0b6416b8305252546deafe88050569410e13d92c4a0530404814427b841609ea772c03b26a52bce00d8af2891f14b424748d38416234a3e7c20b0f9d3a0e2f08e829cbf1c7472f4cd5808e33522f1c3050bc5231e0e9820b118d38c61128e30940b37d45024ceb86aa33aa6cdcd852085265e2a7899690fb507c43e453b8a763b9264ec049236d1fa608087e893470dfc6cd44d1993a1342480c7531201123e292848e904f15bc96f47f796a6268a25ed23d1c3d0bc641393ce818b069c000924f249a103468887150e161c5c38d93d3098e1cbc23d8489239e2a34681846f04460eec0628227097a2c52062cd0308f60004065929f041e1fdc80680c5162a076c178849b0d42343a8e7c1f70196494a8d3c3212c01468e3c98cca94eb0c1c53a507ba0f6469a8cdc3250d4d46568868374a323044c22348138b32)) (q (ReplayFast.packedGroup 6 0x7541074b9187fa10ac1fd4b8380824ad2271caff1646138c58e49fb84ea170238fc227026a4c421d3c0cf0e3d0dd639f89fa82d705ac0b6904080bb01741d383748c4f0ac431382b496f31c9c19f886e96df09f4b0d4b69a73a087a5acc1c1043d2d0e11692989567011c0328e4519a92a0e407889507f52606261849e920b02348a1482ba0aa209e36b90508f0b119c235882702ae494a3b9c7730f0a07046184743945213645414595844616521c9c0d901ea473493a411b82363b1c12d83f108724c54353820704fa284a08dc9b51efa2d0c55984971efe3de436b842b1ee2025c058890504b60fc455984971efe3bec01e86a7040e046c2028b8c8237096c10386a708563dc41c983f1049e3c9c1168f7b008e023c0288b1710561d0c08d898096872acc1f884970162096c482821f1eee1a9c20294ca95673bec0588ab3094624142ab93c30856011c1f8803d049e2d0c04780511ee20e4c2d080971eea3de479380ff1b3a08b491b4b4382c23dc401e8f751ef203fc1019598896b03fc25a4ab3936a3df253cc03d2699290e01e81c1096916c62d886471cf5249e9b792fc8a430004290852b1f5d1d6eacf875b21b1249634b85b71c251e2e01f803b1ccd1a367428e211cf117f618b8cde8b67420436c90828a4730f4580830919010b4e83e927c8427084c18b93f0843f148c1698b93043e2de42698b6f172d148e5bc85fd043d0b4e5c1821f14862de42d98ab3063213644ed8b96843f2e641698523156613545c986671706087c1828b97124a166c5bc878b2a1222b4493864d076212a2291c21f064a2e62169c2d3148512fe290852320490b4e10f8305172e276c5bc421f972e0b4c559868d16d22de418684bf0fe6214410f953b1485087e5bc82d315662e5c3468b69061a12fc3f988511706087c39c8b99124a13545c9866702524c2c28789278a6e53e4244840b22651a365bc868d05a62acc452831316b1248e66291528d1b0b4c559821f172e2e6426a8b93170638dc402928f29f658041dd847b172a2e445cd85370d6217ac980949d2bae2122169cb971732290c169866921a62de411c8b430bda03644a388a1223e21ec49989df0e7e15fc35442d396f22da4169830716b10b4e5cc8b9717062dd42cd811912920b4a329c4d32a7516ce0468b790b66248c5cc45b396f216cc2fec31516b116ce39b8a4304420e2c3f988210b660eec1e28b911abe2e5a2d9c737148608841c587f110fe1fcc42887ef1126461c00081532c464acc38e8d230f462e5c8d785370bfa15fc1fd849707620ecc8bc8ba70b66451a2fec6530bfa1a342e1901492472e5c1928a7910aa1fd4521873b2a3e23741aa8923124e1de45a14a799486199c8d79247261614da169c93314861b8c3f787cb16b22e0c046859b233618b424e82d307f60a4c8c58d188f17166c08c830506420c945b48b791566050c3c58a791566192c39f954109aa2e4a53cc32515662de408c8305148634dc499873b0c5e39445c985370cce4b3c244942503fa29e24f7c1f313dd36d60008ba70ade4482105c561041535461dd807307f933e6215846e991b5384a678cd896d7008497a4625a0364ffa24ac49f0c4a12522bbd16716d50f5e2bb83d715e600ca552c05f08dd133e2368205099d292609a9162938f00640108921011d034602480d1269d234e46990428ce3032402744b584061dac9a643d5896a13fc27d8aa4856725dc2698b5c83ef061400c80210052029481493b8830b1bbc0c2836d277637ca0c2c61f06da0acc0c2916705f21bb43748dd31c86097c0fb86710c3e0db4159818522ce155c37686e9105208dc5248dd3056e006c87793bb04ea323420783d52b52271a0fbc61f06da0acc0c2916719f201cc33885570dda1ba441482371492374c8778805056e008c014801b04e207dc9e1840f1de533e61f3960e83ef0d5475281f71b6a30345958333160651fc42391eb23e119c6376861f06da0acc374818522ce19c44148dd321de201415b80232c2e4eec13883e11aa23bb40c68073011a3f04494916d151233e465e906899f334146648cf9062a243a6a8c36d0dda09c41148d50830b09f42ab861f06da0adc00d82371b0a585c0148e1920ce1bb46a882b321de201401194890e3a390c086827121aa0ff49d88185045143562ab861f046e361477650cb95762abc18a8aaaa0cf0ee477684449c87187c1b682b32776155c3768271046e390c6c2825b1aa2423c1144e438c3e0db415986e90dda4eec4148dd3150a0eacad490ef100a26344e3c7031eed1e3620b844484e30dc413843d5846e27ac20783b9094109c6327864b0c3e271c84c81e1214a4eec3c6849b093a390c40284c503c204e494190d50842008484c878d1b4e49f40da82370d9e093412b825904e209b429e91b1079e0f54223917720cd108611b842084e308dc865857d04e214f2859d0b32a75271e4e393bb21de10d42505177826a4be283ec28128ce142a833c47520fa3b9c837887720cd15e62bc961b1392267a581cb030c6f135431b51678dda1ba43934d3f933634fa862c73f2189458e70f82270312076c0ff899e8acb015c2b18564a28f13ac1fe514180c24b124d2d1b9134a36f2887c6a30cd20ad2709c54f105a14f2496c56f125a0f6261bc54f0ade30da373c001207d16c62d886ef0dce) (q (ReplayFast.packedGroup 6 0x310c1858ce88e1f37544c446a3ab862152309c59b07fd183e6958be7198e2a1c6798ddf19ee098ca8f45f3827204dc1828045009a046400e821f0b761c0c2f9859b1eba04a41ff89490d4e11d4695893309361bac2828965152e335c29b8e508be704dc38185bb0272469c6ac45bbab6a325c65d45a7881e11e22cbcabb06262dfa2c2c01d0032005c6b1451b9872314481e8bae890b31344df4469812607c2203c7af15050d062f0833084a719a42cb87d284171c545228da905fd06be7f784e4806b09b41a6400787ca24b2001c237006a03dc24e82531dba094c0d78341080e3b4c30580070896001476a820b1d9a115c76780031dad101e11b803509090d0601a8237089606bc20382531cea001473884851cde0d0473590fb198611a21a0c44b08ae0d02242c49901ed094e11b844b006a06bc20380f7000a00dc74d8e9704a60f8c7498e8b21f620243a7846909323a42234c60b095a1212129c035046e112c0d7840701ee00dc74d8e9520123a6436b84991e3e3a446c182531d1a10ac67b440781ee15fc5cc800709323a6c7468e9504a63a421a0ce771cda0d04739434782fa060410743419cde094e3058003800a000c26f84870b4e101a0d7c1af006e3b420d7c0351d1d03de3c58e89006e3b2a01ac25701ee08dc01a8107021606bc8c983f108e20fd48a981311292250c12941af846e04bc01ac001035e095c07b8237006a494c234834702fe05ec1a087c119c61a9c28d806508ae39644ee85c10b2e36d228dc0f704ae0d046718035046e11a40009253068e38842374341806a08dc234800124a603dc12b8347102e07440d7864b0c8a126c326849d1b0a577c129851b0eba39641a0846f0b76246228dc001093a126c8a98584868f0004929813b1bb2023c01983eb07ea1a9c03d812908de126c322841d2b2a0d1c3f6446984b611a401a8001035e095c11b91530d4e192c28d849b093a094c2c2c0811c4225d422385368a3704d411b4469806a000492981af04ae03dc11b813b04b6093c8a986a72bf6126c32686451c4a11a41f584711cae11bc67c841d22bd11a635386450c9a57ec0478065154a33e48b8828484a7282c7cf41af81ee08dc0d78253025e464a14fc73f053e1c9a129c47104a506be12b80f7046e00d40d7825285df05ec8a04253934e11e20d7c00124a610b4238825308de2a9412d9607011e00cca848135102e06bc0d6837304bb240c849425380021c7438785f10be6460c12d86a281ef03dc0008237006a166c04282571b46454c4a4849b093a25d41fb83c7230625e472b8d631336041c4d3869f2ba611246f240f7846e00d400080f701d208ac04740f78002094c032898b011e03dc17789210c9a37ca129c00108da11a438e870f0be217cc12e8aa681ef1a9c000825d19c611ac23689c700ca581c72c80f7229e023a11bce611b221e84846823707e250b211bcec31b221e848468073000a000c01a86771952454c35389e30aae125c32583b914f2374c01e8ed71bee26646138e13085613bc76784df15d2206440a88110eae1d3c4328d7d04a6120c762851b0c1e184c25584ad046e234c1278ab300ca2db47608729216a16141ea962104a9384e75e8dd29bef36443d0908d1ba600f44da8ed09ba736443d0908d1ba626d47824dd3984e3c1465489e30a8236443d0908d1d861a9c7858eb91df600d42ab83b9092e29e4002842b1e06080c431824f2ba23bd2654c25b2119326e9fb85f10be6460a3ecc00108ee1f6423c4c279db600f47874a799e0e00f476949e39e1a00f476c48d39d9a00f478047a19d9600f477f479f8ac246d230ec6691bed14d63228d850eb902e69ec80b90dfd123e97c8f76891b214498044678e6214d219bc6b3052a0d7c19b445da6e246aa227c8d3195248a202fc05f1f0e0fc423b405f889e023422e844f07620f9c1f883ab07e6011c080846708d208140ff805f1c26093c12b84970c3a19148a985ad12ea309c9be8d1c88d311a44f1846c88cf113c7c58101008e0fc41f383b1131a55c4855848d2799117622783b107ce0fc41d580470202127424c845d08ce123c92993cd1d4a17c409d941726fa440c6b8448f8202011c22783f107ce0ec424e849908ce0eac09881090b6a3c6c6b8446788ce1e7c0848f1688bb020c09789210f3d113e22784791f0d113e2478dd31f0e10ac2278aa5008e023c22e8f90891f3e1c21c8ec888bb10e4215844b1f0a1e846e98101050a0bbc77e939d14f1113e6e981011c863614a358f8708b2123c4d685f108ba1c3c38e8e45093a12647138c9b0992113c830905d22ee23ea227c499093a113c47d91771f15113e831904920b6113c82c4e4583c2424a721cf87076a11e2710c0811241384e12d8257142537ce3eb90ad08d6524ca178d849ba726d47c344b59dfa4144770904b1956413401e84b48c3b4804234861d0c3e403a467c433119d3466052828494271a0c3538a1299f357ec4b94c819dfa3dac15e8f56954b0194552491d88ee11e4208846e8fb3494c67c47d7845635da263c4c7123914fe0b9868505ba0c6c3eb87d90f7e1d9c29f93528f7350fc71f479b8f361ee4147416f9d6205bc78a4921924240fa044c083011223c2618d16907f52e6e3bc953a90df1c3438a871d25c621ba5ccc42b2a852e5e259903a972b11d40d44b9383a2) (ReplayFast.packedGroup 6 0xd3c48184b490b7038c0ac849d087a3924000849710b61a7434c864b0c8a36bc24983b704fe0bb47e08cab096a521c4818dd1236e226242dc0e302b2125c724885a972b240c02f4b7f9f823a3c7828fc91f8a02dc7984b7991e20d425b6d48319612dae4528bd6964b158c8da4b238aa20f94a8b4b1f963e192c071864b0002270c1b8901693871af435d89c2964304d48644b1f8c9643ca58ec5410b112c6e1b6916a829b497410f4117829a045a586d35122862c9257fcefb1cf23bd47728f0895e7096c0c645af84fe16ba2d8c135117915e609a85788b5f269c2d8845d0d361a5c2d781010b2209642a7863e95e34114574c9a51ed516c62f085b095bf078c87793d91c1d29be65686488e6f1cdc18a8a6e90e74474439429d934e0a72439c21709f621ca564c8111ca52aee3f988170ef64a8a559d11f1bfe0a3a331c021083a105c5ca462b8cc618aa53ccccf06ce2e3218cca9109b2334418c8a78954b17ac39c92c084e714cc1558272950f060411446c38d861b1c80c4a27a3264b146ec8796939b158c2b08ffa811f023c5528476939727344e541b38366004a3e2c6a712ed1c963928ea48df709648cf42a7854e0b5a31ac66728490b2e9898f72857b289c16582bc889f2284930828e858704d45ba41d78a56364a0adcaab09fe2baa04ec24d0186075c0808c9d019e030c54381d70202073c0e9813501620c1455d832108ea11e4225859b156645cc64d8d63089e02744b9815b07f612741d882771fde2a54a068635058612cc7e946358c6a12cc88090fd1f1a22b46b694a88c6b1f143fb86fb1e5218d44f983830fe61dec72991b31f052aee06780c3150e075c08081d3026a01248b98d63089e0c9c9ca90a6941732bc505409d83ae0404024809d24a6327454b4ab385a6542254bc47508ee10e41fd4a8784b2075c0808135150e0c8412b80c3193a51a2543c1d703a645cc08081cf150e1f9c6974a87826a0c9c12c81d70202030c64e83fd1f0e09dc1408a952a1a46e2415c82b20ad29e64ed8d1094eb11d4a7d8478926b000449a4a2d82b20a1215cc61f0571062609a82270312428406481d894334afc90d466d8cda0c02505cc4306b630ca4fcd12b24260c1c18a8ca493c7115c22349cf9eee398c3c595bb0e1d27262998d490b6d266620884710885262e731878b0e1e17b49d34969864a368a47cca8508b91b3636687268fd3582475546c98a4a1fa2294c6c912d1139e1b484e6897f14a425f415b82b64a9204dc09b11f114ee299853a8f4336443d040358d9200d21bac64b06e926260c28df4928741f41384017802e2daa154c029055100be0178af28a430c7c29044eb846644ba07dc4eb08f1024e04980fa89fb1a9c27e43ad88e20eb249cc355185924b62fc8c6e9237088c8e248f9863e43aa276c5b709d923de0808a1881af04a406b45c98202172229dc5250a7523d611a8dc685f3246c17c8b7885970afc1658ef8857b3c447b482bd144d1fa6299861f1a6911ae235871724211f9613e92888bf707d41028d808b5747344be450b8fd202260449142891b12343f244678ac2327a11dca2d15fe2c7c11d8b2308ce08ec5918aff06ca2b7a233d1e904c62b2211dca2d0476131410f8b1f15fe1cec56f836323e61fcc42884670b5635fa233c467161908ee57f8305235a1fcc4288b1f13a617ec10f83710a161be45168ac90c9608ea2fdcaff060a46b43f9885113a61fc443f8b1f0e76576458e86bf145a2b2499185c31b0608ea2d5c23b1591138e83e86f888cf3a0c47b829d9342360a11dc5ed15fe2c8411d82db053a24e456f423b8bda036457f822106ee2c8439b88f511f223a457886e325ae4c248368c2f0fe61fac04a85ab006e447c450823b00fa149c3af81471c5607c214ec5ed01b21cdc34485810dc64c2483687eb006e447c450805713f24b2a00ec29d2a860074353849d07c60fc4618849712920ecc000818d22a634ac23386691c1625d42718adf18b212cc26a8fd289c706344558d2b1b8a2c7c5918a2d15fe2b241b282630711119e0c68dc504be08e42dd8f7729ee0e2c3f787d111562c6c4548af0853b0a7424e801d16ea0a7424b8fc109c657ec8a9829d0c5a00747b985bb139e287c33488051c163714a7b83b312ea24b456f8b230bf62c741b28466925b0c4c26a8c5889c7166c00e429d9b4600720b5ce3302dd007600e8f5f1c66550c0b5869b031a05bc4ab8ade82d7007478c801b1ebe38ccaa1816b092e1914325829d031a05bc4608ade853b06349dc91b7261a33bc0b785fb20f105ae00e8e331ebe0634352829d0cd224b200ec6a70aae127424b931526860ee400c801b003a1a9c325818d0c5a454c4a1870d02d616ec4028cef09c6387c0f082ff06d64ee2271c64b043e3afc85d853708f241e20b5c18d1eee3bec67795dd29f2230c29b821f12663aa40b584e2928757ec8a986a91052199c496c5bb19de3dda476c8ed1535248609a89c88cff151433f491992ee234e66783631719217e53a8a7a8e8f03643a348198ef246ba3a3d5bb2a7615fc3a38848902f0364110873b2a3e40f43f5857f0e8f447c3a3825e902317b43bb877b223e220c42f82908eaf4ed48438ae7062a2cca336d17f0cda37aa387c70f0ead1ebe1428d7126651e2e3c592d9178625da3c5cbbf175a0c2c5f14757990a)))) (q (q (ReplayFast.packedGroup 6 0x216436082b71485102604182fd02b62a142a782512b5a00ac12c8ad724b6426c4cb43d98d7e4a9a17ec2591ee509760ad808304b2153c2b78b230b3a16bc12e83c505fa3ddc6b08399818e266217ec15b0a9e15bc12e808304b200ac4bc82510a7a187c521425d82b6008422686fb0776020c12c857f1ee605be2578a77278a036c88c415b846a00040ad859104a2096c2cd85af0d2e1a6c04182590a9e2a9c2db825d05fa0e640b783d909420edc6a39045013f096404f43d9a1ee12821ccc69b04b21a5c2c88aa70c9609442cd85af01062db413e80c7019e01241cc820913362bc217ec59b0c96183a12ec69b0d2e000412c8591154e16dc325823502b6094412d859b0b5e125c24d816f08f2111c13e80cf13962b7c01a8902846b164434b869b04b208d42dc8aa682b700042c886970d3609640ad85b7154d056e000840907b20bf422f815b04a2166c2d7808304b2153c12e89970885056e04182590afe056c9d385ed157d056e367815b26561b0c908425d844616bc041854f0afe331429a825d09f208ec8fc8b27088a02c44a2445f8b36020c51543d985fa00042c882510b3616bc34b869b010609642a7857f08be192c51c8aeb04462a9c2dc85b70886265c66292e316160d541ec445f8002164434b869b04b22a9c041947f08120bf400082510b3616bc34b869b04b2153c2bf85b726162bac2218997198a14d412e91f9156d110e84e88c104fa359411d44098106166c58a42fd80021644128859b010611dc2218b070812492c456835505f910262a786970b22102459a825909f2117c59644438b3611dc041844313e615fc0418a230bda100c44188510a9e1a5c2c88001081228e412c93011466117e36185348887166c23b854f0d2e1644000840908f2096c2d7869b010609642bf8ac704461ce42f680d92b764eb4201881110f61cac88f80b12276098414283552072140c58584f9160a235c5534409a17e1f4a1eccb35207a2b521ccc5b904b2153c4a689bf03fa499c4cb42fd8d2e09642a795f1129a26fc17e81fd132e16e4933438d81b2280c8368ab30fd50bae2f680d90b29097620493ac813f3a1445b8f7681070964579825b0106153c128838d21a6429434b8135013e09dc0008259228616444f882eb0eba1f4c361827d04b90bae1758083071a0e6424d947087331c5c000854f0a690bae1758717071a153c041809f04a2434c852800104ee09f41cc853508ed0e6638b80010a9e14d424d86970d3609646eb909d1b610bae1c6854f0106027c128859121a6429412c9143000204d413b89f123821a5c34d89250fa611bc13e847705d63e1a1c6c0830a9e094409a809f00020964ad6859d04b611745428c210ada15bc8e090a525660e3423b8ce519050e3684e89291f81027e12c854f013e020c2b7859d04b6063434b869b000216bc8c1864509362db42db95df08f2366c1ec409f84b22bcc0418259013e0e3438e930b28e50e361c68083013e0944798800104b2153c2218c21214a0e62221d5ad0d7a1d721ccc09f04b616bc12c91c12286020c0008643150a110a04fc25b04b2450c09a80830002094422e90d308e61d7422f809e871b020c12c8239071a096c0c69143026a0e6422e90d308be11ce38b90a500021a7c2c885af050a16e48c1445f84b2096c0c6845d0b2216bc34d849d23820004492846f08e50e6612c83990d2e4c2a1ccc08304b20e3412d818d2382450c11c80010a9e56b42b58399150a30848528443a2d6247493c438d810608e400082590a9e096c0c69143093a04d41c695ad184216bc852849b08ba2a148b584490c122374678438d84b2096c0c686970d36020c24e80010b5e16441c685d708850e3698581351ab1027e2c885af0d36153c38b8e4d124a35946ac4083948e1274000854f071a164c726825904b6470412885af0106166c523849b101e04d42bf927d0c8e4d146d38609229e486c852916b013e17044e78285130a10bc7c3909d0971027e13b91711dde117c46e84751f0d020e4078a47000209640f981fd03fe450c0418045207e277404f8d70901f0964482827504b2166c2a7898904a245fc2bf880f13163de2407c59b0a9e2624523813504fa0964128917f04b647041c6849b0c121bb4374880f000204bc09b9345110a0fa4b1189c9237d22168ed93c70d0e279c7b945f58cb20a0a1c6c59b148e04d400082590a9e164c4828df5071a09d44f2438d84b2153c523859b1bea09448bf8905026a2e0c328861b21fe17d43a08b9f0e6a2e942f285f504b215fc3008f6b110a27e43fa8af9071a05da5c1ca470b363e3412c8905026a153c30dc6511206186c1a74b6da30616dc6294a4784b256a2392c4710e490a0e870828326d91abe97c94cb0d5e10fc6c684489487496c56b42178442085c523485b81b61bf62f5911724151bbe5c18efe8d8b036c8aa46a58bda1ccc30045d78b6e460a2c6c0ff1485141e3629152853f338c35287c1053e45e225ac0cf0b19124e1e2840d2521114622883bb1721056637e87050c0103a66e181e281cf03a40738da08037269c00d40e384ae141a00dc0e302b2127421e85531c92000442d8325063e125c52484930bc236fc37785d7077236e46558fc100362db4159449384ae216c0718159093a0c948a5843d1492125c2a98e49092637d4328861b04fe) (q (ReplayFast.packedGroup 6 0x3f1c30588cd10ce21e46a28fc2820701944cd402b80563f1206fc5411f8d00ae026849904b204cc09a8001093a04bc12d810300562c8c1f280070cee434c6718f190f0a0ac457b8431067618147e48fc31f8e1f1c7a4402b9f8204cc12c849d04b64704000812f009a3aec24c8135020605842a8857f01be3084869852102a200ac2ce8a1907560cec4d3836d02d614dc09382fd0c16420a06fc13304b2127412d804d093204d4081816115ee18140938ea71d6e3a747578ead0d0a037a093cfbf1f4e3cc425685690a8629ba081c16122fe0a8c16e83d3024e40047f38ff51ffa1a140814127824e3abc83b9021057e14fa093c41f0d0a049c06f901e883f3da419a906a85bb000459183e5000e1f046718f190f0a103c3159184824f0b7434282bf024e232418d42a39ffe3ddc839907f20f2408c15f82dd054613ec5a843d39fd63ddc81b9013066a40ca099c2591f8209f409942878b22338c143416b9d4e3ad475b8eb31d5e3a843428b808267013453484990aa20d540b5827f04ea00044f9813319c6166c2c890c51e324594143850306aa11f492584f916261354680428782ae0f4a099c16b0aa215fc59182870df606c4264892f026636e456b82cb22f21e3420f8b96850f2cac1438b02895f286c57542b7892e3efa139c27325fe0ada239d1dd103e46ba22fc69507a236149724443862a2ca221dc5fd271110261b98b94862f033c20242fda112550c83a42ad8d2a063409782b50d4e106c1658976853f1cfc14f41c38e4e118c27a41a9813a50820b7d44911b1056e0ad8b5515560c345a8415b82b62abc1838aac82b70c4c1848b66824b10ec86583170b2d027e07e852681071cec06c8ac880cf15fc12c808302b609440b58c370352019c09284ab27b22b5c0b5809f07de269c12d815b186e094412c8e851eda3c9c7be8f6f00761d848689134824b27cc1998b031656421c7938f6f11c24eac17e4067813e04940d4816b134e05bc041825b02b630dc12c80670386126c93e84c9066636645818b2b181a163c1b18816838704940d4816b013e0fbc0b781010106096c0ad8c370a9e094412c81c280cf04940d4816b013e0fbc0b781010106096c0ad8c370a9e094412c80670387126c12e8e851eda3c9c7b78f75007629ba092c25902d6096c0928e851df600e40d4816d013e0fbc4d3816f02b630dc128857f1eda3c9c7be8f6f1ed653ac2a488b307521fe440190db0f0e1dd49e78f790dba40bc4a285ce824b06a40b5809f07de269c0b7825b02b630dc1288259055a04947448eff29d60b1c3c081c31f3d049645581251cf23a6416385490d72070c74a41259bfa22ac0928803075215247fc8f0f0eca0b1c3c18d2d1fb904966fe88ab0f0e1da49a98aff058e448c09242ad9f023e0c7c887e31d0d06a612c8f770106056c15681a885fb17b48d942ad8bc651fc2bf875729c217b446241a984b23ddc0b781010106153c0ad8408813f096404f8f7702b6020c6f7409f82b6153c2ce856d2b5a05bc080808302d6096c61b862d0afe3724a3a92f929ae36e424d961b28fe06a404f845f162d06a6a3a8c9082df05bc0b5815b04a2020c12c857f134e0fbc0d493d9055a0bf47bb42ad8afe020c0ad816b134e0fbc12c825103524f6417e83550c5a11cc92593550e860ab42388b11088511ce2bf808302b605ac4d383ef04b209440d493d905fa27cc000862d08e634941568377235a1fcc51a84af11c617d457a44af8ef6056c0b58c37281211c412c808304b63a1412893d907de269c6988ca31666036c4be814302da07c40588efb0376111c24d88131746132c20b88c288e715fc041815b02d6269c1f7825904a206a49ec82fd13e618b42398743133a23843838283153611c45504473895e09f423944af84b2020c0b5857f02b6269c1f7825103524f6417e83550c5a08ec9aa869120722ff2239c50904b2020c0b5857f02b6269c1f7825103524f6417e89f306aa18b423884470802216c221903911c21c1c141815b180d110e580869119bd0bf69e28a7711d21ce423884af01b625148f386fc855b2c1c9e2869119d10a1e81e8c0c83530d540b5815b010618b42bf8287035211c44f98c8d299e1c1c3458cda835315fc041815b02d60d540d4828706aa18b43ab89f3055a17aca7042ada99e337ca998a7e850f2c0c5958d610e7611c44f991f10fe221fc30085eb050d06a61aa815b010609642bf8f7716062cac9d187f110fe277c606416f82b623e20b5c44302d6020c12d85af099e11cc21f82ad07f20eec2ca840f2aee0bf42f1816f045206a403482091ae516561568593088614d60009344855b000412d847302b6153c2ce856f2b5a16bc04182591bde3ddc97c82ad0d5d11ce04184cf13e6000412d816b0a9e056c1288259075612741db95ad1d462b5c23944cf82b6020c38182fc82df000412d815b04a2020c12c857f27b20ab40b744438002110a25cc1f10f760a42221c44305f911ce0ad80830c5a15fc04f8b1715fa117e2fa8aee88bb000430c444d972601b46b142ad82b6153c22683f92b5a15ac15684ce889b15bc1e2859c8887056c04182590a9e1026128825d9bea354c521416b84ba020c12d840907f20eac24e825902d608ea015c52b0056107c4b2440982b61174014802b0a9e056c9b882512b5a0bf404182590812) (ReplayFast.packedGroup 6 0x11dc00094cf19e63a0c1ec844906ea11141da83b708260502091c541006e387205dd375017504561278f28806710fc22480a309523e6c24f837f00660f2427441019f0e017c7438f8b02023e4400d8f6b02e6155421b89a721ae1d4c0c68901273a2ac2080c4831f120454080849d1dfa03fc7c5805f1d0e05b401c85571f1a3e1c4d68ec9273a16cc091842b0efe080c7c2410189063e2408a85c302023e4c7c38f8d0df21b5c4f485b90aa22e647c2851f09be156c4b28d0c8b733e4c7c686d709063e2c08a85c30df23e243058f8f02e2330468988890d4e219446685d48907120c24c8efc8907045408c84971f263e3424185b91d91120e24185d68b73170c36b81c10df207845c74483a1ee3e1a08ac5b91f0e0f8c7c18f8f0a823e2c02f8e87022a127424c81710eb63e2208acf8d1f1e3e2c02f8e871dfa00e40b681151f26125c7c480ff095a567c40688090f0e1d3c09184fb090504567c78f8b0a82017c7438efd00720a6c7b5862d016e22c42518f29022a3d5a2ebcf931f1e3e2c02f8e871dfa284c05b85d5849a3ca22dcc3ef1f0d16ce05881e116d116be28c93588b3b0eac11d459782e620722a7c16d1df911ae34187c488830004021827716f1076699f81d887b7153c6674133826620aa1c9c0b10975099620083930fc2546a108c5571311076e22081a703b64994714848903ea1c5447f80cb07b64bb20edc597296e4be42ce84490b5e0d541ba847d088a10042208265034e150c0ed82110a061cc423545af873e00140f0459da96e4be4a0b90e300361a9c13f81012309165e2cb8497093643d42244597a96e140c97c864b08fa1cc4112844104ca069c98684f123721004235c3890fe6208493a8bef23ba2942220c40d27a611ac22084991b4109964f08b0f09b2099467e8595834e253c95481f50195007e0008a8d0446314400f8b8b217a2c7c09a8227196646e4688924b09f231b46848c8f11fa4c74681401f836a0d8c9258cf309fe53fc68886bf0e7e360c8f2801b003e17546d5458f8442036455d83888aeb0df43cd45698d96342a2a7ca79246a2e3216fc0d90e1244fc3de82df114114fe00092f92406384426842f982120be2279c52d048e2bda0abc02302ae0f7a1f9c9fd23190ee653884f914d50d4e18688a88583320415dc2bb1df60b047aa42bf934e3a0c13c827f134a3d5a0c5c061044e07cc1088001023201340c0818b093a1a9c3e08f1909320a7c279816b130e143c425885522361fd415f8a411b7a547c5bb42bf846a36f472594dd199508d66de82be8317127403081811b450186192806116ea0184093c59b024d01861f983b908f211dc2158061093a00043538551093208acaef8569192901861dc8479085610e41f98001031606346bb871100c2011c2a78d69215a192c11a915308120d4c44c43b987720134023818c87730ee42a18af287733f0c00089490d4e454c24b8557093a0ee40c589ef201a13cc0b543f3864a14fc084804d093a12643538ce32bbe0fcc2a187d90ad315bc5864543873e00121f9c3250a7e127467186a7009a0e7c00083f307de063c8578151191600ac84d92b68a7f14fc63685432891153ea9c818c8a8731b4872453f864a35da0a0d44d09121dc209fc13f02821d4228ac0cf1491142601f88328a031a6434e94bb0b6e3622276c91f041d13ae29685712765133e70584ea89970dcc4818efc887b2eb4562811f167d10c6a278860884b0c84805441f85e643921cbc23b043e047c1cb43e59bde123a1e9ce0318710d261b68348867713b421242fd86ca492a095c6df06ca04aa16ecb5f1c2d0b261d2889b1cd10afe9258cd0855b236c05742a391623f92143c23b023e087a0dbc1350bc501ae002802b1f32269c035849d0266209c82b406ba0aa1274099400580563e6486e80051f0e1b6c7e14005893a01340358555087a0ee424c8431036e415c8418eeb20ee41c40e284df0a02210442282030eea00149eb41b780d601342aa83b90862126421e82a3036e413c7bb90791dce41cc83782c9038a137c2808841108644244468d9d0a2a539a0dbc06b009a15541dc8431093210f41518f871ee60b24342863b111a210c7df8fc31f66497c6f8406b893a3f247e0849d0df20a8c08082ad1f8a154424c806b0cee1a1459195ad206e40cc6dc81b680d7013424e806b05461be41568fc509323c640808c991e6218ec44390db1f7e3f0c3248fa71646001c67182870f0a11f490c813524be2d92156c2a3093a15fc34086a71a250a8e0358f31093a006c0358499054604cc24e825909323f047e48fc51f7e50043058de68547006c82b90551fda414482685470dae182c12c90572902414c4e888cc8267252c2d9406b849a12740358c99026625da035c677054500ae7cc802b00d63f02151c7d5083501ae24e824d00d6094420d4133893a04ca119c5510b3904ce12886a680d709340358499093a04cc353859b197d04ce0358499197204cc4c6406b8266126424e824f04a21a9c1fe8d9725f21324265870d0e2a01ac2ba416b8a6e0eac47d4133849e04d424c849d04a204cc0b58805055905ae2bd806f093a1a9c8a1813504660f7c8c683b107563fbc3438fc28267450cb1186a707fa2e346829069197a13fc3048d12824f1274353402b9f323f04798802b04fe126486e86811f7e))) (q (ReplayFast.packedGroup 6 0x21c13c8081085a0f4485285c903be15e42f0890300ce170c08a8f8a87a3017c10e834d849e434a02fc01b043a077c2ef85d900be093c37e405f8036017c45f8f7680bf0874043824f003609fc2bc842d00ce077c2f085c3069a137402f434d84fe08740ef85e10e8210b403385df0bb20a040a9873709a2125c24d85a707a20f5c23b80911da23e6489e8cab0b510876127842d00ce077c2f085df0bb2006c10e92c500ca09743a0853e84bb33e42f3421d850209fc0f0842d2326077c13c827f0502177c2f0824f04ba019c00d9153069a4ee431685d900e6170c481800f04390d362ef85d90b7245241a683510c0a0ad40fe842484bb006c4ae825d03c24812216c1df0bc2177c2ec827f003610b412d824f0d4e1d0429f82ed1b7a284a29fc2ef008a4b146fc806515ae14fc7bb442d80360a04202827f03be17842ef827904b6093c8cd808109fa11dc4da842d2896127c3e386e715be583484a890308d508764f9801b0b861d4c16088b52be2534492b870510c22eb49b58bbc806300c4a9d41df80361c2474189a704fe11e464c87af0d4e096c12881df0f26006c2e185dd0439077e50a81de8f5f3a0c00d89a708f238b4140827f04f21ebc27e87099d06427c2a98067003657ec4d384790e1209fc13c8d591c5a23dc407d1b91f0d0c2611494fd041d03e650380f906260c245394809803609fc64c47e382023e023e2c06704bd14f6333853c875f1e1437f40cd875e0332263d0e9098d1c460c6818b07f5106e12b862d04b6106c08c89570f89106e12d841a8353422c8e9810903511bbe1be80d90f31183e0a9921d23ed10ee2f6838c872f37f4377427184fa006c6d3824d04fa09c421d89430b6a397c30f82b51c9e095c068935704ee40a402586c104b227641cb8e37078a11d41ff4397860a11e41cb8f0488771b0421d42718c96193c13885b52772034412c827d003649f413b824d27f60c9c95992470c1e449494b84570de63e1a307d27d2566369c3f187110b82183a3f1c47919623122138c64b04e21f8c1934271803609c412693fa8fc7027412b958e8847028c2118d53220914be11f90b680030004297437f80020dfa019c00100651656000859481cf0004073444d80021132139c00104e50976000825c8fc30004479445f8002117a106c0010419022600080888a0f0004283429d80020a7214fc001053d1f5e00089c28d93000436446c380021b0a3eac0011d7502e600080b884a7000412941af800206ba3e9c00119351f1e00087d68f7f0004803450b8002142a3d5c00112450f5e00083d68f3700046974793800245ba25ec00109791c96000872483f300040fc478d8002473a3c3c00110251e1600088f08f07000472047818002351a3bfc0011b710eb600083ac87a300041e8430380020c0a3b8c0011e2d1d9600089928ebb00046b144e180021382245c0010915035e00080d68ea7000492d4751800225d22a6c0010a991d0e0008a048e6f00046db4711800244a2384c0011b651bfe00089f08dfb000461046df8002365236dc001237d1ae6000892e89a300042684429800210a2357c00115c51a6e0008a168d2f00046cf4691800234d2345c00113d519fe00089908c7f000431f422b800208aa321c0011341186600088e48c1f0004af54605800246a22fec001234117d600091848bcf00048c145d7800244522eac001222516e6000910a8b67000469445a780022e9a2aac001215514f600086fe8a6700046c2452b8002407228bc001255113a60008f24890f00047174483800214f221fc16d1ccd10ee13b834c87bf0edc06643d9a7120c4c21d438583de06a21bcc49d02350c06020867e854f0004295853307be3a942d3846e805b00b418041c9913e42da08ac24f00bf3e3c02f8f911f023ca400d85631ed61a2438c400f9f1e3a1c02f8efd022a003c7b5411580363e42007cf81008219fc08a400d9d0e05840c683a50ff621943ff887910061dd43fc8825007e150403f853901da002c0068057001e3fa46ee8ff10a2e1a24475955b0a32157c2fc9269216e0a9c08c8ff30f26126c24381c8854f3514496884923e9003e0c68161007e0e94401876925e23dac2a0853900a20034007807f0ff621943ed87f90f7e0e3c08c8f8b1b5a3e0c28b868911d6556c2bd824b0bce14642af85f905b60c7418d951f216e1fbc3f587cb06f224b4153437fa2de131218ccd1306322c621b7d07b2661076e2a08f9082830e141c18221151d03161ba8bec803f03140a0801f19e60dc4a158257098906de09a84b4803f333400f81da818b33cc0a080c5036d080e96d836f12861be20dbcccd003e06dc0edcb8b29fe31441b1924a836f05046668b1f03b6080c1aa81e1036e2292101c141163e38040edd38b1c362c520a0cccd003e342468884f90282492a062cccd0e7a007c05880cf171653fc06287ab1a1e32cc32585e106910316666801f1a122e2ca7f81990e6e314200fcccd003e0314688814186ca3142062c01f06aa1afc4298d0f11c62c549448b8b06c6314200fd4cf028203146888cf3081a4e042448d03289a135400f8b14818b050454682230e7a0e243f9885118ce2e2c0628cf282832a34111873d07121fcc3bd8851299e33ec23b897d016205046888c671716076c6794141951a088c39e83890fe61dec67d897d0162) (q (ReplayFast.packedGroup 6 0x2cc88f913b1142168c37087550623065c0ca844e828f112c53e80d919b205840a380312b76017c01b89b6828f0474071847902c233640078a7d028e19dc188821b1c090c462f680d90e7246ec25d93a709fa12c20a3c161043e29f406c837d19b21ce411189c1138a38340a98a750f4631fc66b87952bb206648dd84bb10921d5401b80590166051c29340e399b22f6453e84a70622331c66981dd1c1a1c7c10f84550776038c1fc9623093256a222ac5ed01b21ce41118d5f08aa13fc0e644a799b22f642f68a7d01b2058411189c1138a4f9c01892572b76017c239c8490a82447c3ee913b1142158c1b0c0570543168c04a803700fa149c3af87630b96215c1b082a120c90c4608e8cc703ba38340a9860f045647da0eecb750316184a08ec08d198d024e0078c3b187204740ee8b5508e613ec6208093001e30e41888c47043625dc61d83ab1886298c2008413154a13642698adb187e461c2d54473987630e462187390126003c53180db072711cc2008393127d0c4661d8c3903ba2d54049800f14c6310c27f84730802047608e893e83bb30ec2d3831114c6077456d8093001e310c2ec84a70b2a30fc26a8c39154a10041cd45d994c6024c225800f188611cc200839b019e11dc22245a792ee298c621809303ba2b6c26c8c39154a10040078c3b0737033c49f431194c6077456d8093001e310c61c8739043625dc26c8aa50d8a1004058893f1875086e3218d82842b0dacac04093987a024c61d8c3908e2166c33b83e516aa169c46f4093987225dc0498c3d04362b6c1888ad7060a4cc442688491062447c1cd8c3f27d20bc4621821514c50e6e6218a6327b208e410a421b860a086c61f83c502a6588c30c91f708e230ea10dc9771886298c5d684d30bb256ea10ad5471759024e61e8c3912ee085456d8bad2662213c8588849223e21344188a6304360dbc03a885518861364399895b12be03642f6872b1142177cae1814301260e6a2efcc3d183e0bc49f494fb187d085661c8c4312ee298c0ee8b55042a177c2698c3f078a054cb1187a308f6310427d95db0e0a30ec9d684711219177e53181dd16aa085461c8977188617642ded3a527ce1c1c2de45d9811a15fc61d847124a9172634f834e823b310c0678b5501621ce46708a63175a498c6b685ed0e5613fc27d87770ef6311c0e68c41223e220c61c82b51bd2047489d41dd987207742dcc27d0341077661c840503ba386a2d5c5352705169e5318c430b4e30ec1dd873919c2003c4bb85ab187a036c2f5845509fe13ec2dc45ab987225dc14e80b1188630e41e28c3f12ee1ce44ad895f188e319c426884f106242c443f85d90b5613542e48ada8b5730e41e28c3f07920eec5318c4319c2130491881ed028a307c07a8adb064601cc2d5818c8bb31c1c32f865b0bfe18042a085c5193d17261e48b750b57003c0c589990dcd169e61c83bb1886298c67085ab187a0f1461f85c312ee169c62384ff1ada2eb22d3c00f14c614941aa836d1856065c8f184fb0b4d16ae2d58d5e8b87134c32b84c103da017a2dccc470b4f0dd462045719db23b7475c8e67016e3b022a9c70711c114fe007864b0e7e45e4a9a86a10d761af42fa45258a4a192c00d86f88a4b192c39f87d70de910ee39d843a8a370c4c45644fd8a8234f226ec8290e4e268c13685b889a3054450c44b9826a1fb219dc5b70675124e238849288d706146fd4437ab021fa2216c01b0509109646789a884171c2c10543e5934e47ba1ebc1350cfd0dfe1b8837e87a3199421240d1813a034215fc2bf1ecd080e83e820285f7003c7fb42998cba0a6200ac07700290b8e01e8772812700f404941dd83060772105c71704150b8698d8e84817319cc05c42538b22094a15ac4710f7d0aae0ff878c84ff0a5495c427991b6247210ec18b0465077e1be82e105c612e202fd0b3096d00962e48902801f003c0ef89a700be006c13f909504f215fc2e1801f18722ebc532821d0049077e4d3827f03be09e402f800f003611ac10ece831349077e00d800f00be2e22007ce83001e269c10e88bf0569003e033801b2bf6077c10e805f04f2269c13f800f0f8a385c155883523822bc2155c05f134a3e1a10ec1df00be006c44b8553134e17643a982fb0d2248240fe8205055608746f782b5934e017c00d827904fe2ba210ec9a70036019c13f821d2bf620d440742ab8aa6017c00d85d905561d4a10ec5250a5a0f4202fc05f043a0ad4296852504f20ac4a41827f11ee0f5c0f1811487af017c10e82b50562269c292852d0036003c8a183d184fe09e4704424b95ae123a10ec01b00be0f440ef80230496223c391852d0ae209e42f0827f1a3a1c2c3d58c77043a2a621e8c1090036269c007805f03c61f14251405f934e017a155c2470c09045624f83810945017e02f81df003609e413f85d90bbe178434581150afe09444a693d9243607f40fa82051af20aac67187c1106a0d444f988091f8212bc98f851a8557006c2e1848f25f21d5c46289f324ad04560ef85e10bbe176413f805f00361a9c08a82470c0a5044155880507ca15e48dc86831969087600d843709f9045600d800f04bd017e00781df0036019c30f8f210c09003e10e801b04fe077c02f842d00ce454c2bc85e104f201cc2e1811513de0d44481800f1f15045610e801b04fe) (ReplayFast.packedGroup 6 0x1ae19d85b708e25822021c25f1f82096c7e280430d12074a021c04300c7042c7cc404380860a047e380df1f823f0c0318fb300d6125c7df80a31f4e095c22a40a3a1b224c4431406b9f863ecc7e083e71f4e43644318931056d018e7e0828101be010c2ab8433014625c41f384971f4e10947df88bb0ac24364256844b077e218a021c18f1f9201ac7e0804300c64b1408183ed1f8a1a04085c7190ac6093c7984103873e096c1fb406380d6042c7df8fc11f92152c03180651e623e9c31886488087042c7df8fc100d6010c0b0818302fe05ec41d8fc91ee61a14305854b07421ffc43c88370c7a136c16581031f4d042e08581cf02fe05ec41d820c839f042c0e7902c83a7095c7b941cf83a6073c3f3879a80d73f247cc806b00560014140825b07ce35ec7e08fc51f4e1a0486c886710f218ec64c81830351063e7e4841b1e09014e14888a100a5052e4168674827f08848f68382823b33441bb80f11632007c39c8a91044627b44f48c55062646b445287f30fd61fc43bd911f10fe2fcc2f680d9108e277c96b872b264600dc0b385410b4602543aa811d217103c6548818f00e6007c07882e917e503c60c7813f03da003c0a5827f11f633dc0788c55215208d40c5825b13de23048a993d081e309fc0c78073152202c407890b10fe233446de91e884ff052c20280cf19ed052e0c78073027e324c0f6801f0e722a44182814b19a2315485e91ad261232dc8dc827e831f04fc649818f06320c8c0a5813516de449a0a5c1ed18aa2e3c47d88fd19ee052c68343238632063c09f81ed24a2450c0c688fb19ee3154854832308ee09f484e4323881a485c27a849b0f810c660c7813f192607b40078e1b171e23ec47e8cf71a0e31540a5818d031608d6224834d088d052e0a58a91003e0c1466891ad08a61fbc67f87d123f6514465b418f831e0c1467a418fa4a208d209fc1ed02a20c8c8c59281171e04fc686818f031a062c18c800f19ee131c224834d881a11da18cccd1003e1ce454880b11b7a44b45f9418f869a07b2050c32321a60544334818f18da018c02280a083db344c1b081ed0ace0c640ae88050912343409f8b8f063e4a021b0c8bf17e6344c00f87391522088c4f689e90bda036466891ad26122384471906d26fe4b5c3f585810b06447c3ee8361052107b616d8a91003e344c9ff884f10fe42c4424911f04462fcc06c82910e561a9407a805722f600dc3d3876719a2275403e41998cb24ffc02f884d03da1d3209fca91003e27b44f48bf3016b1ce4aec884f10fe42c442487dd223e21540cc84fb04460df42f680d90dde0a4489d872b05d24c8c9d380550ac6025405a8541027e0a822dcc52b0822111a03bc54100ee42e22d7c3bb0afe0fea2d3c5cd0a3226c22c4d4e90b123d1c74745899f3214e47474547914e131226fcc550756318214dc0370535120630585a109be367440a88790e9e18e4269848081db0e943fe887110061dd43fc85cb0a8e350c284933b267a568c076929a89fb158c02b91950b1106ce0d98e54897b0c14a5f44b18f0a48949338482894f0bd46e540eb814e03aa239cb0124762b12221c36b04510f661ec938908862c0204fc16d013d117ead593bb0d4d00fe7be803f0b5e26ba1eece3124a227ca1bcc0a700d100fe01f8ec683833db408dcf73008f3a1412d83f106f2046c0238f770d4e070421583dd138e126435c8f7b1efe3dbc30b8f7483833a1412d8379049e046c0e08f7b1efe3de47938f71045a158c28f91a488ab33540328047093a125c2ab8d5b1aee363c22f94928383003c7be403d838200f499e444f8be21702188c03700ea1d2a175c59b064a1c42071c27d1c3501865ec8cd914fa088c4e089c506fa0364071823b028e01843be82eb01ea059c3cc406181c608ec53e89c5138233640a38cc729ee4d54030800f10aa208c8d78d5f19a6086c1e2844f1c090bae071823b14fa27144e08cd9028e331ca7b93550cce17b406c873904461ef43be913b114212dc07a809500ae00dc2cd950919ba0bac424887b18ce4c8c9af819b0e950bae071823b14fa27144e08cd9028e331ca7b93550cce018440d88391abe334c1e29425089e4bb423d88af043d051e2f680d906fa088c9f3803124ae56ec02f884910aa01d403b911f227622842d18095027e38ac08e8606827f570c3aa917b027e1e9a08ec0d90621038e253816119b217b453e80d90e72088c4e089c5023a01cc071847508f20bac0a3850f09764e9c23984b085d704d438f818d064a383208ec06119b229f411182e92542334c08e80e308f2051c2dc8e1a828f003c702879506ea3834059c153078a1e8a030c3bb016601840a38475023a038a030ca7d138a270466c80b302c211541dd8227097a0bac2bf8cc7011a1c7c03044bd826a089c1dd8073031a1c7c663825900c3383403083fa88ab036411193e70062495cadd805f109201642a08561223e1f74150913a81670eec66c85ed14fa03641be8223138a08ec059821f089e4f9c018925700be212403a8077223e44ec450935f12161b840cd8754889f336453e935529ee199caca8cc725da11ec66b859b2a12337448d8073097902ce11d83bb14fa036466c8739044627044e280b326aa53dc3338e3725da31fc66b95d903321a8a059c5ed01b20df411193e70062495c02f884900ee))))) (q (q (q (ReplayFast.packedGroup 6 0x11c41cc83f907fe0004033803282b701dc0ad853f12ed056e02d80770126005c4718baf15ba259c4b18c4f016a06dc5ab405b80ee024c007837512ee016c0ad8c4b249e47ec20693810912169437994ce82b7016c03b800f06ea25dc3678093002e112c0918477016211145d78401039a49d202dc077001e0dd44bb8093002e1ce402d8145824602c449f840123ba2084552885b0fe61a24371412381b61ce4836805f0d12251202dc077056a005c049800f06ea25dc47186cf06ee088c39c8bb315c225b44b585ed01b20e9c5ad80f10246533c8f8952123ae44b44a387f30fd615042b18689037607c43ee92d71366016c15041239766036400b809311c62b8403b800f06aa071493e805f248e134c63140f184461ce48d78d6d028a39444568849109e21440918359061e447c43f80dc80ef024c00b800f00ee49745de898312fe318407881ed016a05dc63a8149072631a2078c15b012601dc92e8bbd034203c40bbc017012601dc92e84fb18ea2ef463081cd036a1ce4007814918d249d420091f9127e240c23f415b802e024c03b925d177a31844bf898315d6238c0a38977023a02d426f84af0cce31d49c188d725da0f2c2f3407782ee056c03b41778126088c00b873916722d94131951f0dc624cc48181650dba05dc99191f91106208418d415b82b60c140d183171891056e0498269115901de0ad8077042a2ce203bc01701261b8c3f8887f0fe61dec39c92d704c61cac423932313be01dc5754215812622b44528bbd157e13e447184d517622edc121897682b7024c00b830502b617942f585ed176623145de8b39157e0c345d486691c160854728835506b62eac1548bb10f3606940f082ab0eba1044a47421589f22edc5d881a7242e033c926840d09220eb40738807090a11ba0adc017042a2ce45b28aab02b60cbc0b984d505d22d749478176842b0e841aa82148743024c11180170e723944a6791f10fe61fc43bd887f0c021a244bb83a104c6211c0b98aea87432ef455f84f909aa2ec45db82438b2a2ed210ac305012608544628bbd157e0d6c1868bb117562ea406781e1034a31ec33485dd214604e40988e0b048e56ac84b85e70842094488742158446005c0b28305012608543fb8ad9019e0784843830d214646e42cd845f048630a210ac3050126069463d83a118c208ec38190351892316c00e81290cd2177410a92d3099d0e861828093001e033c1d0932b28fa421c1d585071dde4b8a1d0c0cf03c204e4182941723f60efc10a93910802105457b899b04c2541c12285dd07b10d9e238839900010cbe00b89151222051c59c431b880210341d042699492033c25987e5296d09568a980670f81090e1ad8c1c824717b4424884f10aa447c858887f0fea228442389df0bfe048c1c541d381b208942f689d300624e9492b805f109200dc2a0911f217244ea0b2d1371092447c42888550bda47449d687391ada0ba489d88a1006e4d7c196832f0dde09540e981650cfa0c6c860917a8343086400b9137036a024c925925d06aa149451f898312fe1de44b040dd8e7217b44ef92570b0619f412a859f0ba221b42e590c3034209a400580dd0c420a420d0c28f051a038412141458b0217a49d7402d878a588a000c3c51a4600041fc40178126005c573802d18f249745b0814523d21fcc4288366828b0d5450581a513e900b60a2801715ce1cf45368223001e0fd41aa81a11092213c42a911f21621fd41c583050e1e05445dc8e53108e02c40398b2116e6450c5368bb901b24c0c130828b04721f1401641a18e7a274c6128153003e45d40d083c316c10fd639e94cf23d230943f98153003e21448ba83c316c20fb61b881a08787576462e8c7111ae0eac2d54145802e2b9c0a291e90fe621441b3853f18f10d9e53682232602319c6388b6118ba0d060d383c2828b0d542928c7906ce282c85e8b60802f1cf4536822302c2238c4bb801718d643f4288884f10aa42c445287f5028a058439e8a6d04460c14af88bb9108e547c377807306aa064c00f852518f2282c63d8da31eba179a00bc8e312ee0584007801706ea4a3c63c95f112562d842ca8c5c802f238c4bb8c5d18e2005c5b0925d09f631e469983050681005e3338c7102c22c7c0678c7909f234cc92583052be20d545058e37112e078400b87ab0b0a30d4971439381b61ce41c943238cce1654967848929f20c8c851942527190efe0d381e109e2126422343a1947a2d848ee8b5a86c3054c940434d8bda088439d83891dd240f43f5854104021c0219dd5a9011a0544290866d1c9e1c3438e825f0afe166481e83550a150cae0208e84864712244a781fd09e10c6692c953d097e155216fc08922d50ade8bf921b030a45e2140c7b91e7109fe7408f231e9e1ee47a1420d8b46568c85b886d1f2a0cac79541df840a107a0e9c5ed01b20df40ef82de837302c40dc8d7104c215d20e7c8171611063e12d8f7a808301cc0e0818f1df601047bb89a71efa15241d487f90ff6436c432808d049e096c7938f7b0ac6161c8ae8f730bf219dc1f58f6f279e1d842558333121e2c0a0c7c0730382063c2a48f771ee60fac1fa8f6f1ef615841d087190ff2361c86d849b1eea19241278f26831f269c7be410d8b5a30d40868deb2919042e20e841708ea2dc2081c413083211d2051c4591c31) (q (ReplayFast.packedGroup 6 0x96c12c8007017a03c49b8823302ae0db400b868d031a04746f78f771df605b458b86331efd055e2b685fb09d5001e12885510932001c0ab95ad0efe09642b5804d0a861f64084812f2586092a0abc259093a001c7af8ce3053e055c24e800f000e01341cf800517321f64294810902620dcc0d041578b2212746718551093201341cf863f0bea3e5c084806d8fb20012003c49d0aa21264591800700da1dc47af800f04b206843e0862b0bea103c4fd406d8ade087459181571ebe01b4067942080db15bc10e8259164601b4026897b0aa2127400787650932005c1c092412146577423e8c890d6d0ace1598c9884a7166c12c806719c6005c2bf801f208a1bec129811d13e60de41b291f10626016c1318ac686f3007c53d8bd70a0656ea036c59b04a2096c37d85ad00da362a146c47919310a2e1459271051a03642f68a9e86eb08ec0308d2b06260e721b3d4cf00c10a067d182811fc10cee7a18f9f1f4644c4765432f84d61d7218dc2850c4e21bc99f4319801e1be2188ca5d06ca293a187c10309dd0bf689c820885bf53ac29c42d3825e1f52166c8c705550af66fa861a8507154c14142b38056255a03bc077034e07d493240a389ca00a405186cc8557003c0db8448833b141408c819c854303640184235801e08d2134c47107c9067635894c322a211ec3168d1e833707ac0cd819d00be0c44018424388e20c6210dc7070cbe538458e94d0843314c4a9d421580260f820f6c52700aa016426041d384623f5c7e5851f1f69073607091f881ff03fc29341cb8cee29ec52088ad114a13ec5448a8b0d7e038490641bba6423db20dbc47913c611da0d0d095002d05de3ed831c82b70b0400b4123a062179a078c2bd002d03ae037846501d5038623b840d08f103762328378819700ec1d4930f0ff23cbc79c910924d502f616680168127003c7768477088e1e1c200845080b7016c5108a29002e0d8c92580931466016c27d8a208127024c51c805b1442497451440938476003c35f8d83145228ac1d5949f114a0ccc91388d7270619bc29a405b9456016c0498b1f1472005c5148365001e288c8f487f3047620840a4839b280628ba049c05b01262c7c51c4093946613e400b82fd145101de0d3807680b7005c51b805b147218cc514949f033e4e845188a33034e499411d81f500ef032c28b405b80b608ea019c31513b5005e0198123147a01dc06e8033024628f407880b1002e2c7c5388a4b14ce02f41dc94b70b2a024c88094cf0dba495a05ec0bd01bb089404940bd802e00cc0918a3d149617b458f8a7101e202c489b91d1275a02f442485c50ed6447c2e590c31492024c51280dd115a456c186828f051a0384310412381260864019801724ba29c4091897711c628940ad924b115a0d541ac83051cc629843608a4b14ca56a4482833b026e04bc1a8824504d639520adc033024625dc4718a2524ba29c407884fb038a299c53594cf0aba12240a987a311ae299490f83cb0a69048e019925d14e2003c292837506aa24ec53540f1806603c451e809324ba29c4091897711c62894532815b06aa492ca6784fb14ce157453581658756461c24488d70a6a127a0adc033002e048c4bb809311c628940788a3d149617b4532925d14e20ddc39c800f02b615740448a5f1cc60ef432c88ad0fd6217427d86ad24fa53e45354089811a0c7c598908f29f638dc33993d9112e02243608c7b026e36ec1e6842082b700cc00b812312ee024c4718a2501e228f410c8a6524ba29c4a6788a506b20c147318a612b520cec04482df026e09149834123806603c451e812314e249740494123806603c451e800f0a4a0dd4049835514d621cc0e540f1806601dc58f8a7101e242f40498a6106b6492c5338341077103c60198077163e29c400780f1034a0dac63d809314ce033c17690a302460ee42ca930d2202126c7714123a49622b477880f907a2179a078c03300ee298404980dd80662c7c538835b2496533c1dc8a670b2a440203bc977006601dc51288e3012501de0198161012629948a281a30e3e0c142ae88a48067005c0498077024625dc471803306e202cc05880c90186056c55f8579090e095c89340b386e2138c4a182d328ce428c2a34033824625dc06e80170126238c01980f1278e2ec40ad821f0476315c62481c5299e02cc5bd415b8e7217b406c872b20da017c3bd86891106100a078c0f10126005c4568e510446059459c40f1824625dc01980770d9e024c00b80f11761048e01980770126003c2928b1f02ed037606e803318910376019844b08ea01dc36780930446005c06e81b5086a2c7c7cc897702b6048c55288772c55037601980770126003c06e852502ef0dd41aa93c71ca1037600b80330bd601dc3678093044625dc0ad89d313b65384424884f10aa21441878581223e21fc3fa8bb1043e573406e415b802e024c4bb8033089611d406d8223028a265488c830f0776308c71b8b7a828b036c2bf868913663544867403380ee024c00b8739001e056c10d897700b60514019405b86e2033ca8882d3214650ac4a185468067056c02d803317662edc59c847109f63f0a019c0170126003c03b815b043625dc47183ab0d9e00cc0bb81d315562d6c1b382b282ef13ec07840338126003c03b815b043625dc47183ab00b62b94632808d0003) (ReplayFast.packedGroup 6 0x69463d812b02222b440a98bc1064219a400b8e0b0626007c02080d71396426c3ae4153825619dc92e8b4b0d9e02241b5811115a22964110830d113a1fbc3f9801f0f121f44428859b1f1e144c43190c302a6302c98083231821054e186814309aa0d4c12081788223007c09582c324ba2d2a044c03301122f940888357002d0446044803317ca054c5a78c1900de47a43f98851023a0b0c56a811117fe306452e800f00de03c41218c0882a729741ac8e5117fe13ec60a8bf31832297400780f102923022044c06f011200cc0cd8153167e1e3c00b4153a4ba49dc0a984f9043e2d240d18aa9064a1b0c95384e9168207cc4b48c4516e9068e26a8b471682199c97694f911ae166c1e5870b0bf9066e5278187a4ba28ea044c03300de0224527835b14a6055c02d8325062d055e5298187002e0c4c97387f310a248ac98084d514ae165452a408980de02245fd803317c20d6c0078017003e0b0c1cd8ad108020c4c41f922b182213542ca8c0a82a70d6c728408980de00cc044927700c252a400b803324ee250449e953b10921f740da815306420c945df8ac503360cda0a9c017019e00cc93b8941127a54ec42487dd044606d43598317158a066c19b930506722efc14982610cd2382c94a95ab01b607f40fa86af17b610442954089806601bc0a7815301120184333835b1ca213e45fc8be725da53e42cd83cb0e161b1c2fe4089829e054c11180330b2a005c1af81570112394427c8bed04660f920abc3211661054e0a9800f00662b345ee835b17d6417c07882691801054e007803309aa2b14563835b047603c41348aca829f089c19282c3026a028418b801708f22552037c1a300dd044652e8c0f09aa54ea019c11117a6068c5e8811117a61ccc52681e5178e005c18a80330dc6134c3f98bc9179a2144046814f167a57645e781651795044629f8bd5002e2f1c92e8365299e492c59e8bcb09f22f3c2ca8bcd09aa2b0c1618bc881132efc5e38bdf091a378a037c12b183500862928020806b003c62f4021849e079409a8203002e003c0108035025e49f403784d3049a0944088815101120bfc5ee93b928b21a0a088ce17174212741fd406f849a01ba01ac02103ca080c007927d006a0934037946502a62cc4639406f9eee055c957878a806b0914037811080430794101800f0042006401a824500de49f4088c78b256651941268f76806b1b9c0f240218032008418c81e50dce193c3238245049204441368482804300d400cc019004209ac8144035801e1be40f287c5063e429401a8b1b03fe04dc3738535079e0b4a101c20317e1084e206924484072f8c0cf8c1703ca003c0468017029e2d341b1924b09f6094c5fe41e5918a005c101819f04961cd456284d9266207944268849177e1e2440d8283167e10f4109862f027a2f745eb867317c243e45ed87491c6d0a0e0078371098a093427180b324fa250c06180c90f05092e5f182038496080c5a68ad3182e1cf40cf800f002e047c1b18bfd0a0a2fc4129c0f118260ad4603424b8496080e26285e3049a2294606820321e20c9a125c19f11c62b440078aa9002e23141b18033115a2b1c11d824b181a13ec078870d0e2a1c74337866b159e2b2c8f2869b1a4e45c4922424ba45643b46069227049613ec5a684d91551092e60984d9159d087626483e3093d03860079245091208740709227081614d48bc4233801e2fe4238822581e2300a10ec1032489068e0cf812b17ca30640d18033002d068e0958be5033e30644718ad5001e134c08e8c0f011a054c00b9127062a2d3ca2788ad09f62ffc60a80f1092630220cfca5b0256297400b8a590e66293c18a819f14760d8ca1c87f314a62144528922b09a6295452c87332662576402d816514ad067e52d8017149e0c54112812b14ba003c9b680b306e229443f780c30192138c93e88930fc218b44178a54825704ac52d8a4f033e016c00b836524d9067e0958a5b14a6005c5278633062a4e8452b8341125628ea0c3c225149d04ae095821d030e14545fe418782562ff40c38c0d02562b4c5f1821d00ee304c27c90871159061e0958ad317c6305c84389da8257061c0958ad111c62f82095c187044604ac4a0893d158a1364998884d1092224c40d8017118a283c2f7836f0b7a4bec5b58bbf17ba160c2c087070caa53442e2879d10164cd46af94fb17b504ae0c38017118a04aa0c3c21d044604d40cf8233034635dca9d88550fea061c125878b26d9092e0c381a3177e283c00b4187826a089c0a8899f030d08ce0cf8223060a005c31994bf02562f5c5ee808d0e3d04ae31982230e5e0ddc9b689db115a04ac14187eb0da619ec119419f97c2005c00f819f011a1c7c60541a383460d84a32421d843a2d345a0821f0d9e2cfc5a588e3155210c4007824b01e211c45a2424b8756005c046925528ae019c98b42338bee217210ec21d24ba2f8210ed25d09fe01840078bd71f8611c41c98bda82af490400b40f1a3d256fc3f980b1104248b449f4007800e096403383ef073e0acc00b400780ce09640ab8007017a03c43e08ce3043a047439f836d143e224210ec01f000e096c0c6821d046622e457e873b00b6088c05e835507121fcc42880f1073e005c15993011732131c5894233800e096c3468016843b055c003825b04b206341298f7682af))) (q (ReplayFast.packedGroup 6 0xfec2bd918f088e455c075920f1662110c17b4089a77630d4852407b8e7200c42c78b0280df27fc072406584b605fc0c182ef001e25248a980a10d4e4294032802d805a05fc0c184e880cb04d434f81f906e501169628065008a289c90180170d4e57ec30e864d0c8a25cc8529171011e4272019c479118100b63e78d18800b11e4002402187064e8c10b4019847e441a00ac5c50b8e08f464f4009824e0ffa000c00100120d545f08739002a2f8c03780c506da005c0198061003202341d58021023256a4254908f243a452c25082590dd21bb4323864f177e0fec392865909862f6c0e185eb0fbe2f7a010c019000200545f1800906aa01bc1b88b3f06da00cc5278be10e72065c03080c50446003c2828bdf02ca05245ee8bdb09a6194c2f592c11096100488d893f0162071a00cc00117ad005600080150a7e2f9200ac001149e2f8400486cf01120dac59f8c671092206c00a832500c22f5c2cd808d0e2207741dd84711abe2f6a00ac0010a7e2f945278be1001202241b58b3f0e720d5421e850517be005c5628941127a2f5c46a8bdd18ce213c43f884b11161ce427f8951032a07a449b86770446135450e8175060a00546d1886b0c5a086c37291510982171c86c81588013002400c8001149e2f8411180b10d9e0224095801700422b1485e8b3f09fe0da463393f923c6213c08c81eb216203bc03988bc8043005c00080b1126e2cfc067802c8033002436780890256006401081e10cd20c8470587ab065e4b8a010c001002e2cfc27f83691f19006600486cf0112005c00c89f3001e00045628bd700422f7c980884b2236139c59f802d03c20eac7778a94805b000403040218d9e481c0444019801204ac3678089064a1eac00c80210cd2434c705824f117a450c09b8c3506a10086004812b00020c94367808916422cfc004801706d200045f08c671096222c424883909fe1cbc9038bd917be06745eb401991320d3c0f984e88013003c000800900662f942928017003202cc59f835d00c21be40108bbf0f164d0414a8bd7202224fc55a842c804300040048be5001e14940f2801901662cfc6d3927d0df2191c327831f02a2026c7278e0b05fe008412790ef2b5232ac473914f054e11da00cc00100122f9400b852503ca00cc0078019026a008493e8b3f1c9e0d745df92b7141100660008be50a4a079400c8153167d0066000800901622f9400b8525040607945f08a4f044600cc007835d032e478c27d86f924fa2f7c31692472c2e2f7425e82c0801300045f28009016214940f28001001e1be4316864f0c8e49f400c8bbf063e054404d82ff123e31ea00cc001002e149410181e5149e088c00782db061652fc5eb802d17b9002629281e5000200640048bbf063e01ec5ee80b9010e04dc847407b8a4a079418f8001040600645f08a4f0446134c2e1805f0c4a0eec0698073214e1b9cad48bd6801314940f281610002005c1018be1149e088c4a0893d001e0b6c32c830b17ae00b45ee84d30332017c312829701aa00240f6402d8d821a548c391c704da1e1c241853507621562000c07b018a01ec000820300dd000606b800f002e01ec0498315033e01bc4ed84d300022fdc5f3802d08ea2fd40a2899c805b023494b83c5005a45e424b849b204e0fea000c315012601ec0cf86e30fe621444ed84d300de003c39d80db01c202341d582b5000103865a094652bb2084c5f640db812601ec0cf86e31c62003c39d80db08ee48e45f440db812601ec0cf86e30fe62084428806f011a0eac06d816501c22d144ce85af1abd0386049807b033e1cec1b195d90449036e049807b033e2d1c600836301e1035e06b807b00de04d425a8be700f60fb403740d780f603160f2806e80f7003c03d8a5101ae2d0492e811d0c960d243798e5109f6031206bc07b163e0474044836b01ae13e45f6930d17ce033c0f084990469035e03d8b1f011242f4563851b002d01ee07080db0a4a269c044814d02f201ec06b920702221ad44564111834a31ec1d582690736033c21b842d21523bba06bc0930862044407880d708e23e1a03dc179029a22b406d85250112166c4d38da3025201ec8a98645238e137413b9091030e14dc0b58eee830f529485281e082f3053406d85250112166c00b86690642382c35482a90082426c72a83b31ed6513c09c8670829b036c29280890b36005c18283131b4604a403d91530c8a05343348e0b10520aa40ab8ad524ba426c554875d0f3607820abc90518f6026a0a6c01706260c1c06d852515822f14161925d1675038606d852514ba0384161805b002e0c440ab40e181b6149407040db853a022406d836b022305345ff40db853a02241b580db01c3061c52e40db86aa0a7404489a706d60eac04980f123b611c406bcc0924ba2d12049c0d7183214fc06b8c19002e1cf40078a590442079460b831502220d541b68371070e00cc5a587ef0fe61fac00f819711261e4441087dd011a2fec1d580e102325374a2f8c1101620ad422492d1088e301408180db012503861d5808d095256a4847862d04b22f0441792552576302c0708c108223035c60c81e502222d2c09a81539242586c4cf91268223305c06b8c19002e1cf418a94390fe621441b1800f2bb248ac60884d324fa489c60540d781ae0d9400b40d78d9e022492e8b4b06d6) (q (ReplayFast.packedGroup 6 0xe5c5928e7f1e523bd4891896e81a70004182832727f6034c0c58d608177423c8a580bb12264ea205dc3971a9a39941a5890301533a1c79485650751008e01e8025049a02ec01180a9045214941fd8017085a000413080e90c3e077c0fb8103021f2804034410389da3602074c0e91bb502a6847803d004602ec012824d085a244c8a5816122d6061c55a844711b9008e05d803d004a0feca2b8103085a02a4114810f0642008c1a29340821f077c6a983270e8253d46a58bbb094d02a601e8025002e39946ed81030176515c1268229015103a6182832727f60ccc59592d7160502a6000842d07f653a402e80e9064235d434c869d29ea02a4107864d0942122c087815e81d30c146a9832727f6034c0744103817600f4012824d002e423c45e842d1226354c0b083fb29d23994074c02901d2560413582fa81d3132c48180111d9100f613e802507f6515c12680bb01d2192c37486ed030a2a0c01e8229064e09d4027805d020505567eb8fd31e123b547ce90cd1e95040e9fd864f0a6a35cc0818697060500f6a2b86e90dda2a0c84786ed0c9612843278535098615dc2db85f1007903a61b980bb004a515c1fd824d02de055419f80230642354c25094f50e8203a2011c61f064e520c90789d9004645620aac24d004a02ec0b7837304ea46f40b8832727f613940aa8a9c82e30094027945700ba08a41fd864d1ae647641e683ae82df00041b9832904ea0d541cb830502c2423c45e8913237a38c469d802915f22e7c1ea8ee901b24b5c0b1874520d9058e0b18efe81bb554c68d9477222102ee01284a880bb0fec50080dd007b111c23a40299d2a3cd49878f9e804b00a401e805d04ee09f4012804b002e369c11481711962077c1d58dc0804b04042ab89032292194419083ab26ae16d4a41802480bb05bc01e8029049a10b41308001092e155c182805d0c960c9c05d83e3195605940ba40bb900a369c93e8101211a15f405d910d0a76120a05dc6cf04c200045be8ab5131a3f5c76a82191f6a539405d405d8202125c481930d00ba05ac7e1405d87c605ac02e416f807a00a4126801702de125c0cd864b06da0c9c878858a8337036c7e1416f87c6125c02e819b0c960db41938eed21e211c46b0816e8337125c06d405d9d2a3cd47e98f0b1f9a01747d541978e8607f40cf403d849a00f45bf40d381a62a8a01ec017007a23640cd8017005200f446c83e30362263468a41598ae23b520a6cd7b029a067207ed08d270e328407e8158807b09f413a8029049a005c01e822916fe065c0cdc3212891065e0cb836d2881065e19382f506e61d0419f8dcf0e4e1184776416f850e3c220a6c16d029a080477a41498ae63f5201ed08d1af6346c5069387194244440cb832906e61b3c0cd8d6b029a0f8c0a44029802e05bc8a5921d117a423c01e81c304ee155c08082bd092e18246d381a529064d040148c7b0756109c57d81a2834b45ac08b8ab507560ecc0d241c38aae040415e8497085a11ac02589a9022e369c1d581a581f632c201ec16f092e22f40b0824d04fa09d410880ff007a0eac0d1cfc31da22d64782403da11a125c1f18eed089600f47498ce71cfd00f6a75807d0ebe1d8c86d876f25fa3eac7808f45007a3b320cfd14d06e502de1d583e31dda06c422580b71d26067674d8e8b0c2e3a4205bd4eb00fa1d7c86d92fd1f623ea479680b71e0103fe8468e971e1a3cdc7a78ed91f9e08b402b8095072a03fa0cbc095270e28349f7906516fe1ec43d683e310161d9c43284d71eb505be847824d002e05bc0b0827d04ea065c3679449033742346bd93ef1a3628349c3911116fe32841f18f5b1aae42e470a8f1083330f8c23a8f5b089626da0cbd449028b0dcc9f793870d9605ac0a28f62830728049fe40199ea23d0400c8f4c804b012c012810082e310e40c1416993763e720b1cecb1f3e4bdc7a140d59d361b5c74a40c59e221b5c785409982023e3c3f18f2902e203dc59240399d263c240b1816900723d2c79982891faa158c7eb94e5018a059423a844b01323ea41f184571f3a0184911852f0e620e3204cc0d51e3a20349df87b301320cb48324187830e3ca20cac01f148210ec5bb418b8002016c06c80b108e22a5c07983bb0eee42c440d87f1235a11ca0c3c7e3261e3a1a0c1c5b5009626a407d4179887e3ae20bac05b155e4b5c55c41659ade3a3a062c0c51f1505660a4814b9af63ccc7ea8fd71bc23ea47b08fd91e9608b41c8860d0b46327a0a4cd7b0ae605b40a4814b1df23c44780822f0b4618341c8846681fb03f40a9ce971d261a0474d40fd9af605347998fd51fae3c247d48f611fb23d2c1c8860d01fa168c04a8b42829b15cc0b6867882973d2c7a98ef711623cf20a4cfd7057e0a8c78741459fa63f7c4588f0a8257062c0c6412986da4642093c7b50d49048e70b83fb117d044637486ed22ce113c36f8895029502fe4f9837d00c234ac8cc90e7225a03643f98469017d0416215813107563bb4156806d01ce1132078ca6904b204ec34f81050e2a3c7c45340ef80360dc46e691791a6e1e0c19340eb81560b4a070c39f0055036e1b9930d02d5035e71184632c1903569e783c100b23a7a069cb2b08762c0a062c54f1d0d01b6026839f00d9014e2f68052814335841ba409b83c61f0a049c6a70246126c40290de811f) (ReplayFast.packedGroup 6 0x12e49ee848b243d02960f383270e820bcc9fd80c1080e180a04dc3fb00260ffc23a8a01078a21d419080ea807b0934001801901360784a138017009a06d413a836b292e0554014816d02f23a647448e5d1d0100a607b94e9005200f40088e891f423e8c0b18f591e560b8c14a80570f4e188204dc24d000601341ff83fb0132006423a83c503c201844f9830506aa0e0c3f9877b047609d40aa800102da321c8cc40038132006400b83ab0766093400181e1006a04c424e8d7b21461264080828500d6395417e82e507c6174c0998fc11da23f247e18fbf1f8e12047d9406b84d62d4a001c06b00320264126839f04ea00ac0008435093a12641aa83b3075606d4182847507c6112c0738b93027a029433b8321000618d44bd809b0296018405f91991c8e1dac3b680d90fd6436c43286ab027e447c7d888cd00a6144a052c32705b620144c680a481373f5479b8f651f9e0cd47d6406b803201ac6d08e1f013209341d883ab06d610d43a1809b016f059411d409b8d3a1a641d883ab08ea0f8c3e9846f0a9a1402035c099049a0eac00c801704ea01ac1909449013502a60a480fe813728349f79387013635ac11d406b86d642341d5832705b643c45bf847507c6112c035809b21de02dc0a680a59e660bc47d4409b87c642349c380fd0331026600c8135044e24d40968e1b003101ae79b82f11f5901a67c780a90fc50136a74908d1cf23bd47878f0d1d723bfc2b283a480473284aa98d1b222203741d286cf0ff20dcc2e5938480330064011804901a2013459783ab063e026a026c019004603440638277009209f40269181150e0eaca2b83fb19ca11c437c8069093607bc9c081b2809b0064011800101a2031c13e80b1060a0eaca2b83fb08e22a1c034838502c20c943738d3b00a2013451f890301b241b4ac0805d95f212ea026c7e31f2220747434023809a008c00c8119049a005c182806b0526042472f805d0a4a1be47188a870c5a42949dc81df05aa0b6c18f86c10f961bdc3f7849b0e520e2c05584cd16063f547998e930d1e3e7202ec06b0032042472f804d07f6515c011824d00ba2cbc2169611013242949dc849b05e64c341844099885a0fec04c8559022a240c0f18629068a443419085b30e821c9a02ec06b00320134a2b802302fa060418f842d00ba0d0a035c04d00460064052806b0a4a1be493e88a7064e126c0fe815d22d618242168eef11ba03aa035c017014a01341fd83bb0046093418280cb085a0004130900300d61c841e283c706ea23d46b040cb8132240c499842d2b023bba052c019030205f402683fb0776008c182842d00020984052900300d60f24373406b80023c4c2238061152610ec68b404d8046040400c849d0df20eac499402380320934011804d00d606140848e5f1a8209d43678091064e0b6c0654091863e0db495b406b830a0e046aa806b01c101360118019049a0134048820928ae0fec3678355053a0c9c16d93fb019a1ba43768a83107a03ae6b08366819b09d4065c0f729d203341d487fd10e202acad1827e81570a0474c4091809a0feca2b801900462a1c1aa8119002e0c1409b812f01de0244316849b0dd21bb4323864f05b22a0c3e5848306da1fbc010830f036602ac629806081230064011804d28ae03bc1268161005204bc09b832507f653a4543849f01d60db409481b3022611d434380910896054c065816881df01741a340eb8046013424f8019026e0feca2b805d068e175c09483c908e901360118019049a0134075849d01dd03ae00c80e10032127412680230032355403540d39fba2d8c7db406b87c6013409783ab1dda03ec11580eb068d008e00c837300460824035810907022cbc19e8e5f28ae0fecb088a87041e373c4ac81df03c60872066ce891f3a3e8479589bb040101ae1828017003204641aa802306e609d43658025065201ac31682d90f961fbc0108af91f3e3f7476b87451e9901ae182801906aa0004011837304ea1b2c01294e9041251fc1be824d00d619dc78f869f032602ec55b8af9173e0f5437185ed207a03643f98e07027e07c40a1820081773f6c7cf94071e6901ae193874127f6456424a4025809a12740784023802e0dcc1aa801902320c140c0831f00460a4c0848af703c60cf41678e5f0a5a0d1c3e5914f0fde008401283fb14020852012c3ab00c1008e1928373003209d41aa824d0d96008ca2b8741004900f67338ec1261e3b2a012c3fb063e058408c805d068e06b40128d5305f600a2012c19307f60094223898100d5009669d84750a6e018410f83c51fa6275c4764023803212640cd8019093a0dcc13a86cb02c20f8c0b58fdb1dae3f7c74a8fd31aba3eaa00cc24d002e0c14012803d004602c405d852500320c9c06982290a4a0c9c179883b05ea09dc37c949709424e449cc8271019a1f82069cddb27f60ccc5958b030e7641b406c8000803302ec011803d211e006413b846b0df1006605d8023007a0094a2b8017049a09dc73288d922960584367839707f653a41d487f90ffa172c43880d3085e14bc0c38019057e37b436a40d38c9e16d41388475078e06ba05dc023007a0094a749457049a005c13b80bb01a608a40818321275243940c19482820708a41fd83270e820bcc41d84a91aa653d4087862281a751fca748ddb1a9a3994069867701d3)))) (q (q (ReplayFast.packedGroup 6 0x16548e44013802e008c126800500060084000801929d201a41938025013a02cc07b90992146377c00982cd28e90096a7481b505da11e47828f991f8225bc7474019803e040421a91b9023a0d94013400584ea09f40128021036a000c01c806d003211240028f491da239747e34019800609f4010802504ea00e403680f729d207540e8813906d6008c4f98b1f023a007c33b8355036a0c1423c8477036e111c11a85b9170a1f4c29e840f11a2362400980190002140c05d903d28621b5c4e691b480db07441cf849d000a4fdc08280e0807300841b5827504fa000c0128b1f023a008c0da8017060a08dc70f806d00721a6434e864500f2112405b407988f206dc223823509ee16dc0514039804a00840018b1f023a007c33b80391f8e09347e285c71f823a3c78284fd1e6100e613e80211c3e005c1828003036a008c0128b1f023a09d41b5823700da125c34c84cd0c5a368400f867706aa11e423b83df08562e143e9803927a611bc11f89d90b8e1bc400086ad06fa17b419080a900f22bf453d89b9137a140c0a34079803e047439690e712a61fbc3f58d010f96217416886110cc2157c118898f193d01b600f872d094643bc68d911119424e1c50685c5018a05b4133807901222bf201ccf0f1fba3f4476d858d1f7500960118017049a0c9c0108003060a0dc41b5811d13e60b6c87892f91d263f547eb8f330a8208044528633297e3322011c02303120082011c0e3004300840118525000600e2011c0210046000c00b824d064e0b6c182801f004a1a4c000819506c6009e53d89b9137a37245cd40259f1e3a1c3f187b91e5100860108dcd0046009c010801702320d54a3f8003060a0474126802501360b3c149806c81371f343e588510fde0e0c6338b7680db09d41b986770d9623ec05d402587020092010c023064e0b6c126800300421b3c13a836d21e24be47498fd51fae3d2c799917b0a8238ec3d240218006007c00b8023064e0b6c126802704fa04641aa947f060a0dcc13a811d0bb60ca4010806d05b2127424d87cb29d203dc402930d0fde004c0a091a3170d008608e8b9d0c6600845c68b170fde1fcc3e58791059e139c149856880db3f8c74d8fe51e763b747a9917b0b46431c8ad4027804e373401386770006007c1aa8023002e0c1408e872d049a0c841bd8001002a439c3f787eb0f96013473c8f0f1e1a3bd416c82cf0a820804173892c809b007c131805b023e290200ac01f0bda0dec39683d315fa26e463e89bd1e1e3c3477a814305320052013c01700460c9c16d824d00060c148b6827d04ea4234000809921ce009ca74804d015609fc143806d0d9e11240db820c80db007c4fb82630239009e1828099064e009c1b6806c8133007c57e8a7b137226f46e4814680db43c497c88a4804f45b400f830513ee0474013806d0123098c873406d87a62e7478840278aae065a009cf9d00260ea2011c02700460584001801700da53a4001801f002e0c1412680690d2600040ca836314f626e44de80b50b12073466540698fc63a1c01d806880db040401a91ca807336f4017c1010fc63a1ca74803b0071009e1928023005e53a41cb914b0006005c182806d049a01a43498027127101b60018dbd00730934034402f8046452c0808003002e0c148e5869312721494013d161123209dc000831f0df249f4a41802f004e32ac0ca4027803e072c0ca843b28c63afa011c003049a008c13e8027007200f609b84490556111c23b845b08220b4a01cc16108f21622014c3731a4223ea013c023000612746bd839f000a126413e812f03020c9401486cf1aaa45e4036914f06da038423b842b08964e046d2855b007206f43d4803d0122009a01ecfbd16c63f92013c03d0d02009a01ecfe116c63ee201cc0d31dad00a606d811d1fa63f6c7ef868107b5009e0e98f6080470c7c0138023122609f4013824d02c2005c02682750051008e0138397063e005c25281e304fa09d40114027863e0c9401382112891009e8a5831f064a09340018027092e09f408b8275211a155c24b921d229605840cf86cf007203fc78280df1e923f1c7688907217100e6323855708f211dc1db842b0a66044436d4027849a000c00b8d7b1a364fd423c84770856112c162827504fa05649bd81448007095c001401986763e92009cfd51d26159479940038032000c067801700320264001809d049a004c01383fb07fe11d437583c529d2128430a8d4d1bb6399472d80e8804f09f4001401380320ec4001804b00260f8c1d5827d04ee093404e8099002e586c01c8525007a125c34e80c30642009c1e383c90fa6395422e84b11121009e13e842319623f0c7df89171f6605940138758807b09f40d44039813a32c40d489430e85004e00c80030756012c13b83fd01323bb40618435049a000413e81010762027405883052c360b9472a8d2300261f4c4b984b10fed004e11d8d610071000e00980190136000c223872101320fec01e824d027204c45168eef015a16fc0d38e55079e10a42ac849b0bce38949f283270e2a180a04dc0130032000c1ff83fb007a093409c801708ea1bac50083c707921d742ea80af29d203dc034960d04de2d4c29a84e28027006404c800307f600f4126835503a20754009875d01361c842238415082e029c5c9846306e20dac05283211b12) (q (ReplayFast.packedGroup 6 0x149400e82091a6e002424e83fb093615ec70b87130bce19a4049847104da34fc48185f31ed500be7bd8f7d0a8200ba011c017134e0014001825f0002002c292801d0cee0954455805b006a008c15292e304ee078201ac8ab1ed63a1c7c787e3020238fc1fd88030ff6385c3ed886505b60c741a68512804751b41b2836315790076005801d134e000c3538005011a0bac3e28e1723161b249dd864d02ad00764d380032b51002e00e80230002269c001800b006a02c406780c90186005c57694a10eae02e406c8d6100bd00d600e80230002269c001800b098a0014142826113e634ec00b94a10eae03642f6913b04321eec88f88510ef621ec8ef84b7190e18042ff803700e605cc344803b0dba2cda011c9a700063dcc4d3800500063dac0208017001600747bb8035019e008a01ac9a7000601047bb80051ed6005c005801d050a0984000825f0472008c238828b223e1fac8d68b0300ee4ef41cd402388ea35841e281b107f6425424e82ba803b269c00b800b000a000c00e802300e60104000824f00861d5ca50947f050a098489d90850f75008e00e89a70016000c7b992550e0500764d38017001651fc0028003003a01cc1f8804115da52843ab8001049e036464385ed0eee447c147826100461e5c07292c280470b0456f84a0803b269c00b800b28fe0014001825f000208e400e94a1024a1d5c06c85ed05221eec88f88510ef621ec07980f501620a14381826108e20f6401390030e72143c201829b038a076a00ec9a700060014005825f04720004a3f8f6b0046091400e80b104ee00d445580491a6e33ac93e8d3e806b016c06c80f30eee143488f8291160d00764d380050016000c12f8023048a3d74000828504c23a1476380371ef63df42a0801d07760f8c8018f6d075200fc54087f925ae4424030937922ae11c47b8928f2779008e4d380031ef63df42a080050016005c12f8e17006a0fec21c804b004616d476f9483058100d64d38003000a002c12f80011c2e3b1c1428261003b3dac1fd801d006900ee7c78e870fc63e447c58ec900722a042d38689039d00e674381731f1500d64558efb037e05d2011c3e3093a081c24c802e801b45fc38d8e4e8017008c00280030af2002c0b094e9011a241412f83ff07f6000409182db001a02c413b803500724c0c16e847111b900e600b8d3b0746240c51f83152722036402e40359f1e3a1c3f18f911f163d0401d868911de4da4401807f010605da006c08d04be0fec2bd918f2b5215e46b8800d006a1be4373826f0a6900d6481826b0dcd00367c787e31f2200347644023800a000c2bc95a9003b12740808207006a0e8a005c003000a007402080011d0a05847b58f7b1efa53a47b6935b00fe38fc2d3853901b2200c2f685f9001601541ee88110eea03cc0dc9268803b000c020818d0932000c7bd8f7d0a823dcc02083e3005e12741034005800a000c020835504fa008c353824f011a000401c806f137e007401540398006001402080230002022c046824f04ea09f41aa8237004a00ac30e93d909c200e41fb81d70d4e19dc2f3855b1f8a46d47cc40398d4e4f64afd83eb12e6042c12e402b93e603e4af887390b1e16ec2248471088e09942914025811a007666a83f111be0072011c005000601040398355049e023456b800100434f64a4f80d900f61d5a002c02106da000c13a827d06aa2524002825f047200040118ad70eae527c0138b310bda03644a38b0280471b3c7428f7d1e7e3b1c7b9822f0b46025401b90b71eda0f8c011849d0932081c01c40239d0a3dbc02c83911d8e00dc7bb88ab1df6008c04f81851ea90016001802106da0dfc13a827d031a47048a1825f000a0ffc1fd918f05ba115c05786e6800b06341cf849d0056063424c83e3228605844a48d7b040e3bb423886090d0e0012010c02504ea000c01083fb04be463c2bd8e17012601a4001802504fa008412f83fb07fe1a9c455804f047611c41f9861f011d01a6001802504ea008412f83fb1c2e15ec8c780930319008600180250d4e1274095802080733dec7be8f730a820f8c01740278eae1d1ca4f402584ea09f400b8355000600941ff83fb04be000470b803900d2009c24d8713100a11c4050402784be08e41ee8d3b040e009c0368757293e0c4c3a38d4f19da05cc06a406d840e0df407b94e91d0a3dec7be8f3f1eee3b1c7b68f7f012a168c0b3838f007e0b240908e35236a1b442f687f900ea03642af8e2b227d01a612f82391a7622ac02d802701b201a43ab874705221a240934069840e18b445594e91d0a3dec7be8f3f1eee3b1c7b68efb0cf602542d1803f0b521d1400889090bee227a01cc00304fa09d4012825f07f6385c3a0818d238249448a1837302a2291434f89ab05f204dc06b402580060e7c01283e3007200ac0104039804a0f8c1cf800300560632012c27d002e0d54001802504be08e40008021093a12646bd8207004e00bc3ab8aed293e0c4c3a38e370c6d00be7428f7b1eee3dbc3ad8f74804f016c06c8b3325162c22012c161031a494424e84991af6081c06d800480473a147bd8f771d8e3dfc6ae8f6e804322ac2ce40139d0a3dbc6b38f6c800b3a5476b8fdb1a7a3eaa001c2570026000c00280230042005c0178019963e047400f91b906ca29ec4dc89bd00022e6c40c8ddf0a06) (ReplayFast.packedGroup 6 0xdc2d1800d0afe001c0338f6d1efe242436b8034801b19dc12f86a71c2e1274006401186aa00244f98001000a007c008857f0df640f41bc40118016000c002800900020d5400b8015115604643348e0b04ea09f412a867713e6003c12f89490d4e091c00882931a7256ac0fe849b0d3e00bc2c283131a7e21f466384170bcd005600f8a2b102e2bf2009c019239500368228f6d1ef61e7c7b7400b80020024001800500e6093c005800d002e004c2478f6b1eee4f646e4836506c62844262900480271d5ca508aed01b24f6497c8030801b002c0028009049e096c8c9800f000614943538017001a056c0119483239619a40ec85ac801b0014962804504f60a12005c0170012001413e8003000201cc12783550016003412d8f7b03823b1c2a282751e7e026400f916d0b1e1422006c02115d9002e0048005144e09f412780030cee08dc0058013001a4112009c24f00e607040c78b251e4d002e33b8009000a289c13e8355049e096c00780010006252408e800b208a005477d804d1c8d002e00786691c164e5c2d6820527b21a9cafd86770c9a006c153800b04b9003613e80031c3e16b2004c00d000a007c00085ed0012005c0078161000616c445e81190026149408e91cb1d0e3e443f185c700fe14e446588a100a2016479487b71f06094465f8e170f9615ec82386a72a5618b48ea401380060024007833104ea0d540068009117a046400183dd228616c412a8001002e001434f82930022466c2bf8251006a434c0144011803e17b431687c505ae08e43e487cb223e1fbc45091f114f50036006825b049e002400b8003000a252400885792396008a008c005002e09f400180090002093c869825b12921a9c0068275002235dcafd80870cee004c00e836b044e0f5c15c8279006638e400d401d84b6093c1b9801b08da11e48be80ba803711dc0318fc480270024009836b029d004e0028017001e09f400180090002093c869825b1292003413a800b002301cc00f811b149200a4174885e801b0024002806480130014004825b00e6005c007800301020004127800d002200ac2bc91cb0d26234c36080130882006a008c00d000a007c00085ed22da0024127825b00e6005c007816100060d5413e8275004a081c31680131ef63ddc0e08f3f1ee619ec0238f7d0b463beca7487a11d8e004472e81c90e89004e00f88bf062a4f6453d9463054100360048005001e05fc0bd802d026a38c4004817b023200148b68087049e0004040825b00e6005c007800306aa09f413a8025040e18b424e849b29d200340e08ec705b23cfc28490850f99003609a800f117e0c5410582b70ea2329a004c009000a09440339371000e000c00b801d2286003c0098e7d051a003413b803c8027007409a8005001238c4000801f04a2001c2bf800f06aa09f481e803d198d002600280010006097c00b801d228604d4004802b23961a4c49c88d318f613cc29a8206801300148b680010006097c00b801d001e05841aa8025040e1274a74849b197e588c0098009062a518a004c01f00121d1c5474009803e0c540044035803e17b49d6402ba2da3e3c7b58f8b0d120092013cf7d1efe1b5c7bc4025803e333c2c78a8e804700ec7b5401d8006063200dc0010006001477d8ec7037e0652005c2ab036e068a004c74714f5000e00d825900050016004825b00090026011800b001200144d38067004a06841288109003a09dc18d9420803b005c01180050012166c4d380070016019c01282510002007457681a1021216642c9828504e609bca08921f0e0500760d0829303220cac7be8f6b1eda3c9c7bf801d26b6488c36c8e3d01b2173c48487f90ffe17b428c851d0b46430c43c828f0c724b2c45187b6804b0014033800b001202f2011c009001600148a1818d00ce0684084859904a2008c2688c7b0df9008e00481a1000a001c011400b800a019c005811906aa0014004859b000e15fc4d3827504fa005c1288001004a00ac3ab8aed0df627cc81e8b03004d00ae07b819106563df47b68f7f1d8e3cfc1648f27071e08bc3a280ed012a200c02b81aa804b005c00282510016001c4d38191001200941b6812f02c2001c26882b105c206ec16583e905bd00964d38005001209f400b800b228649442cc859304ea0dcc37f8007032209440b0801d2382166409b802302a21bf43c086fb0cc61b9c02880711f8e0acc7e085971d1d008e0f1849e803b0cac7b688cb1e4d002e0028067000a001c254400984b20016012800b003a269c00180050012005c020808b049e008c01a86a70936021400082550a4a04c43ae85dd0ea21e6c142802b1dde01aa012c00b134e000c0128008806b1a9c24d82550a4a04ec5978107213a17241f58880804700244d380030016093c04580850d4e0954002815b004600d4353861f2bf60f9c2ab89730bba0aba011c017134e000c0048041000a002c127803b058e3c3478785411dea3c24ae888691002021412a85250046240c77f8441074a3ae201dcf8b1dfa3e3c3f183011e5100d630f89130b5a04340fe81f5040a0d446c040238012269c001800b049e0214afd86a704aa001429283e7081225cc220910d0bcd002600589a7000a000c12f802300121a9c4d3849d03f604e41fd918f050a428c04495ab1c2d002600589a70006008c353825f000a))) (q (ReplayFast.packedGroup 2 0x3a140078f7d003e27cc000837d1eda0e3c2a4935b11361fe440187691eee3724a6c87f30fd6447c029805700fa4d8c0b380d925ae40ac0f8400d801600040048003000a003429280110026005a008cf6b00720052006c00b001227cc0078001000600141aa827d04ea004482280151efa3a147638f3f1156) (q (ReplayFast.packedGroup 1 0x3df47428001000e097c7bd8f730a8211e423b842b0c820ed42258f711d8e168404b8b63124e1b3c0138f6f1bea34e2000c003001a00240028def0016) (ReplayFast.packedGroup 0 0x48003000a003c005800d1bde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38556 : (runProg 6 (evenMask 217) (s38556,get4 s38556 0) p38556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h48 h82 h84 h86 h88 h90 h106 h108 h110 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z7382 u40 40),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4644,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z5482 u87 87),Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),Z6444,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z175 84),Z3830,(R (R Z7828 u40 40) u110 110),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4853 u72 72) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2104 u42 42),(R Z5600 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R (R Z6749 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z423 1),Z4100,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,(R Z5004 u96 96),Z1392,Z1392⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5774 u36 36),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3234 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z603,(R Z4418 u90 90),Z603,Z603⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5147 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,Z6122,Z2652,Z2652⟩,⟨Z3413,(R (R Z7238 u18 18) u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7612 u40 40),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R Z4733 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1918,(R (R Z5511 u36 36) u90 90),Z1918,Z1918⟩,⟨(R u113 Z2952 113),Z6540,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z4881 u72 72),Z1254,Z1254⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5645,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R Z3118 u108 108),(R Z6786 u40 40),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z476,(R Z4152 u36 36),Z476,Z476⟩,⟨(R u84 Z1429 84),(R Z5027 u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2525 113),(R Z5806 u38 38),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z7154 u40 40) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4468,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5185,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R (R Z7254 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R (R Z7678 u108 108) u110 110),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R Z4758 u36 36) u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1972 u110 110),(R (R Z5537 u90 90) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2991 u42 42),Z6628,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z3990 u72 72) u87 87),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1294,(R Z4953 u87 87),Z1294,Z1294⟩,⟨(R Z2214 u47 47),(R Z5679 u38 38),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z6901 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4327 u87 87) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1483,(R (R Z5092 u36 36) u87 87),Z1483,Z1483⟩,⟨(R u49 Z2542 49),(R Z5934 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z7191 u18 18) u82 82),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z689,(R (R Z4517 u38 38) u96 96),Z689,Z689⟩,⟨(R Z1788 u36 36),(R (R Z5440 u87 87) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,(R (R (R Z6208 u18 18) u40 40) u82 82),Z2750,Z2750⟩,⟨Z3555,(R (R (R (R Z7273 u18 18) u40 40) u82 82) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7727 u110 110),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z4814 u72 72) u90 90),Z1023,Z1023⟩,⟨Z2013,(R (R Z5558 u38 38) u90 90),Z2013,Z2013⟩,⟨(R u63 Z3037 63),(R Z6700 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4064 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1350,(R Z4971 u90 90),Z1350,Z1350⟩,⟨Z2303,(R Z5731 u96 96),Z2303,Z2303⟩,⟨Z3200,(R Z6985 u40 40),Z3200,Z3200⟩⟩,⟨⟨Z565,(R (R Z4380 u90 90) u96 96),Z565,Z565⟩,⟨Z1510,(R (R Z5112 u90 90) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6018,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z722 u110 110),(R Z4558 u36 36),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1817,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1817,Z1817⟩,⟨(R u86 Z2799 86),(R Z6276 u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3593,(R (R Z7290 u18 18) u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7436,(R u1 Z7 1)⟩,⟨(R u79 Z753 79),Z4688,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z5487 u87 87),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2917 49),Z6464,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z182,Z3843,(R Z7837 u110 110),Z182⟩,⟨Z1142,(R (R Z4862 u36 36) u72 72),Z1142,Z1142⟩,⟨(R u106 Z2110 106),(R Z5607 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,(R (R Z6754 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R Z5010 u96 96),Z1397,Z1397⟩,⟨(R u48 Z2466 48),(R (R Z5780 u36 36) u120 120),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4426 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1630 u24 24),(R Z5152 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6142 u40 40),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3434,(R (R Z7242 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,(R Z7638 u108 108),(R u65 Z28 65)⟩,⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R Z4740 u72 72) u96 96),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1923,(R Z5520 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z6556 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R Z4906 u87 87),Z1273,Z1273⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z5654 u38 38) u96 96),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3122 u108 108),(R Z6825 u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z484 u42 42),Z4158,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1447,Z5034,Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R (R Z5814 u38 38) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R (R Z7177 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4482,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5418 u87 87) u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2717 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3506,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7701 u110 110),(R u65 Z66 65)⟩,⟨(R u84 Z953 84),(R Z4767 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1976 u110 110),(R (R (R Z5542 u36 36) u38 38) u90 90),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3002,(R (R Z6638 u40 40) u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4006 u72 72) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1301,(R (R Z4957 u38 38) u87 87),Z1301,Z1301⟩,⟨(R Z2236 u108 108),(R (R Z5711 u36 36) u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6906 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4338 u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1493,(R Z5097 u87 87),Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z5960,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R (R (R Z7195 u18 18) u40 40) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z694,(R Z4522 u96 96),Z694,Z694⟩,⟨Z1798,(R (R Z5444 u36 36) u87 87),Z1798,Z1798⟩,⟨(R Z2774 u38 38),(R (R (R Z6216 u18 18) u82 82) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3563,(R (R (R Z7277 u18 18) u40 40) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R (R Z7778 u40 40) u110 110),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z4820 u72 72) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2025,(R Z5565 u90 90),Z2025,Z2025⟩,⟨(R u127 Z3051 127),Z6719,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1361,(R Z4977 u90 90),Z1361,Z1361⟩,⟨(R Z2319 u47 47),(R (R Z5750 u96 96) u120 120),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3210,(R (R Z7018 u40 40) u110 110),Z3210,Z3210⟩⟩,⟨⟨Z576,(R (R Z4386 u38 38) u90 90),Z576,Z576⟩,⟨Z1519,(R Z5118 u38 38),Z1519,Z1519⟩,⟨(R u49 Z2610 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R (R Z7226 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R Z4585 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1850,(R (R Z5465 u36 36) u87 87),Z1850,Z1850⟩,⟨(R u63 Z2811 63),Z6312,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,Z7332,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z7567,(R u1 Z12 1)⟩,⟨Z758,Z4702,Z758,Z758⟩,⟨Z1901,(R (R Z5500 u87 87) u120 120),Z1901,Z1901⟩,⟨(R u49 Z2927 49),(R Z6476 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R Z1154 u24 24),(R (R Z4867 u36 36) u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5615 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3095,(R (R Z6758 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z449 65),(R Z4133 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5015 u36 36),Z1404,Z1404⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z5787 u36 36) u120 120),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3251 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4434 u38 38),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5157 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2682 84),(R Z6152 u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3456,(R (R Z7246 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7642,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4745 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1956,(R Z5526 u90 90),Z1956,Z1956⟩,⟨Z2972,(R Z6584 u108 108),Z2972,Z2972⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R Z1282 u90 90),(R Z4911 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2193,(R Z5662 u96 96),Z2193,Z2193⟩,⟨(R u63 Z3127 63),(R (R Z6864 u40 40) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4182,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1464,Z5050,Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z5835 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7181 u18 18) u40 40) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4506,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1752 106),(R (R (R Z5422 u38 38) u87 87) u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2731 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,(R (R Z7264 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7714 u40 40) u110 110),Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R (R Z5548 u36 36) u90 90) u120 120),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R Z3013 u90 90),Z6668,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4018 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1310 u18 18),(R (R Z4963 u87 87) u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2241,(R (R Z5716 u36 36) u96 96),Z2241,Z2241⟩,⟨Z3182,(R (R (R Z6910 u18 18) u40 40) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z544 79),(R Z4362 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1497,(R Z5102 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2570 113),Z5992,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R (R Z7200 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z703,(R Z4534 u96 96),Z703,Z703⟩,⟨Z1808,(R (R Z5451 u87 87) u120 120),Z1808,Z1808⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6224 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,(R (R Z7281 u18 18) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R Z7802 u40 40),Z139⟩,⟨Z1069,(R (R Z4825 u72 72) u90 90),Z1069,Z1069⟩,⟨Z2057,(R (R Z5578 u90 90) u120 120),Z2057,Z2057⟩,⟨(R u127 Z3062 127),(R Z6726 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4081 u36 36),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,(R Z4982 u38 38),Z1369,Z1369⟩,⟨(R Z2343 u110 110),(R (R Z5756 u36 36) u38 38),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3224 u110 110),(R Z7032 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z583,(R Z4402 u90 90),Z583,Z583⟩,⟨(R u86 Z1546 86),Z5133,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2624 113),(R Z6086 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,(R (R Z7230 u18 18) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4598 u38 38),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1857,(R (R Z5471 u36 36) u87 87),Z1857,Z1857⟩,⟨(R u127 Z2846 127),(R Z6336 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,(R Z7348 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7576,(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4722 u120 120),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1911,(R (R Z5507 u87 87) u120 120),Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6492,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3864,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1239,(R (R (R Z4873 u38 38) u72 72) u120 120),Z1239,Z1239⟩,⟨(R u106 Z2171 106),(R Z5623 u38 38),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3101,(R (R Z6762 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1413,(R Z5020 u36 36),Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R Z5795 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z7123 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4458 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5163 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2689 84),Z6166,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3463,(R (R (R Z7250 u18 18) u40 40) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R Z7668 u40 40) u108 108),(R u1 Z37 1)⟩,⟨Z917,(R Z4750 u72 72),Z917,Z917⟩,⟨Z1963,(R (R (R Z5532 u36 36) u90 90) u96 96),Z1963,Z1963⟩,⟨(R Z2986 u42 42),Z6608,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3931 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1287,(R Z4918 u120 120),Z1287,Z1287⟩,⟨Z2204,(R Z5674 u38 38),Z2204,Z2204⟩,⟨(R u63 Z3140 63),(R (R Z6884 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4318 u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1471,(R (R Z5088 u87 87) u90 90),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z5868,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7186 u18 18) u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z679,(R (R Z4513 u36 36) u96 96),Z679,Z679⟩,⟨Z1761,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2739 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,(R (R Z7269 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7719 u110 110),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2006,(R (R Z5553 u38 38) u90 90),Z2006,Z2006⟩,⟨(R u63 Z3025 63),(R Z6684 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4042 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),(R Z4967 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u48 Z2261 48),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3195,(R (R Z6914 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R Z4374 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R (R Z5106 u38 38) u90 90),Z1503,Z1503⟩,⟨(R Z2593 u82 82),(R Z6010 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3335,(R (R Z7217 u18 18) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z718,(R Z4546 u96 96),Z718,Z718⟩,⟨Z1812,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1812,Z1812⟩,⟨(R u86 Z2789 86),(R (R Z6232 u18 18) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3586,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R (R (R Z7823 u40 40) u108 108) u110 110),(R Z163 u36 36)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4840 u38 38) u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z5585 u90 90) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3073,(R (R Z6731 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z406,(R Z4087 u38 38),Z406,Z406⟩,⟨Z1382,(R Z4991 u96 96),Z1382,Z1382⟩,⟨(R u48 Z2351 48),(R Z5762 u36 36),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3228 u110 110),(R (R Z7040 u18 18) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z590,(R Z4414 u90 90),Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5139 u38 38) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6102 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R (R (R Z7234 u18 18) u82 82) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R Z4614 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1866 u108 108),(R (R Z5476 u38 38) u87 87),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2870,Z6416,Z2870,Z2870⟩,⟨Z3632,Z7368,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7389 u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z5483 u87 87),Z1885,Z1885⟩,⟨(R (R Z2885 u24 24) u40 40),Z6448,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z176,Z3831,(R (R Z7829 u40 40) u110 110),Z176⟩,⟨(R u86 Z1122 86),(R (R Z4857 u72 72) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2105 u42 42),(R Z5603 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R (R Z6751 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),Z4104,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z5006 u96 96),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5776 u36 36) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z605,(R Z4419 u90 90),Z605,Z605⟩,⟨(R Z1627 u24 24),(R (R Z5148 u36 36) u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2658,Z6128,Z2658,Z2658⟩,⟨Z3417,(R (R Z7239 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7613 u40 40) u108 108),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z4736 u72 72) u87 87),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1919,(R (R Z5512 u38 38) u90 90),Z1919,Z1919⟩,⟨(R u113 Z2953 113),(R Z6544 u40 40),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R Z4892 u72 72),Z1259,Z1259⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z5650 u120 120),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3119,Z6806,Z3119,Z3119⟩⟩,⟨⟨(R Z481 u42 42),(R Z4153 u38 38),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1430,(R Z5028 u38 38),Z1430,Z1430⟩,⟨(R u113 Z2526 113),(R (R Z5808 u38 38) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4470 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5190 u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,(R (R Z7255 u18 18) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R Z7683 u110 110),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z4759 u38 38) u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1973,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1973,Z1973⟩,⟨Z2992,(R Z6632 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z3994 u72 72) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1295,(R Z4954 u87 87),Z1295,Z1295⟩,⟨Z2229,Z5696,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z6902 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4328 u87 87) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5093 u38 38) u87 87),Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z5950,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R (R Z7192 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z4518 u38 38) u96 96),Z690,Z690⟩,⟨(R Z1789 u36 36),(R Z5441 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,(R (R Z6210 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3557,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u110 110),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R Z7729 u110 110),(R u65 Z117 65)⟩,⟨Z1038,(R (R (R Z4815 u72 72) u90 90) u96 96),Z1038,Z1038⟩,⟨Z2015,(R Z5560 u90 90),Z2015,Z2015⟩,⟨(R u127 Z3045 127),Z6706,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4066 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1351,(R Z4973 u90 90),Z1351,Z1351⟩,⟨Z2304,(R Z5741 u96 96),Z2304,Z2304⟩,⟨Z3201,(R Z6987 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z567,(R (R Z4381 u36 36) u90 90),Z567,Z567⟩,⟨Z1512,(R Z5113 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2598 49),Z6026,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3353,(R (R (R Z7223 u18 18) u82 82) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R Z723 u110 110),(R Z4570 u36 36),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1845,(R (R Z5462 u87 87) u96 96),Z1845,Z1845⟩,⟨(R Z2800 u120 120),(R Z6280 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3594,(R (R Z7291 u18 18) u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7437 u40 40),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),Z4690,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R (R Z5496 u87 87) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6468 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3847,(R Z7847 u108 108),(R u84 Z183 84)⟩,⟨(R Z1150 u24 24),(R (R Z4863 u36 36) u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2112 106),(R (R Z5608 u36 36) u38 38),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3092,(R (R Z6755 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,(R Z5011 u96 96),Z1398,Z1398⟩,⟨(R u48 Z2467 48),(R Z5781 u36 36),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3248 127),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4428 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1631 u24 24),(R (R Z5154 u36 36) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6144 u40 40),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3437,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7639 u110 110),(R u65 Z29 65)⟩,⟨Z811,(R (R Z4741 u36 36) u72 72),Z811,Z811⟩,⟨Z1951,(R (R Z5521 u90 90) u96 96),Z1951,Z1951⟩,⟨Z2961,Z6564,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,(R Z4907 u90 90),Z1274,Z1274⟩,⟨Z2189,(R Z5657 u96 96),Z2189,Z2189⟩,⟨(R Z3123 u108 108),(R Z6834 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z485 u42 42),Z4168,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1452,(R Z5044 u120 120),Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R (R Z5815 u38 38) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4492,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1749 106),(R (R Z5419 u87 87) u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2718 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3517,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7705 u40 40),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,(R (R Z5543 u36 36) u90 90),Z1977,Z1977⟩,⟨(R u106 Z3003 106),(R (R Z6640 u40 40) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z291,(R (R Z4008 u72 72) u96 96),Z291,Z291⟩,⟨Z1304,(R Z4958 u87 87),Z1304,Z1304⟩,⟨(R Z2237 u108 108),(R (R Z5712 u36 36) u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6907 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4346 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R (R Z5099 u87 87) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2549 49),(R (R Z5962 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z695,(R Z4524 u96 96),Z695,Z695⟩,⟨Z1799,(R (R Z5445 u38 38) u87 87),Z1799,Z1799⟩,⟨(R Z2775 u22 22),(R (R (R Z6218 u18 18) u82 82) u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R Z7781 u40 40),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R (R Z4821 u72 72) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,(R (R Z5574 u90 90) u120 120),Z2027,Z2027⟩,⟨(R u127 Z3056 127),Z6722,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4076,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,(R Z4978 u90 90),Z1362,Z1362⟩,⟨Z2339,(R (R Z5751 u96 96) u120 120),Z2339,Z2339⟩,⟨Z3214,(R Z7021 u40 40),Z3214,Z3214⟩⟩,⟨⟨Z579,(R Z4389 u90 90),Z579,Z579⟩,⟨(R u86 Z1534 86),(R Z5127 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2621 113),Z6052,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R (R Z7227 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),(R Z4586 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1851,(R (R Z5467 u36 36) u87 87),Z1851,Z1851⟩,⟨(R u63 Z2814 63),Z6320,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,(R Z7336 u40 40),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R Z7571 u40 40),(R u1 Z15 1)⟩,⟨(R u15 Z759 15),Z4704,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1905,(R Z5501 u87 87),Z1905,Z1905⟩,⟨(R u49 Z2929 49),(R Z6480 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3860,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,(R (R Z4868 u38 38) u72 72),Z1235,Z1235⟩,⟨Z2128,(R Z5616 u36 36),Z2128,Z2128⟩,⟨Z3096,(R (R (R Z6759 u18 18) u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),(R Z4134 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,(R Z5016 u36 36),Z1406,Z1406⟩,⟨(R u49 Z2509 49),(R Z5788 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7107,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5159 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2683 84),(R Z6156 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3458,(R (R Z7247 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7653 u40 40),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4746 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1957,(R (R Z5529 u90 90) u120 120),Z1957,Z1957⟩,⟨Z2978,(R Z6588 u110 110),Z2978,Z2978⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨(R Z1283 u90 90),(R Z4912 u38 38),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2197,(R (R Z5669 u36 36) u120 120),Z2197,Z2197⟩,⟨(R u63 Z3128 63),(R (R Z6865 u40 40) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z496,Z4184,Z496,Z496⟩,⟨Z1465,(R Z5054 u120 120),Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z5855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,Z4508,Z669,Z669⟩,⟨(R u106 Z1753 106),(R (R Z5423 u87 87) u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2732 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,(R (R (R Z7265 u18 18) u40 40) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7715 u40 40),(R u1 Z89 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5549 u36 36) u90 90),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3018,Z6672,Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4026 u72 72),Z300,Z300⟩,⟨Z1311,(R Z4964 u87 87),Z1311,Z1311⟩,⟨(R u48 Z2248 48),(R (R Z5717 u38 38) u96 96),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3185,(R (R Z6911 u18 18) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z545 79),(R Z4364 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R Z5103 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z5994,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R (R Z7201 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z708,(R Z4536 u96 96),Z708,Z708⟩,⟨Z1809,(R Z5452 u87 87),Z1809,Z1809⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6226 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3578,(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R (R Z7818 u40 40) u108 108),Z141⟩,⟨(R Z1075 u87 87),(R (R Z4827 u72 72) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5579 u90 90),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u127 Z3063 127),(R Z6727 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4082 u36 36),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,Z4983,Z1370,Z1370⟩,⟨(R Z2344 u110 110),(R (R (R Z5758 u36 36) u38 38) u120 120),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3225,(R Z7033 u110 110),Z3225,Z3225⟩⟩,⟨⟨Z585,(R Z4404 u90 90),Z585,Z585⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5135 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z6090,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R (R (R Z7231 u18 18) u40 40) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4602 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1860,(R (R Z5472 u36 36) u87 87),Z1860,Z1860⟩,⟨(R u127 Z2849 127),Z6344,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3618,Z7352,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7577,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4726 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R Z5508 u87 87),Z1912,Z1912⟩,⟨(R u113 Z2943 113),(R Z6516 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1241,(R (R Z4874 u38 38) u72 72),Z1241,Z1241⟩,⟨(R u106 Z2172 106),(R Z5624 u38 38),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3108,(R (R Z6763 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z462,(R Z4146 u96 96),Z462,Z462⟩,⟨(R Z1418 u20 20),(R Z5023 u38 38),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2515 49),(R Z5802 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R Z7124 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4462,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5164 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2693 84),Z6168,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3464,(R (R Z7251 u18 18) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R (R Z7669 u40 40) u110 110),(R u1 Z39 1)⟩,⟨Z934,(R (R Z4753 u72 72) u87 87),Z934,Z934⟩,⟨Z1966,(R (R (R Z5533 u38 38) u90 90) u96 96),Z1966,Z1966⟩,⟨(R Z2988 u42 42),(R Z6612 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3935 u36 36),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1289,Z4919,Z1289,Z1289⟩,⟨Z2205,(R Z5675 u38 38),Z2205,Z2205⟩,⟨(R u127 Z3151 127),Z6891,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4322 u87 87),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1478,(R Z5089 u87 87),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R Z5872 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z680,(R (R Z4514 u36 36) u96 96),Z680,Z680⟩,⟨Z1765,(R (R Z5429 u87 87) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R (R Z7270 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R (R Z7723 u108 108) u110 110),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2007,(R (R Z5554 u38 38) u90 90),Z2007,Z2007⟩,⟨(R u63 Z3030 63),(R Z6686 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4046 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z4968 u90 90) u96 96),Z1341,Z1341⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5723 u38 38) u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3196,(R (R Z6915 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4377 u90 90) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,(R Z5107 u90 90),Z1504,Z1504⟩,⟨Z2594,(R Z6012 u108 108),Z2594,Z2594⟩,⟨Z3339,(R (R Z7218 u18 18) u82 82),Z3339,Z3339⟩⟩,⟨⟨(R Z719 u110 110),(R Z4548 u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1813,(R (R Z5456 u87 87) u96 96),Z1813,Z1813⟩,⟨Z2796,Z6248,Z2796,Z2796⟩,⟨Z3587,(R (R (R Z7287 u18 18) u82 82) u110 110),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3826,(R (R Z7824 u40 40) u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1111 86),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2083,(R Z5586 u90 90),Z2083,Z2083⟩,⟨Z3079,Z6737,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z411 1),(R Z4088 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,Z5001,Z1388,Z1388⟩,⟨(R u48 Z2352 48),(R (R Z5765 u36 36) u120 120),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3229 u110 110),(R (R Z7041 u18 18) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z593,(R Z4415 u90 90),Z593,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5143 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R (R Z7235 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R Z4618 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1868 u108 108),(R (R (R Z5478 u38 38) u87 87) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2881 u24 24),Z6428,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3633,Z7369,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7411,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4682 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,(R (R Z5485 u87 87) u120 120),Z1886,Z1886⟩,⟨Z2912,Z6456,Z2912,Z2912⟩⟩,⟨⟨(R u84 Z177 84),Z3832,(R Z7831 u40 40),(R u84 Z177 84)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4858 u72 72) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2107 u42 42),(R (R Z5605 u96 96) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R (R Z6752 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),(R Z4110 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5007 u96 96),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5777 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R Z7046 u18 18) u40 40) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z608,(R Z4420 u90 90),Z608,Z608⟩,⟨(R Z1628 u24 24),(R Z5149 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2669 u20 20),Z6132,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3418,(R (R Z7240 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3697,(R Z7636 u40 40),(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R Z4737 u72 72) u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1920,(R (R Z5518 u90 90) u120 120),Z1920,Z1920⟩,⟨(R u113 Z2955 113),Z6548,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R Z4897 u72 72),Z1260,Z1260⟩,⟨(R (R u106 Z2186 106) u108 108),Z5652,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3120 u108 108),Z6818,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4154 u38 38),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u84 Z1440 84),Z5030,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2527 113),(R Z5809 u38 38),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4472 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5191 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3501,(R (R Z7256 u18 18) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R Z7684 u110 110),(R u65 Z63 65)⟩,⟨(R u84 Z951 84),(R Z4763 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1974 u110 110),(R (R Z5540 u90 90) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u106 Z2994 106),(R (R Z6634 u40 40) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z282,(R Z3998 u72 72),Z282,Z282⟩,⟨Z1298,(R (R Z4955 u87 87) u96 96),Z1298,Z1298⟩,⟨Z2230,Z5701,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R (R Z6904 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4330 u36 36) u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R Z5094 u87 87),Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z5954,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R (R Z7193 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z4519 u38 38) u96 96),Z691,Z691⟩,⟨Z1796,(R Z5442 u87 87),Z1796,Z1796⟩,⟨Z2755,(R (R Z6212 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3560,(R (R (R Z7275 u18 18) u40 40) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,Z7731,(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z4816 u36 36) u72 72) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2016,(R Z5561 u90 90),Z2016,Z2016⟩,⟨(R u127 Z3049 127),Z6712,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4068 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z4974 u90 90),Z1355,Z1355⟩,⟨(R Z2317 u47 47),(R Z5742 u96 96),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3203,(R Z6997 u110 110),Z3203,Z3203⟩⟩,⟨⟨Z573,(R (R Z4382 u36 36) u90 90),Z573,Z573⟩,⟨Z1513,(R Z5114 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2608 49),Z6028,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3355,(R (R Z7224 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4578 u36 36) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1847,(R (R Z5463 u87 87) u96 96),Z1847,Z1847⟩,⟨Z2806,Z6292,Z2806,Z2806⟩,⟨Z3595,(R (R Z7292 u18 18) u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7443,(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z4692,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1899,(R Z5497 u87 87),Z1899,Z1899⟩,⟨(R u49 Z2921 49),Z6472,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3848,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1151 u24 24),(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2113 106),(R Z5611 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,(R (R Z6756 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R Z5012 u36 36) u38 38),Z1400,Z1400⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5782 u36 36),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3249 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4430 u36 36),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1659,(R Z5155 u36 36),Z1659,Z1659⟩,⟨(R (R Z2673 u20 20) u36 36),Z6146,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3451,(R (R (R Z7244 u18 18) u82 82) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7640,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4742 u38 38) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1953,(R (R Z5522 u36 36) u90 90),Z1953,Z1953⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z4908,Z1277,Z1277⟩,⟨Z2191,(R Z5658 u96 96),Z2191,Z2191⟩,⟨Z3124,(R Z6849 u40 40),Z3124,Z3124⟩⟩,⟨⟨Z486,Z4170,Z486,Z486⟩,⟨Z1455,(R Z5048 u120 120),Z1455,Z1455⟩,⟨(R u113 Z2531 113),(R Z5816 u38 38),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4494,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1750,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1750,Z1750⟩,⟨(R u49 Z2719 49),(R (R Z6189 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,(R (R Z7262 u18 18) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7712 u40 40),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4801 u72 72) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1989,(R (R Z5545 u36 36) u90 90),Z1989,Z1989⟩,⟨(R u106 Z3005 106),(R Z6656 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4010 u36 36) u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1307,(R Z4960 u87 87),Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R (R (R Z5714 u36 36) u96 96) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R (R Z6908 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),(R Z4350 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1495,(R Z5100 u87 87),Z1495,Z1495⟩,⟨(R u113 Z2568 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3322,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3322,Z3322⟩⟩,⟨⟨Z697,(R Z4530 u96 96),Z697,Z697⟩,⟨Z1800,(R Z5448 u87 87),Z1800,Z1800⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6220 u18 18) u82 82) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3569,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R Z7788 u108 108),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,(R Z5575 u90 90),Z2028,Z2028⟩,⟨(R u127 Z3057 127),Z6723,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,(R Z4078 u96 96),Z364,Z364⟩,⟨Z1364,(R Z4980 u96 96),Z1364,Z1364⟩,⟨Z2341,(R Z5752 u96 96),Z2341,Z2341⟩,⟨Z3216,(R Z7029 u108 108),Z3216,Z3216⟩⟩,⟨⟨Z580,(R Z4391 u90 90),Z580,Z580⟩,⟨(R u86 Z1535 86),(R Z5128 u36 36),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2622 113),Z6056,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,(R (R Z7228 u18 18) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z735 15),(R Z4587 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1854,(R (R Z5468 u36 36) u87 87),Z1854,Z1854⟩,⟨(R u63 Z2815 63),Z6328,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,(R Z7346 u40 40),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R Z7573 u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4706,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,(R Z5502 u87 87),Z1906,Z1906⟩,⟨(R u49 Z2930 49),Z6482,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R (R Z4870 u38 38) u72 72),Z1236,Z1236⟩,⟨Z2135,(R Z5619 u38 38),Z2135,Z2135⟩,⟨Z3097,(R (R (R Z6760 u18 18) u82 82) u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z452 65),(R Z4135 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R (R Z5018 u36 36) u120 120),Z1407,Z1407⟩,⟨(R u49 Z2510 49),(R Z5791 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z7111 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4448,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5160 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2687,Z6158,Z2687,Z2687⟩,⟨Z3460,(R (R Z7248 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7660 u40 40),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4748 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1960,(R Z5530 u90 90),Z1960,Z1960⟩,⟨Z2980,Z6600,Z2980,Z2980⟩⟩,⟨⟨Z258,(R Z3915 u87 87),Z258,Z258⟩,⟨(R Z1285 u90 90),Z4915,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2198,(R Z5670 u36 36),Z2198,Z2198⟩,⟨(R u63 Z3136 63),(R Z6867 u40 40),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4186,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1467,(R Z5055 u120 120),Z1467,Z1467⟩,⟨(R u113 Z2535 113),(R Z5860 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨(R u106 Z1755 106),(R (R Z5425 u87 87) u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2733 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7716 u40 40),(R u1 Z90 1)⟩,⟨(R u84 Z1005 84),(R (R Z4807 u72 72) u87 87),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z5550 u36 36) u90 90),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z3019 63),(R (R Z6676 u108 108) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4030 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1312 u18 18),(R Z4965 u87 87),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u48 Z2249 48),(R (R Z5719 u38 38) u96 96),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3188,(R (R (R Z6912 u18 18) u82 82) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R Z4366 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R (R Z5104 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2573 113),Z6000,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R (R Z7215 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z709,(R (R Z4542 u96 96) u120 120),Z709,Z709⟩,⟨Z1810,(R Z5453 u87 87),Z1810,Z1810⟩,⟨Z2787,(R (R Z6228 u18 18) u82 82),Z2787,Z2787⟩,⟨Z3579,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z146,Z3816,(R (R Z7819 u40 40) u110 110),Z146⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4828 u36 36) u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z5580 u90 90),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨Z3068,Z6728,Z3068,Z3068⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4085 u38 38),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R Z4988 u120 120),Z1371,Z1371⟩,⟨(R Z2345 u110 110),(R (R Z5759 u36 36) u38 38),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z7037 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z587,(R (R Z4410 u90 90) u120 120),Z587,Z587⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z6098,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R (R Z7232 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4604 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1863,(R (R Z5473 u38 38) u87 87),Z1863,Z1863⟩,⟨(R (R Z2855 u87 87) u120 120),Z6348,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3619,(R Z7363 u40 40),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R Z7584 u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4728 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1913,(R Z5509 u90 90),Z1913,Z1913⟩,⟨(R u113 Z2946 113),(R Z6518 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1245,(R (R Z4875 u38 38) u72 72),Z1245,Z1245⟩,⟨(R u106 Z2182 106),Z5630,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3110,(R Z6772 u40 40),Z3110,Z3110⟩⟩,⟨⟨Z465,(R Z4148 u96 96),Z465,Z465⟩,⟨(R Z1419 u20 20),(R Z5024 u38 38),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2518 49),(R (R Z5804 u38 38) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z7133 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4464,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u120 120),(R (R Z6170 u18 18) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3465,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7670 u40 40),(R u1 Z40 1)⟩,⟨Z935,(R (R Z4754 u72 72) u90 90),Z935,Z935⟩,⟨Z1969,(R (R Z5534 u90 90) u96 96),Z1969,Z1969⟩,⟨(R Z2989 u42 42),(R Z6616 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3974 u72 72),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1291,Z4920,Z1291,Z1291⟩,⟨(R Z2211 u47 47),(R (R Z5677 u38 38) u120 120),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3152 127),(R Z6894 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R (R Z4325 u87 87) u96 96),Z512,Z512⟩,⟨Z1479,(R Z5090 u87 87),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z5914,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7189 u18 18) u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z686,(R (R Z4515 u36 36) u96 96),Z686,Z686⟩,⟨Z1783,(R (R Z5430 u87 87) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,(R (R Z7271 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R Z7724 u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z1016 84),(R (R Z4812 u72 72) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2009,(R (R (R Z5556 u38 38) u90 90) u120 120),Z2009,Z2009⟩,⟨(R u63 Z3031 63),(R Z6688 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4048 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1343,(R (R Z4969 u36 36) u90 90),Z1343,Z1343⟩,⟨Z2295,(R (R Z5724 u38 38) u96 96),Z2295,Z2295⟩,⟨Z3197,(R (R Z6916 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4378 u90 90) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R Z5109 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2595 49),(R Z6014 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3341,(R (R Z7219 u18 18) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R Z720 u110 110),(R Z4550 u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1814,(R (R Z5458 u87 87) u96 96),Z1814,Z1814⟩,⟨(R u86 Z2797 86),Z6249,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3589,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3828,(R (R Z7825 u40 40) u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2096,(R (R Z5598 u36 36) u96 96),Z2096,Z2096⟩,⟨Z3080,(R Z6741 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z414 1),Z4092,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R Z5002 u36 36) u96 96),Z1389,Z1389⟩,⟨Z2358,(R Z5766 u36 36),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z594,(R Z4416 u90 90),Z594,Z594⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5145 u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6112,Z2645,Z2645⟩,⟨Z3399,(R (R Z7236 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1869 u108 108),(R (R Z5479 u38 38) u87 87),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6432 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3635,(R Z7377 u40 40),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7423,(R u1 Z6 1)⟩,⟨(R u79 Z752 79),Z4686,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R Z5486 u87 87),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2914 49),Z6460,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3842,(R Z7832 u40 40),(R u84 Z181 84)⟩,⟨Z1141,(R (R (R Z4859 u36 36) u38 38) u72 72),Z1141,Z1141⟩,⟨(R Z2108 u42 42),(R Z5606 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3088,(R (R Z6753 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R (R Z5009 u96 96) u120 120),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5778 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z612,Z4422,Z612,Z612⟩,⟨Z1629,(R Z5151 u36 36),Z1629,Z1629⟩,⟨(R (R Z2670 u20 20) u36 36),Z6140,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3420,(R (R (R Z7241 u18 18) u40 40) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3699,Z7637,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z4738 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1922,(R Z5519 u90 90),Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R Z6552 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1261,(R (R Z4901 u72 72) u120 120),Z1261,Z1261⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5653 u36 36) u96 96),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3121 u108 108),(R Z6822 u40 40),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4155 u38 38),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5031,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),(R Z5810 u38 38),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4478 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5192,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2713 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3505,(R (R (R Z7258 u18 18) u40 40) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7687,(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R (R Z4765 u72 72) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1975 u110 110),(R (R Z5541 u90 90) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z2997 106),(R (R Z6636 u40 40) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4002 u72 72),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1300,(R (R Z4956 u36 36) u87 87),Z1300,Z1300⟩,⟨Z2235,(R (R (R Z5708 u36 36) u38 38) u96 96),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4334 u38 38) u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1492,(R Z5096 u87 87),Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z5958,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,(R (R Z7194 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z692,(R (R Z4520 u38 38) u96 96),Z692,Z692⟩,⟨Z1797,(R (R Z5443 u87 87) u96 96),Z1797,Z1797⟩,⟨Z2764,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2764,Z2764⟩,⟨Z3561,(R (R (R Z7276 u18 18) u40 40) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R (R Z7749 u40 40) u108 108),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4817 u38 38) u72 72) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2024,(R Z5564 u90 90),Z2024,Z2024⟩,⟨(R u127 Z3050 127),(R (R Z6714 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4070,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R (R Z4976 u90 90) u120 120),Z1356,Z1356⟩,⟨(R Z2318 u47 47),(R Z5746 u96 96),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3208,(R (R Z7017 u40 40) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z574,(R (R Z4383 u36 36) u90 90),Z574,Z574⟩,⟨Z1516,(R Z5116 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2609 49),(R (R Z6034 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,(R (R Z7225 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),(R Z4582 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,(R (R (R Z5464 u36 36) u38 38) u87 87),Z1848,Z1848⟩,⟨(R u63 Z2808 63),Z6300,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3596,(R Z7325 u40 40),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R (R Z7469 u40 40) u108 108),(R u1 Z10 1)⟩,⟨(R u79 Z757 79),(R Z4698 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,(R Z5498 u87 87),Z1900,Z1900⟩,⟨(R u49 Z2926 49),(R Z6474 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1153 u24 24),(R (R Z4866 u36 36) u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z5614 u36 36) u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,(R (R (R Z6757 u18 18) u40 40) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4130 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5013 u36 36),Z1401,Z1401⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z5786 u36 36) u120 120),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3250 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4431 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5156 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2681,Z6148,Z2681,Z2681⟩,⟨Z3452,(R (R Z7245 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7641,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4743 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1954,(R (R Z5523 u38 38) u90 90),Z1954,Z1954⟩,⟨Z2969,Z6572,Z2969,Z2969⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1280,(R Z4910 u96 96),Z1280,Z1280⟩,⟨Z2192,(R (R Z5660 u96 96) u120 120),Z2192,Z2192⟩,⟨(R u63 Z3125 63),(R Z6863 u40 40),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4178 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1456,Z5049,Z1456,Z1456⟩,⟨(R u113 Z2532 113),Z5826,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7180 u18 18) u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4502 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1751,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1751,Z1751⟩,⟨(R u113 Z2727 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R (R Z7263 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,(R (R Z7713 u40 40) u108 108),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1990,(R (R Z5546 u36 36) u90 90),Z1990,Z1990⟩,⟨(R u106 Z3008 106),(R Z6660 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4014 u38 38) u72 72),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1309 u18 18),(R Z4961 u87 87),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2240 u108 108),(R (R Z5715 u36 36) u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R (R Z6909 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4358 u87 87) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1496,(R Z5101 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2569 113),Z5982,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R (R Z7199 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z702,(R Z4532 u96 96),Z702,Z702⟩,⟨Z1801,(R Z5449 u87 87),Z1801,Z1801⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6222 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3572,(R (R Z7280 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R (R Z7798 u40 40) u108 108),(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),(R (R Z4824 u72 72) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,(R Z5576 u90 90),Z2029,Z2029⟩,⟨(R u127 Z3061 127),Z6725,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4080 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1366,(R Z4981 u36 36),Z1366,Z1366⟩,⟨(R Z2342 u110 110),(R (R Z5755 u36 36) u38 38),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3221,(R Z7030 u108 108),Z3221,Z3221⟩⟩,⟨⟨Z581,(R Z4400 u90 90),Z581,Z581⟩,⟨Z1536,(R Z5129 u38 38),Z1536,Z1536⟩,⟨(R u113 Z2623 113),(R Z6084 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z7229 u18 18) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z738 15),(R Z4588 u36 36),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1856,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1856,Z1856⟩,⟨(R u63 Z2826 63),(R Z6332 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,Z7347,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R Z7574 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4708,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1907,(R (R Z5506 u87 87) u120 120),Z1907,Z1907⟩,⟨(R u49 Z2932 49),Z6490,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1238,(R (R Z4871 u38 38) u72 72),Z1238,Z1238⟩,⟨(R u106 Z2170 106),(R Z5620 u38 38),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3099,(R (R Z6761 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,⟨Z1410,(R Z5019 u36 36),Z1410,Z1410⟩,⟨(R u49 Z2511 49),(R (R Z5793 u38 38) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7121 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5162 u38 38) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2688 84),Z6164,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3462,(R (R Z7249 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R Z7667 u40 40),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4749 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1962,(R Z5531 u90 90),Z1962,Z1962⟩,⟨Z2983,(R Z6604 u40 40),Z2983,Z2983⟩⟩,⟨⟨(R Z268 u22 22),Z3923,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1286 u90 90),Z4916,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2199,(R Z5671 u36 36),Z2199,Z2199⟩,⟨(R u63 Z3137 63),(R Z6868 u40 40),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4314 u87 87) u90 90),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1470,Z5056,Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z5867 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,Z4512,Z676,Z676⟩,⟨(R u106 Z1756 106),(R (R Z5426 u87 87) u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2738 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3539,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7717 u40 40),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4808 u72 72) u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2004,(R (R Z5551 u38 38) u90 90),Z2004,Z2004⟩,⟨(R u63 Z3024 63),(R Z6678 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4038 u72 72) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1313 u18 18),(R Z4966 u90 90),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2252,(R (R Z5720 u38 38) u96 96),Z2252,Z2252⟩,⟨Z3194,(R (R (R Z6913 u18 18) u82 82) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R Z4370 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1501,(R (R Z5105 u36 36) u90 90),Z1501,Z1501⟩,⟨(R u113 Z2575 113),Z6006,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,(R (R Z7216 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z714,(R (R Z4544 u96 96) u120 120),Z714,Z714⟩,⟨Z1811,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1811,Z1811⟩,⟨(R u86 Z2788 86),(R (R Z6230 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3581,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z152,Z3817,(R Z7822 u40 40),Z152⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4836 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R Z5584 u90 90) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨Z3071,Z6730,Z3071,Z3071⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4086 u38 38),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨Z2347,(R (R Z5760 u36 36) u38 38),Z2347,Z2347⟩,⟨(R Z3227 u110 110),(R (R Z7038 u18 18) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z588,(R Z4413 u90 90),Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5138 u36 36) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6100,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4610 u38 38) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1865 u108 108),(R (R Z5475 u38 38) u87 87),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2860,Z6412,Z2860,Z2860⟩,⟨Z3620,(R Z7365 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7598 u40 40),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4730,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1917,(R (R Z5510 u90 90) u96 96),Z1917,Z1917⟩,⟨(R u113 Z2947 113),Z6536,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1247,(R (R Z4880 u72 72) u120 120),Z1247,Z1247⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5641,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3112,(R Z6774 u108 108),Z3112,Z3112⟩⟩,⟨⟨Z471,(R Z4150 u36 36),Z471,Z471⟩,⟨(R u84 Z1428 84),(R (R Z5026 u38 38) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2524 49),(R Z5805 u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R (R Z7153 u40 40) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z5184 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2705 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z7672 u40 40),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z4757 u72 72) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1971 u110 110),(R (R Z5536 u90 90) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2990 u42 42),Z6624,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3978 u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1292,(R (R Z4952 u87 87) u90 90),Z1292,Z1292⟩,⟨(R Z2212 u47 47),(R Z5678 u38 38),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3153 127),(R Z6896 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4326 u87 87) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1480,(R (R Z5091 u87 87) u96 96),Z1480,Z1480⟩,⟨Z2541,Z5930,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R (R Z4516 u36 36) u96 96),Z688,Z688⟩,⟨(R Z1786 u36 36),(R (R Z5432 u87 87) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z6206 u18 18) u40 40) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R (R (R Z7272 u18 18) u40 40) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R Z7726 u108 108),(R u65 Z115 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4813 u72 72) u90 90),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2010,(R (R Z5557 u38 38) u90 90),Z2010,Z2010⟩,⟨(R u63 Z3035 63),(R Z6696 u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4062 u87 87),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1349,(R (R Z4970 u38 38) u90 90),Z1349,Z1349⟩,⟨Z2300,(R Z5730 u96 96),Z2300,Z2300⟩,⟨Z3199,(R Z6975 u40 40),Z3199,Z3199⟩⟩,⟨⟨Z562,(R (R Z4379 u90 90) u96 96),Z562,Z562⟩,⟨Z1507,(R Z5110 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2596 49),(R Z6016 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,(R (R (R Z7220 u18 18) u40 40) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z721 u110 110),(R Z4552 u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1815,(R (R Z5459 u87 87) u96 96),Z1815,Z1815⟩,⟨(R u86 Z2798 86),Z6256,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3591,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3829,(R (R Z7826 u40 40) u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4851 u72 72) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2099,(R (R Z5599 u38 38) u96 96),Z2099,Z2099⟩,⟨Z3082,(R (R Z6748 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z415 1),Z4098,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R (R Z5003 u38 38) u96 96),Z1390,Z1390⟩,⟨(R u48 Z2364 48),(R Z5767 u36 36),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3233 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z602,(R Z4417 u90 90),Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5146 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6118,Z2647,Z2647⟩,⟨Z3412,(R (R Z7237 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R Z4638 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1870 u108 108),(R (R Z5480 u38 38) u87 87),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6436 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3637,(R (R Z7378 u40 40) u108 108),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38556 ok38556)
