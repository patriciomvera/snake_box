import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s33246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 11945787428) (lf 57349)) (node (lf 6510092321) (lf 85771570872336) (lf 6510092321) (lf 6510092321)) (node (lf 125357547602052) (lf 1008923970718318644) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314407980) (lf 1044932977064927282) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033271307) (lf 3375481) (lf 801731997163995174) (lf 5033271307)) (node (lf 127554691580040) (lf 94568469331996) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092016033906830) (lf 963883578008715342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1099000918181838922) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 1080971124227833896) (lf 118760544075846) (lf 3422724115)) (node (lf 1089971177395601554) (lf 7896026211044618059816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 108860778528776) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 1044943972181000252) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 117659287601196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258149) (lf 122610042732580) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 7969822179145682452492) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3457359) (lf 972875381952888868) (lf 1204363)) (node (lf 1400995) (lf 8043555114444149587984) (lf 1400995) (lf 1400995)) (node (lf 7047012361) (lf 1008906380142968886) (lf 7047012361) (lf 7047012361)) (node (lf 16980484269) (lf 122608834625596) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997286160605194) (lf 3506559) (lf 108863060230186) (lf 9887652997286160605194)) (node (lf 8633913991695816810658) (lf 7084369465202851627036) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12470512451469747699730) (lf 131956428636256) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 1099000919121363032) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 963864889196724268) (lf 129756868477016) (lf 1243008891726479364)) (node (lf 31339638464533) (lf 131952670539816) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103322218653) (lf 1044912086343999500) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 8560117987306438590472) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280084) (lf 1135014320964337722) (lf 9003056050843736145988) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 837765192095268910) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 12819185706) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 9003056020057410568204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 1044942872669356068) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8265006115321614434320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772377291) (lf 9298167921729048674362) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 909834883244310596) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611119757) (lf 89620667072540) (lf 107764085456946) (lf 11611119757)) (node (lf 130303739125901) (lf 131951865233436) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415315) (lf 14965792828) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943320) (lf 8559919828922833928200) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642899) (lf 107214061633582) (lf 8560181060790966075442) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 8264925065921484406828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 1004410478975811604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 9003056017858387312648) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489035404) (lf 14362894422) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 95509714816837451367415836) (lf 11677925422) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132506789404841) (lf 14966882372) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 127553281785876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1062977062656868388) (lf 11208351879)) (node (lf 22542605918217) (lf 9298167898639304491024) (lf 22542605918217) (lf 22542605918217)) (node (lf 1941645) (lf 981890279936835648) (lf 1941645) (lf 1941645)) (node (lf 17248952557) (lf 945864786217418822) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 13288128572) (lf 13892968591)) (node (lf 855780147877691534) (lf 9297933724652820332584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034163414) (lf 1004403881100640264) (lf 15034163414) (lf 15034163414)) (node (lf 16846250203) (lf 1098953083654012936) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416458889) (lf 131948912074804) (lf 8560199078488010473528) (lf 12416458889)) (node (lf 35737953558569) (lf 819749698234925100) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876163) (lf 122606686879780) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 6789149493632830849036) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 1080987068958376032) (lf 1826977) (lf 1826977)) (node (lf 106115624272032) (lf 1135009369000722484) (lf 106115624272032) (lf 106115624272032)) (node (lf 109412288176133265261412394) (lf 15570821224) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391803) (lf 8117540251321749930004) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 13288128548) (lf 155659)) (node (lf 15100813469) (lf 756683905725431824) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 1135026961187029044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 909828286174543928) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476770955) (lf 3506553) (lf 882796790993616934) (lf 11476770955)) (node (lf 1400875) (lf 783712100559470620) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 9298167932724164952142) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250681396) (lf 1044950569250971730) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570453523) (lf 1135014319756378152) (lf 134153707094086) (lf 5570453523)) (node (lf 31339638579237) (lf 9297978760649094119464) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057693) (lf 860280996711710732) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 120955406614536) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 927848738104918074) (lf 1098997064119550012) (lf 14698111123)) (node (lf 138001260109995) (lf 11543707692) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 127550328922148) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 972854491232043020) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3227987) (lf 101159096746020) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 9297933711458680799248) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7047159817) (lf 105565599039546) (lf 7047159817) (lf 7047159817)) (node (lf 7584211023) (lf 122609640030268) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940491) (lf 756694357259911184) (lf 127554758180906) (lf 9731940491)) (node (lf 1417261) (lf 8264979100320919928860) (lf 1417261) (lf 1417261)) (node (lf 120410953375891) (lf 138554572243056) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 1099005865245966440) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243022086335799300) (lf 1008900885470511148) (lf 134155183489116) (lf 1243022086335799300)) (node (lf 64325524299813) (lf 963862687287787560) (lf 64325524299813) (lf 64325524299813)) (node (lf 794719) (lf 122605478903828) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 990866690986704904) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 105564055994432) (lf 9002983994349209714758) (lf 86322065875085)) (node (lf 68723570860077) (lf 1080959575597154350) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257831) (lf 990885382885965866) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 891794094777729044) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1044943972181000228) (lf 10000375941)) (node (lf 100616656707719) (lf 113259361976336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663173) (lf 8043708263219759530048) (lf 1663173) (lf 1663173)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 837759151358033948) (lf 134152364916786) (lf 5301739535)) (node (lf 129753983303820) (lf 9298167905236374257692) (lf 129753983303820) (lf 129753983303820)) (node (lf 118211661586583) (lf 1004384089891045384) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 9002677715489687502856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10134659209) (lf 107214866432052) (lf 9003001997752602951730) (lf 10134659209)) (node (lf 101717107859607) (lf 837764092583641132) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272225) (lf 1004413777510744084) (lf 15101272225) (lf 15101272225)) (node (lf 8658067569) (lf 8559955859918876213260) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 16107724912) (lf 778273) (lf 778273)) (node (lf 516143) (lf 864791188308672564) (lf 516143) (lf 516143)) (node (lf 1080992019110461608) (lf 13557555274) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408175) (lf 7231925398996240449556) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 765703200144965670) (lf 13356032135)) (node (lf 57727112241161) (lf 6346436651858344083484) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 9298167925027583557696) (lf 15906611341) (lf 15906611341)) (node (lf 7852679251) (lf 1044943972181205062) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 819747502097350696) (lf 15838576700) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 8264925063722461151272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978123) (lf 882780300131205128) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 8117315064743311228936) (lf 2072701) (lf 2072701))) (node (node (lf 828750302433935496) (lf 837769597188259894) (lf 8560262128882793775160) (lf 828750302433935496)) (node (lf 66524816023605) (lf 7600923344060025405484) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 122607492284452) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 7969759128750899150860) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 1153027620231119008) (lf 1080969471201902644) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 15839518828) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 765703198936973348) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 14764703780) (lf 1138821)) (node (lf 12953329809) (lf 8264898028930557345808) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 105565330604086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 972878680957845560) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3375485) (lf 8707745999584586399782) (lf 11476885643)) (node (lf 102816082665643) (lf 864776894657495068) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974417) (lf 119861129461846) (lf 1974417) (lf 1974417)) (node (lf 138554908754148) (lf 1099000918718709842) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161191059) (lf 878301994438541356) (lf 129755928952906) (lf 14161191059)) (node (lf 33538661834773) (lf 8265006128515753967656) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101305051) (lf 860285394758287372) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609204256988) (lf 7305712368694143107080) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8043618171440365453450) (lf 981886984287633466) (lf 1099005860212703292) (lf 8043618171440365453450)) (node (lf 1126004372998078634) (lf 8265123224305089069100) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443580645) (lf 12819152934) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1098979471933243428) (lf 1409359877)) (node (lf 1368103) (lf 927820693310439440) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 9298023806540972556346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 122610311200828) (lf 7449927727) (lf 7449927727))) (node (node (lf 95117487743109) (lf 864780748316999696) (lf 828755793951522858) (lf 95117487743109)) (node (lf 33538124898317) (lf 8265006121918684200988) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 8855446081551400173658) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 6272523563778688778248) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 94568939716652) (lf 828760191998033970) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 8855446054063609479208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843423) (lf 9932890132) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 9002893888271801679880) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 8560280153176907939914) (lf 121506840682645)) (node (lf 68723839311925) (lf 7600923345159537033262) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 12348809272) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 91269397528596) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3514795) (lf 972892974139195428) (lf 1105927)) (node (lf 127005875298439) (lf 123154966773776) (lf 127005875298439) (lf 127005875298439)) (node (lf 13624713357) (lf 119859653066816) (lf 13624713357) (lf 13624713357)) (node (lf 1657395039200723052) (lf 1004423676336767044) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 963877533110681628) (lf 111063023042616) (lf 9731956875)) (node (lf 25841409253391) (lf 6715389554328785485864) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061472918) (lf 747672311309844488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 828737101985251336) (lf 8389615675) (lf 8389615675))) (node (node (lf 14563860617) (lf 1335348) (lf 1044936275599523896) (lf 14563860617)) (node (lf 9076653869361651925158) (lf 963864884029063212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 990873288258060308) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 76969840771084) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 1008923977362178134) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 1080963973643681844) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 14966997074) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 9002812830075578630164) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907719) (lf 3457393) (lf 11140562982) (lf 9731907719)) (node (lf 57728185999369) (lf 92369446043676) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339945998) (lf 117661569302606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971768328) (lf 864783498371137576) (lf 115461874925636) (lf 1224996691971768328)) (node (lf 63225878470707) (lf 927833887449972776) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 765686707470549000) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 972878685320429704) (lf 13087719478) (lf 9003002001051137835064) (lf 972878685320429704)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 1925283) (lf 107758515421220) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 108861046964236) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 138549404860536) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 1080977167783411764) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 860288695843356722) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 91263491948580) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 828760191729549348) (lf 1138823)) (node (lf 319523) (lf 6715389541134645952528) (lf 319523) (lf 319523)) (node (lf 7047012421) (lf 9298023804341949300790) (lf 7047012421) (lf 7047012421)) (node (lf 16175177901) (lf 1062950674377728056) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 3506557) (lf 8707908129171172032550) (lf 1155085)) (node (lf 129205167038635) (lf 981870486713958428) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618214931) (lf 123159932829786) (lf 50033618214931) (lf 50033618214931)) (node (lf 138554908754148) (lf 1044953867785855064) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161240211) (lf 927836092177694764) (lf 127557442535506) (lf 14161240211)) (node (lf 64324987412501) (lf 113260972589096) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832853149) (lf 1004411577950584844) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 828737102253850632) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 1080971125435793466) (lf 8560262135479863541828) (lf 33537050976269)) (node (lf 35738222026805) (lf 1080958476622889004) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 945847187588923430) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 8117540246923703418892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 134148203708452) (lf 2483134469)) (node (lf 56628540203047) (lf 1134986279256490000) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 12483231802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 891820491177246788) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611021453) (lf 756694358065217564) (lf 8560172049193664806954) (lf 11611021453)) (node (lf 59927477723173) (lf 8043708243428550230044) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 1080987063925211232) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 7231754255613330292744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237127) (lf 11678277678) (lf 1098976173398392882) (lf 1237127)) (node (lf 65424633258023) (lf 1134999473396580392) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 1004403881905946644) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 8560262102494514708488) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 113262784872526) (lf 9003056061838852423768) (lf 8117288054694580748428)) (node (lf 33538661785629) (lf 8265069182209072152622) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098345) (lf 1826876) (lf 8121098345) (lf 8121098345)) (node (lf 3506473) (lf 107762072190996) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 1062968266563715108) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 8265123208911926280208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1941701) (lf 138551351017536) (lf 1941701) (lf 1941701)) (node (lf 16175194349) (lf 1098986074036666436) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 127555697705016) (lf 11745222795)) (node (lf 96218744414351) (lf 7895981175048344272936) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769431) (lf 801715506838388744) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 909801896485879816) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563942549) (lf 123156241842228) (lf 8560172056890246201400) (lf 14563942549)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 1062930883168428052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 1044912086343516172) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 119854821228611) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 12482723892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 14765514844) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 1098959680723976212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342585993) (lf 3178869) (lf 120957419880486) (lf 11342585993)) (node (lf 128104447402121) (lf 9297915703657241051164) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197967) (lf 13825409102) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 1004423676739420234) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 981877088682983464) (lf 129755526299716) (lf 10805715085)) (node (lf 133602945163411) (lf 1008898681950601256) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 990866691188293640) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 97865662087176) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 1008913531129298998) (lf 990899676335603772) (lf 6107144219)) (node (lf 1531963) (lf 7896134299634698403884) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 111057050353700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 127552744914956) (lf 3244301) (lf 3244301))) (node (node (lf 4362346525) (lf 702640710196887568) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 15033172020) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 882803389875388466) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 1098969576328445988) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 12348489764) (lf 90117)) (node (lf 1319069) (lf 8855139796094808195088) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1080981565829988404) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 122607895019576) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5033517067) (lf 3424633) (lf 9002812839971183280166) (lf 5033517067)) (node (lf 1044936279962468488) (lf 8264916049926136627228) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1843407) (lf 8265123242996786741326) (lf 1843407) (lf 1843407)) (node (lf 68727597867061) (lf 1004421478253002834) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 92369916461096) (lf 120959567364166) (lf 5570207763)) (node (lf 1089973376418857106) (lf 8264961092519480180776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 860268902083624972) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 111059801817096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 1098987168514752572) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 119858310889516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 120952655151140) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8560117989505461846028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3490127) (lf 990889780730806308) (lf 1335435)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 7047159877) (lf 1080963974181027894) (lf 7047159877) (lf 7047159877)) (node (lf 9298240007368016167084) (lf 111057050353724) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997285959254020) (lf 3539327) (lf 111062083518506) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 100066027552796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12470512453668770955282) (lf 15033368672) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896951) (lf 1044956066809110620) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243022086335799314) (lf 963877534184423468) (lf 134154915053656) (lf 1243022086335799314)) (node (lf 64325255864357) (lf 11275272232) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353181) (lf 1062954524816015372) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 882780298319200264) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 9003074065242245660740) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 864786790262145070) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 882810541734133802) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 9932406804) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3342685) (lf 1062957271447273508) (lf 9463472261)) (node (lf 100617059377319) (lf 8855301925681393827856) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698504331) (lf 9298239979323086733370) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1004413780731969604) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 107212853116956) (lf 118759201898546) (lf 6346382602072256233604)) (node (lf 11611226252) (lf 10469965852) (lf 11611226252) (lf 11611226252)) (node (lf 119311441748119) (lf 860264503768612872) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943288) (lf 666607514057605128) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 100066497314868) (lf 9002902918560800620594) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 783720901215895596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450662432) (lf 891794096455729172) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 666609713080860684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 14631329882) (lf 270363) (lf 270363)) (node (lf 532543) (lf 1008901982096457774) (lf 532543) (lf 532543)) (node (lf 132506789388457) (lf 13289119814) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 129752305074196) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1099005860212703268) (lf 13355835527)) (node (lf 57727112241189) (lf 1080943083460100112) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611397) (lf 9298140903429819285568) (lf 15906611397) (lf 15906611397)) (node (lf 17248952553) (lf 945864779774967878) (lf 17248952553) (lf 17248952553))) (node (node (lf 7600842263877932630150) (lf 774711505823563816) (lf 14496235580) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 783718697629237288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 74773166522376) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 91268592222216) (lf 16846250171) (lf 16846250171))) (node (node (lf 14563942537) (lf 131954482479156) (lf 8707773031077955321912) (lf 14563942537)) (node (lf 66524816023607) (lf 7084387488397454164012) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 1564708) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 8560036924712169029644) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269911) (lf 123156242038880) (lf 1269911) (lf 1269911)) (node (lf 140750441922744) (lf 927847081589604404) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040960235) (lf 15571083368) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 8560262109091584475156) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 13556596772) (lf 286739)) (node (lf 1319057) (lf 6715371526736136437776) (lf 1319057) (lf 1319057)) (node (lf 118211393151111) (lf 1080987063388209204) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 1004413779926663224) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624254603) (lf 3539321) (lf 1044926379994873894) (lf 13624254603)) (node (lf 32438747504683) (lf 95667980976156) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190289) (lf 1080977168320561230) (lf 15101190289) (lf 15101190289)) (node (lf 13724918087124272316468) (lf 1062964973599031378) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10134659219) (lf 94568939159596) (lf 118760812511306) (lf 10134659219)) (node (lf 31339638579221) (lf 7084387486198430908456) (lf 31339638579221) (lf 31339638579221)) (node (lf 1567320846489067610) (lf 765688908842614796) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606975708) (lf 127552476479496) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 13087752250) (lf 1044956066809086012) (lf 12550627467)) (node (lf 138001260109979) (lf 138550008840236) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564517) (lf 129749620613156) (lf 7852564517) (lf 7852564517)) (node (lf 3227925) (lf 990868890009960460) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 972878680487821348) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 95667175669776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477237858288320520) (lf 8265006138411358617658) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7584210991) (lf 118753631862844) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 774708755769425936) (lf 129753781469226) (lf 95118293049483)) (node (lf 33538124898341) (lf 9297996768450533867548) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 16912449656) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 5460866824533992112136) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 1008913530458210348) (lf 129757942218856) (lf 10537312403)) (node (lf 64325524299797) (lf 8265123222106065813544) (lf 64325524299797) (lf 64325524299797)) (node (lf 778331) (lf 747678908379611156) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1044909887320457224) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 1135012670153392192) (lf 9003056051943247773766) (lf 121506572230805)) (node (lf 68723570860061) (lf 1135002771930906670) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 12819251250) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 972858889278357524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 1062958370958917668) (lf 13221601413)) (node (lf 127005875314855) (lf 8265069165716397735952) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810635) (lf 927847084408291392) (lf 1810635) (lf 1810635)) (node (lf 62129856946281) (lf 972885278027612228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 864780749122306076) (lf 12348522552) (lf 5301723147)) (node (lf 129753983303820) (lf 1080949680529866780) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061571270) (lf 105012487553032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 747672307484622856) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416376981) (lf 105564055535668) (lf 9003056040948131495986) (lf 12416376981)) (node (lf 135802102669479) (lf 864785690750517292) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821409) (lf 945837291984273428) (lf 17248821409) (lf 17248821409)) (node (lf 8658067553) (lf 747674506507878412) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 1597560) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 927841584031383604) (lf 1581247) (lf 1581247)) (node (lf 128108541542568) (lf 13556768842) (lf 128108541542568) (lf 128108541542568)) (node (lf 3162419) (lf 7305712375291212873748) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 8707628905994274553894) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 756690502795198492) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970471896088716) (lf 1080969471739166784) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679219) (lf 1062958370959122502) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 878301994170105896) (lf 16375513148) (lf 1224988445433233416)) (node (lf 1466419) (lf 819747494782468136) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1004410478170505224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 8560036922513145774088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972865490509791368) (lf 878304194132918326) (lf 9002983986652628320312) (lf 972865490509791368)) (node (lf 66524279119913) (lf 105564659515436) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892515) (lf 105015708942372) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 101164465455116) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 131954482544752) (lf 1237135) (lf 1237135)) (node (lf 1597507) (lf 1135012667535654964) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 16376127604) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 11140382756) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 15570108452) (lf 1204357)) (node (lf 15101075617) (lf 756683910288834576) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 1004423675531460664) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 3391869) (lf 8707773021182350671910) (lf 13624369291)) (node (lf 96218878664843) (lf 927827290380206108) (lf 96218878664843) (lf 96218878664843)) (node (lf 131956429406352) (lf 123159664394326) (lf 131956429406352) (lf 131956429406352)) (node (lf 138554908754148) (lf 990910671653404760) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013723795) (lf 837764099630121004) (lf 134153975529546) (lf 12013723795)) (node (lf 64325524299827) (lf 8855301938875533361192) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103322218715) (lf 76972189777932) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 7969795155348894924808) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 981891933633462330) (lf 7969885260326791331908) (lf 1286173)) (node (lf 1126004372998078618) (lf 8855446056262632734764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241477) (lf 14966636582) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 7969885229540465754124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 118753161871396) (lf 2483101701)) (node (lf 30239724216359) (lf 9664102416) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 113262180548666) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 129749620613180) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940485) (lf 13087408144) (lf 972870983906459690) (lf 9731940485)) (node (lf 59927477723179) (lf 864776898415689756) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 1008926171352268890) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 76974940848136) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691175955) (lf 107213927415852) (lf 8560118010396182773810) (lf 3691175955)) (node (lf 1499191) (lf 1008898683561574440) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 14966489108) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7969885227341442498568) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 981897981551394894) (lf 8560262143176444936274) (lf 121506840682637)) (node (lf 35738221912093) (lf 105564793733166) (lf 35738221912093) (lf 35738221912093)) (node (lf 15503777959) (lf 14966784056) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 97866467393556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 1062964968028782628) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 131951059927056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832722061) (lf 123158187999296) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723048) (lf 1044942872669577284) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956871) (lf 981891931620196380) (lf 115461069619256) (lf 9731956871)) (node (lf 61026049810471) (lf 6862963506918730334248) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 12818907144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 74770817515528) (lf 8255135803) (lf 8255135803))) (node (node (lf 14564139159) (lf 1597492) (lf 1098979471933276216) (lf 14564139159)) (node (lf 9076653869361651925142) (lf 1008900880973856812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 1004423673115541524) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 891789696731217932) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 1080981571400237142) (lf 778263) (lf 778263)) (node (lf 1581121) (lf 1135007169977434164) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 14497079384) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 828743699323617300) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520455) (lf 3482023) (lf 107763280150566) (lf 11342520455)) (node (lf 10920940896786378440712) (lf 8264898035527627112476) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920488879339913230) (lf 119860592590926) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 972888576562495562) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 927848736896958504) (lf 118760409858116) (lf 9731956877)) (node (lf 92487031301390908245950482) (lf 11274715176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 945860934235734024) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 7231889363602151653384) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320413320) (lf 981884785264377910) (lf 9003056044246666379320) (lf 972878685320413320)) (node (lf 12416639145) (lf 8855301941074556616748) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 122608700391460) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 111060070252556) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 138551552344184) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 1135020364117164084) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 1004403883919212594) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 990883183660941348) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 97860561813540) (lf 1204359)) (node (lf 352291) (lf 7084324422609508073488) (lf 352291) (lf 352291)) (node (lf 4765294601) (lf 113261912113206) (lf 4765294601) (lf 4765294601)) (node (lf 16980484325) (lf 1098983324787834936) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559941) (lf 3539325) (lf 101166478721066) (lf 15944059559941)) (node (lf 129204227498123) (lf 1008892084880834588) (lf 129204227498123) (lf 129204227498123)) (node (lf 63228026183699) (lf 131956025983066) (lf 63228026183699) (lf 63228026183699)) (node (lf 16913440996) (lf 1062968266563772504) (lf 16913440996) (lf 16913440996))) (node (node (lf 14161436819) (lf 927848737165393964) (lf 129756465823826) (lf 14161436819)) (node (lf 33538930286629) (lf 117659019165736) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053766813) (lf 909804096918732812) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 7231952413996934955016) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 102265521111098) (lf 9002983993249698086980) (lf 51129237020685)) (node (lf 35738222026797) (lf 9298239971626505338924) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 972868785353195558) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 8560262104693537964044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 891820483057057828) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 7084369458605781860368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 138550948364346) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 891820484734795844) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 878294296783290396) (lf 8560181056392919564330) (lf 95118293049477)) (node (lf 59926403915789) (lf 8265069172313467502620) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 9298240000213807661152) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 7305541231908302716936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 13087653934) (lf 8117450195821876772914) (lf 1499287)) (node (lf 65424633258007) (lf 783720896652492844) (lf 65424633258007) (lf 65424633258007)) (node (lf 12987084341976450695256) (lf 122605479100436) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023647) (lf 9002983960264349253640) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 1135020366734786638) (lf 9003056064037875679324) (lf 990879889489084564)) (node (lf 68723570810925) (lf 117659421818926) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642281) (lf 13153894463) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 108861583835156) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 1098997064119549988) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 981863891657768976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613965) (lf 963875881427320896) (lf 1613965) (lf 1613965)) (node (lf 16175194345) (lf 1099000917779185732) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706443) (lf 89620667629596) (lf 129754720993336) (lf 13892706443)) (node (lf 131403384971431) (lf 8264916056523206393896) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901719) (lf 1004400582565707784) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 972852292208590856) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416360585) (lf 123158389325876) (lf 7969885253729721565240) (lf 12416360585)) (node (lf 35737953558581) (lf 7600878308063751618604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 1062972117538930708) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1062926485121433612) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 1135026963804553306) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601568) (lf 981886979388424244) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960523) (lf 14764728412) (lf 7449960523) (lf 7449960523)) (node (lf 3506487) (lf 9002893894868871446548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 756683911430455428) (lf 3277173) (lf 127554489745446) (lf 756683911430455428)) (node (lf 128105521160329) (lf 774704901304713244) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 138552290541646) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 1044946171204460618) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 1008898686447255592) (lf 134153572876356) (lf 10805715081)) (node (lf 133603213598867) (lf 1080956277062271016) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 1004423672310235144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 101164197019656) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959644179) (lf 1080971125167358006) (lf 1044942872669356092) (lf 3959644179)) (node (lf 33539064487979) (lf 8265069181109560524844) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 122609103093796) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 129751768203276) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 6715317483540607893520) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 16107044916) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1004413779524010034) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 11408850980) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 491556) (lf 155653)) (node (lf 10805813393) (lf 702640714760290320) (lf 10805813393) (lf 10805813393)) (node (lf 5839118407) (lf 1135024762163740724) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314358828) (lf 882806688410271800) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9597722763) (lf 3449251) (lf 828753594928267302) (lf 9597722763)) (node (lf 1044936279962468488) (lf 774704905868115996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1974479) (lf 8855419053356566134862) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250681444) (lf 990907373118521426) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570224147) (lf 107213658980392) (lf 127556637229126) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 8855256902879259574312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 76972189581324) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 115457848393736) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 990910671452045372) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 123156845821996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 122610311200804) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 8707691942095406694412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3162451) (lf 1044932977064558628) (lf 1597579)) (node (lf 29140078370853) (lf 8855211853688846254096) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973254153) (lf 1135007169977974838) (lf 5973254153) (lf 5973254153)) (node (lf 1957999) (lf 122609103093820) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605188) (lf 92369916026920) (lf 118758665027626) (lf 9887652997286160605188)) (node (lf 8633913990596238000266) (lf 9297978754052024352796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222074355730) (lf 138553498501216) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 1062970465587028060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243022085866012676) (lf 981879287706239020) (lf 127558113624156) (lf 1243022085866012676)) (node (lf 64325255864341) (lf 138549740404776) (lf 64325255864341) (lf 64325255864341)) (node (lf 1135030266232520860) (lf 1062926485121916940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 891787497708158984) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 981890282822516800) (lf 7969903275824812474438) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 11677368366) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 882798991828877354) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 801722100888141844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1098986069003108388) (lf 10000343173)) (node (lf 96218610196615) (lf 864770301345923088) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772246155) (lf 1135009369001230394) (lf 15772246155) (lf 15772246155)) (node (lf 16040714415) (lf 945863686705791044) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 819744752848519196) (lf 127555295051826) (lf 1171471)) (node (lf 15839109290) (lf 138548935098396) (lf 15839109290) (lf 15839109290)) (node (lf 135804250415303) (lf 1004379691844468744) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 81372987424776) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 107214597963828) (lf 8560262125584258891826) (lf 14429642887)) (node (lf 101717107957927) (lf 9297942734051098345516) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305049) (lf 1004411578487455764) (lf 15101305049) (lf 15101305049)) (node (lf 2105473) (lf 81373255860236) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 15033172003) (lf 270359) (lf 270359)) (node (lf 516155) (lf 1135002771931463726) (lf 516155) (lf 516155)) (node (lf 131957033582820) (lf 13288333382) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457325) (lf 134150351650836) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 1099008059235991588) (lf 11208417415)) (node (lf 31338833174537) (lf 9298239956233342550032) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832672909) (lf 8855446067257749012544) (lf 14832672909) (lf 14832672909)) (node (lf 1153054011731837160) (lf 972886377069330495) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 878296496611885096) (lf 14764703804) (lf 1187857)) (node (lf 1071961176664260750) (lf 7084333443002902364200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 122604673794056) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 6789149491433807593480) (lf 16846119099) (lf 16846119099))) (node (node (lf 14564139169) (lf 138549404860468) (lf 9002920936257845018680) (lf 14564139169)) (node (lf 66524279136297) (lf 102266124582956) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 778276) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 93467883945996) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269903) (lf 123158389522528) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 12885426228) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 15839256684) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 9002983966861419020308) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 14093533220) (lf 77978150488493595035746308)) (node (lf 1581217) (lf 7084306408210998558736) (lf 1581217) (lf 1581217)) (node (lf 1035945575865442498) (lf 1135030259721961524) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104127639725) (lf 945857083193573432) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 3187075) (lf 1062940778772791334) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 819740897712701468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974497) (lf 9298239990318203011150) (lf 1974497) (lf 1974497)) (node (lf 13724936101522781798452) (lf 1062964968028889170) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10403094675) (lf 107213926858796) (lf 120959835799626) (lf 10403094675)) (node (lf 64325255864371) (lf 8264979106917989695528) (lf 64325255864371) (lf 64325255864371)) (node (lf 1567305453124927516) (lf 12818939916) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609606910172) (lf 129751499767816) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 963872585778118714) (lf 1062970465587003452) (lf 14698111115)) (node (lf 138001260044443) (lf 8265105209906579554348) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 129757338239012) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 7305793435686459179020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3293523) (lf 1044936275599491108) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 819734300642934800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 122610042732604) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537246859) (lf 89619861766160) (lf 134151828045866) (lf 10537246859)) (node (lf 24741897609229) (lf 105563585773596) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361344659) (lf 8265123247394833252438) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 630578717038575624) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 1080958479508570156) (lf 134155988795496) (lf 10537312389)) (node (lf 64324987297813) (lf 8855419032465845207080) (lf 64324987297813) (lf 64324987297813)) (node (lf 778327) (lf 860280997248581652) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1098953083654209544) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 13825761358) (lf 8117540281008563880010) (lf 121506572230797)) (node (lf 35738221977645) (lf 7084369475098456277038) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911015) (lf 14966734898) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 1044916484390027284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 1098987168514752548) (lf 13221666949)) (node (lf 100617059360903) (lf 117657408552976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941707) (lf 9298086860234290741312) (lf 1941707) (lf 1941707)) (node (lf 13577380161132323242088) (lf 1004421477313478724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 927848736091652124) (lf 107764488110136) (lf 5301723143)) (node (lf 15839109260) (lf 1134992876326813724) (lf 15839109260) (lf 15839109260)) (node (lf 8191327264458147414166) (lf 74773166325768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 9127100424) (lf 2056315) (lf 2056315))) (node (node (lf 14563860629) (lf 113260637044788) (lf 972878680487854136) (lf 14563860629)) (node (lf 135801968418983) (lf 927836086473228332) (lf 135801968418983) (lf 135801968418983)) (node (lf 9445746397716005191840) (lf 1004418175557320724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067521) (lf 9395535884) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 16913031292) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 12214255668) (lf 1564859) (lf 1564859)) (node (lf 131957033582760) (lf 14966931530) (lf 131957033582760) (lf 131957033582760)) (node (lf 3195187) (lf 7969795161945964691476) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1122313) (lf 3375473) (lf 97867675353126) (lf 1122313)) (node (lf 57728185999397) (lf 6715371533333206204444) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 9298239982621621616704) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1062972120894373958) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 837761900606865448) (lf 108864805060676) (lf 1224996691971784716)) (node (lf 32439284441139) (lf 837761893560385576) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 1004411577682149384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 8707610875103090622472) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972878685320429716) (lf 864791194952532022) (lf 8560280143281303289912) (lf 972878685320429716)) (node (lf 66524816023593) (lf 7896071249239915102252) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 122607894986788) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 9395732492) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 1135039058432458864) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 13825065012) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 16375513183) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 801731996492808228) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 15838576676) (lf 1335429)) (node (lf 1335331) (lf 9297915697060171284496) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8855301946572114755638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 1044940129259290680) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624500363) (lf 3416479) (lf 8560280133385698639910) (lf 13624500363)) (node (lf 129204361732267) (lf 10469408796) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 131955757547606) (lf 1728595) (lf 1728595)) (node (lf 16913441010) (lf 1004423677678944344) (lf 16913441010) (lf 16913441010))) (node (node (lf 14161207443) (lf 878304193461829676) (lf 118761349382226) (lf 14161207443)) (node (lf 29140480991253) (lf 864783495485456424) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709890977949) (lf 882810539720867852) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 8560090965708674318344) (lf 1056879) (lf 1056879))) (node (node (lf 18143888187405) (lf 1008908582051905594) (lf 9002902928456405270596) (lf 18143888187405)) (node (lf 1126004372998013082) (lf 1008900882584829996) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443613413) (lf 882796792805621798) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 8560181039900245147660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 120952453562404) (lf 4630585349)) (node (lf 56628003282983) (lf 1008885487811067920) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328513094792527882) (lf 9298086856935755857978) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 129757338239036) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293082253) (lf 981891930814890000) (lf 1098971775351881770) (lf 95118293082253)) (node (lf 59926403964941) (lf 9298023790048298139676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 9298167939321234718810) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393785) (lf 6789032397843495747592) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838921751) (lf 1135001675037114412) (lf 9002839868166017318962) (lf 5838921751)) (node (lf 31339772796967) (lf 9298167911833444024360) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 860285395295158292) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 9002902895471056437256) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 1008919579315667022) (lf 8560280160873489334360) (lf 121506572181645)) (node (lf 68723839311917) (lf 864786794020339758) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 1564732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 101165002326036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 990910671452045348) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 9664659472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906463885) (lf 131954281152576) (lf 15906463885) (lf 15906463885)) (node (lf 1657395039200706664) (lf 1062957277017636932) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745239183) (lf 1008895937198424092) (lf 118759604551736) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 7084324435803647606824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 9127583752) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 882780298319003656) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805747849) (lf 117660831105076) (lf 7305793459875714990136) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 1080958476085526572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 1044916484390510612) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 972854491231846412) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 1135024766928781398) (lf 778255) (lf 778255)) (node (lf 11806208975238779568160) (lf 864793387331960884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255283307) (lf 14496292952) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 8560117993903508357140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907717) (lf 3506545) (lf 115459861659686) (lf 9731907717)) (node (lf 101716168335497) (lf 8855193845887406506012) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893198023) (lf 123159127523406) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 1004421477716131914) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 11275624488) (lf 120959433146436) (lf 9731956873)) (node (lf 102816619585683) (lf 963862685005807656) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 945830694914506760) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 7305676339897124077576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 981891933365026870) (lf 891820483057057852) (lf 1269787)) (node (lf 12953526441) (lf 864785694508711980) (lf 12953526441) (lf 12953526441)) (node (lf 1990819) (lf 108858027065380) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 118756651761676) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 6198808649475800924176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1614019) (lf 14362001460) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 122607492366386) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 1044926379994693668) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 882803388063301668) (lf 1335431)) (node (lf 417827) (lf 7600833256674315042832) (lf 417827) (lf 417827)) (node (lf 7047159879) (lf 131953610063926) (lf 7047159879) (lf 7047159879)) (node (lf 139104127590573) (lf 107758515421244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957921293) (lf 3359103) (lf 11408998442) (lf 24740957921293)) (node (lf 102816082649227) (lf 1080949679992504348) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 14630715482) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 1062972122102333528) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 120960775323736) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 119858042454056) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980386013) (lf 1004421473555382284) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 7305739390291907379208) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 107214866939962) (lf 9003002007648207601732) (lf 51131384569877)) (node (lf 35738222026781) (lf 1135001672419835948) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 1044926379995160614) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 9002983962463372509196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 972885277557686308) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 819734305072136208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 9298122885732774887482) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246853) (lf 774708756574732316) (lf 101167015591986) (lf 10537246853)) (node (lf 59927477723149) (lf 119857237147676) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215052822) (lf 1135030259722158176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 7969624018563054534664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1761431) (lf 981891932828155950) (lf 9002893911361545863218) (lf 1761431)) (node (lf 93694038668630720082395158) (lf 7084333445201925619756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12986944728738600517664) (lf 882810540257738772) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023615) (lf 8560280116893024223240) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084556) (lf 1135020368882270286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810909) (lf 123156980039726) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584161833) (lf 13154902084) (lf 7584161833) (lf 7584161833)) (node (lf 3244331) (lf 118757188632596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 1044956066809085988) (lf 11208302727)) (node (lf 1384489) (lf 8855446040869469945872) (lf 1384489) (lf 1384489)) (node (lf 1941725) (lf 9298122889031309770816) (lf 1941725) (lf 1941725)) (node (lf 141303419347177) (lf 909835982755938374) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 107212853674012) (lf 134152767569976) (lf 11745222791)) (node (lf 131403384971407) (lf 8855211866882985787432) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120967257) (lf 860288693024784392) (lf 8120967257) (lf 8120967257)) (node (lf 16846315739) (lf 990866690986508296) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563844233) (lf 131948911951907) (lf 8560181064089500958776) (lf 14563844233)) (node (lf 31339772813353) (lf 100067101294636) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925349) (lf 1098983322371915796) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 6272640659568023879692) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705568800) (lf 1008908577555300404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266891) (lf 14967079004) (lf 8255266891) (lf 8255266891)) (node (lf 3522871) (lf 7969885233938512265236) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3309941) (lf 129753513033766) (lf 1138699)) (node (lf 101166412513416) (lf 6862963500321660567580) (lf 101166412513416) (lf 101166412513416)) (node (lf 13893165199) (lf 8043744299713359953998) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 1062960569982378058) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 1008913530189774888) (lf 111063962566726) (lf 720655664502898824)) (node (lf 837769598262853778) (lf 1134999473396023336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 1044909887320743944) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 9127297032) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 100066497855542) (lf 1098986069003108412) (lf 6107389979)) (node (lf 32439015923739) (lf 927836089292013612) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 122609640030244) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 134149814779916) (lf 3326221) (lf 3326221))) (node (node (lf 4362346513) (lf 6862891436130552741904) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 983092) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 1004421476105519154) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178821) (lf 93462515236900) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 13153894436) (lf 155655)) (node (lf 12953329821) (lf 9297861653864642740240) (lf 12953329821) (lf 12953329821)) (node (lf 47834057990151) (lf 1008926169741606964) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091627) (lf 891813887665029176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3473785) (lf 8560118003799113007142) (lf 10403029131)) (node (lf 127555698237576) (lf 9297933718055750565916) (lf 127555698237576) (lf 127555698237576)) (node (lf 1695889) (lf 1008919574282502222) (lf 1695889) (lf 1695889)) (node (lf 112434676557187077582389300) (lf 1004423677276291154) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570256915) (lf 1134999476013858856) (lf 129755660517446) (lf 5570256915)) (node (lf 33538930286643) (lf 819747499211669544) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 122604942032908) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 118756383326216) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 1044953867785797692) (lf 12550627475)) (node (lf 102816351084699) (lf 131952938975276) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 127556167467044) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 9002839847275296391180) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3195219) (lf 1098976173398310948) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 774698308798349328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7046995977) (lf 7600923351756606799930) (lf 7046995977) (lf 7046995977)) (node (lf 7584211047) (lf 115461539381308) (lf 7584211047) (lf 7584211047))) (node (node (lf 95117487743115) (lf 734172510832263184) (lf 120957688315946) (lf 95117487743115)) (node (lf 8633913991695749628042) (lf 7084387479601361141788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 16107110512) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1062977062656868447) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 981891932693938220) (lf 129757136912476) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 8265105207707556298792) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826911) (lf 81370236092436) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 972852292208787464) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 1080969474624847936) (lf 8560262136579375169606) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 1008901980485484590) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257863) (lf 909820589593149482) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 882786895388770324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 972886377069330468) (lf 13221568645)) (node (lf 127005338443943) (lf 9298023783451228373008) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 113262583201856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 945863680263340100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 878301993364799516) (lf 129754318340146) (lf 3154255887)) (node (lf 129753983303820) (lf 8043744272225569259548) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441649815) (lf 666607518017028104) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 6567707497755597504520) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429905047) (lf 102265520603188) (lf 9002983983354093436978) (lf 14429905047)) (node (lf 135802102669491) (lf 819749693805723692) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248821465) (lf 909808494965243924) (lf 17248821465) (lf 17248821465)) (node (lf 8658067577) (lf 7969660049559096819724) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 15033983072) (lf 270351) (lf 270351)) (node (lf 516151) (lf 837769590141796404) (lf 516151) (lf 516151)) (node (lf 1080992019110461608) (lf 14966898758) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 801722101559345172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 93469628776486) (lf 13355901063)) (node (lf 57728185999399) (lf 1134986279257047056) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906414733) (lf 1008911877701107776) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 1004423676470984774) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 92369915904040) (lf 15570108476) (lf 18143082815497)) (node (lf 1071961176664227982) (lf 95668786282536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978131) (lf 882810539452432392) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 747672308961034248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14564139145) (lf 138551552344116) (lf 8117540271112959230008) (lf 14564139145)) (node (lf 35737953542185) (lf 9297996777246626889772) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990887) (lf 1826852) (lf 1990887) (lf 1990887)) (node (lf 1157563658807279808) (lf 765688906493804556) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1564827) (lf 1135030262339436640) (lf 1564827) (lf 1564827)) (node (lf 140750441922720) (lf 1008911876090232884) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726059) (lf 15838576735) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 9003056024455457079316) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 14496235556) (lf 1106053)) (node (lf 1843361) (lf 92368640737296) (lf 1843361) (lf 1843361)) (node (lf 963883583311200390) (lf 1135039055815114804) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726061) (lf 972882535221231672) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624270987) (lf 3219847) (lf 1098969576328626214) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 837755296490618908) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843345) (lf 1135020364117508174) (lf 1843345) (lf 1843345)) (node (lf 13724936103172250566708) (lf 1062972121699680338) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 127556905664586) (lf 12013707411)) (node (lf 33538661834789) (lf 105564391079976) (lf 33538661834789) (lf 33538661834789)) (node (lf 12839492374438441861148) (lf 9396019212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703836) (lf 134149546344456) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 1098999263142838332) (lf 14698373275)) (node (lf 855786745484361882) (lf 963864886311043116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906709733) (lf 134155384815652) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 7969876222341210996748) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3342675) (lf 1062950674377408548) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 864770297587728400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979639883) (lf 864793391090106426) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927759) (lf 120952655151164) (lf 7449927759) (lf 7449927759))) (node (node (lf 11610988683) (lf 837759150552727568) (lf 801734196187250730) (lf 11610988683)) (node (lf 59926403964965) (lf 8043645193033766928412) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113218) (lf 1080981566367072342) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 6124949611188743929864) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 1080971124496269356) (lf 134156257230956) (lf 85771907383428)) (node (lf 93091568025198314593337380) (lf 981877085797302312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778319) (lf 12819005460) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 7969876220142187741192) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 13826023502) (lf 8560262138778398425162) (lf 88521223348365)) (node (lf 35738221977629) (lf 819750797746552878) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 12819300408) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 1098959680723779604) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 972888576092618788) (lf 882786900221427845)) (node (lf 127005875364007) (lf 119856431841296) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663117) (lf 117660629778496) (lf 1663117) (lf 1663117)) (node (lf 1657386792662171752) (lf 990899676537126980) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301985295) (lf 13087506460) (lf 108863999754296) (lf 5301985295)) (node (lf 1433647) (lf 774711498374479912) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 122604673597448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 801715503818375176) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376969) (lf 113262784528436) (lf 990893079265771576) (lf 12416376969)) (node (lf 7010591510958326464662) (lf 11543150636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 972858889748545556) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 801717702841630732) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 981902379597906006) (lf 778267) (lf 778267)) (node (lf 1564855) (lf 981884780365135924) (lf 1564855) (lf 1564855)) (node (lf 131957033566376) (lf 14094426194) (lf 131957033566376) (lf 131957033566376)) (node (lf 3375413) (lf 8560090972305744085012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2751602697) (lf 3441009) (lf 101166210285606) (lf 2751602697)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322848423038629232654) (lf 1135012667536113728) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 945866978798223434) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784712) (lf 878304193193394216) (lf 111063828348996) (lf 1224996691971784712)) (node (lf 63225878454323) (lf 864783491727261736) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003542139091) (lf 909801897895477256) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 93467615510536) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972878684649324680) (lf 12215148598) (lf 8707854095871248138296) (lf 972878684649324680)) (node (lf 106115288719529) (lf 8043645201829859950636) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 14965768228) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 107761535320076) (lf 3252619) (lf 3252619))) (node (node (lf 1826967) (lf 1135039060579942512) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 963883575726948404) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 16376389748) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 828753594659684388) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 16375513124) (lf 1597573)) (node (lf 303139) (lf 774698304234946576) (lf 303139) (lf 303139)) (node (lf 5973270597) (lf 864791192066850870) (lf 5973270597) (lf 5973270597)) (node (lf 139104396091565) (lf 1044936275599810616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 8707854085975643488294) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 963856087936040988) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026216531) (lf 14362280022) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443654372) (lf 1044953873624399960) (lf 16443654372) (lf 16443654372))) (node (node (lf 12013756563) (lf 864785697394393132) (lf 120960372670546) (lf 12013756563)) (node (lf 64324987412517) (lf 9298023796645367906344) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353243) (lf 882782499154460684) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 9002812823478508863496) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521677) (lf 1080966176089964602) (lf 8117540277710028996676) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 9298167914032467279916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 1004413778718703654) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 8560199054298754662412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 127550328635428) (lf 1409392645)) (node (lf 30239724199943) (lf 1080943082922737680) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519691862294538) (lf 131953878499386) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 134155384815676) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 1134996725959720976) (lf 7305793452179133595690) (lf 10537279629)) (node (lf 33538124849165) (lf 113260167282716) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 1080983765390327898) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122617) (lf 630578718649188360) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1237139) (lf 1135014320024813612) (lf 972875381952970802) (lf 1237139)) (node (lf 30239992635415) (lf 1080956277599633448) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 828743701672427540) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 8117477194329896861704) (lf 2056383) (lf 2056383))) (node (node (lf 720662262378037388) (lf 1080977173353726030) (lf 9003002018643323879512) (lf 720662262378037388)) (node (lf 68723839311901) (lf 113261375242286) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 778300) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 9932603412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 1044953867785797668) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810629) (lf 12885884992) (lf 1810629) (lf 1810629)) (node (lf 132507192107241) (lf 1062957271447494724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 1008913529384468508) (lf 120958627840056) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 94569274638376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510288983) (lf 14966390792) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 891787497707962376) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458901) (lf 119857706909748) (lf 7969876246530466807864) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 1135001672419278892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 1062954525352886292) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 990868890009763852) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 927843783054671924) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 14967046232) (lf 7315742795) (lf 7315742795)) (node (lf 3408183) (lf 972858889278554132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11342520453) (lf 3539313) (lf 118758396592166) (lf 11342520453)) (node (lf 128105521160359) (lf 756690507358601244) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040714443) (lf 131955220676686) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 990902975072010314) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 13087604776) (lf 127556503011396) (lf 9731940489)) (node (lf 133603213631667) (lf 981877083783725096) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 972852292678778888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 8560054936911655288840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 972885277557686332) (lf 3959660571)) (node (lf 105565532897448) (lf 9298023798844391161900) (lf 105565532897448) (lf 105565532897448)) (node (lf 1597603) (lf 122608834625572) (lf 1597603) (lf 1597603)) (node (lf 3178765) (lf 120955675049996) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 6420169578360718196752) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 14630469684) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 882810542271004722) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 1062940778772611108) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 891810587452260388) (lf 1597575)) (node (lf 1368227) (lf 7895981161854204739600) (lf 1368227) (lf 1368227)) (node (lf 5973270537) (lf 12214796342) (lf 5973270537) (lf 5973270537)) (node (lf 15906676909) (lf 122608700391484) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 107763548586026) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 1134992876326256668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470404365078690807826) (lf 138553095848026) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 1098997069152944216) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 13087637548) (lf 127557845188696) (lf 1220629)) (node (lf 64325524332597) (lf 123156577386536) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101304989) (lf 990868890211549196) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 7969822176946659196936) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 1135009371618508858) (lf 8707908145663846449220) (lf 51131384569869)) (node (lf 68723839311931) (lf 819750793317351470) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 1062940778773078054) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 8707908114877520871436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 990899676335603748) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 105562780467216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 981886981401952314) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 909834889686761540) (lf 16040943791) (lf 16040943791))) (node (node (lf 11610988677) (lf 878296495806578716) (lf 11945869362) (lf 11610988677)) (node (lf 11068532865973856059404) (lf 123155772080156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311441748167) (lf 1135039055815180400) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 8117197971152999383048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 7969885250431186681906) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 95669054717996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106390194929471084095537184) (lf 882786897200971796) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 8707908112678497615880) (lf 1958111) (lf 1958111))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570745373) (lf 131953073193006) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121032745) (lf 13154115652) (lf 8121032745) (lf 8121032745)) (node (lf 3309867) (lf 120956211920916) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3506539) (lf 1098999263142838308) (lf 13355786375)) (node (lf 31338833174565) (lf 1008885489422041104) (lf 31338833174565) (lf 31338833174565)) (node (lf 1810573) (lf 8855419045659984740416) (lf 1810573) (lf 1810573)) (node (lf 16175177961) (lf 1004413780866187334) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 13153894460) (lf 13892706439)) (node (lf 131403384938639) (lf 774711502937882664) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101272279) (lf 828737104602660872) (lf 15101272279) (lf 15101272279)) (node (lf 16846315707) (lf 1044909887320260616) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139157) (lf 131952334995508) (lf 7969903268128231079992) (lf 14564139157)) (node (lf 66524279136309) (lf 8264961094718503436332) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 91268860657676) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 1080987066810892384) (lf 1564833) (lf 1564833)) (node (lf 141300197695649) (lf 1080966172666970164) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181262891) (lf 15570108479) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 9002902902068126203924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 134151559610406) (lf 2885787659)) (node (lf 127555698237606) (lf 7084324429206577840156) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532684431) (lf 8265105228598277226574) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 1062972121162809418) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 1080956280485314600) (lf 115462009143366) (lf 1204243)) (node (lf 1089973376620322978) (lf 7084369471799921393704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 1062924286098661384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 107761266884616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 107214598504502) (lf 972886377069330492) (lf 10537361555)) (node (lf 67623924949035) (lf 9298086849239174463532) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 118753631862820) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 828739301277106188) (lf 3375377) (lf 3375377))) (node (node (lf 6509830161) (lf 7084252365015470014480) (lf 6509830161) (lf 6509830161)) (node (lf 1459221259480481796) (lf 16912449588) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144620) (lf 1004423675128807474) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227973) (lf 972870983906312228) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p33246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7e110929e8aef15dc96352ff840e4a0290ac53524294936111924ca4470f3c9114605843e181297ec5910d250b9612982590b5a0b9297dd0170dd640423cec79d03ad1e3e422878f02494be62b386928f6f22143db47d9910a1f6297bc63b0cc94bd60c181b6a5e7081c1f352f1841a0f9a977c82110f90b7e3a182df03e9105603485b308294bb606e80d900554bae29487590a7d4ba67df90e503323dda259c3fb09654b9e0bb81a0a5cb063406881f4a5c7163c2e547998ff61e62966c20125994b861058168a5bf1b6c1c845438a52150a200c04708014b7629a853109c14b6e2d485ca8c6b18dc31a8578a5b30f3c09d834ea5af05fc01552d59096220e4428882a5a716a42e352d18e521cc438344b38cfe12ca967c75b0c2e1c22259c11b09654b3629487590a7e4b2e92d8c16a5930fe42f88578a58f15a400f825887270f341c952c583b2078c0b447c18bb201fc2ac828d10ba1fb43e052c3a56a4b0610181e303754afe08884b4a57b4adc95dc05d04b14ae62998535095d4ade2d885ad0e850bce1488390843b087417952b5840605a2959c2bd1e994ac61fd811109654abe36d8392a4a31d6c92843e58ebe0f92956c3fb09654aae1058170a55304ec1aa52a787ee169c20851ff843e16a412a47c7a3fe1f1a952c0c705ad0e561e68394a5470f3436d8394a543060c0de529f8be20254152529d8e8e1a0c37a42e787a20b9a94dc3cb040e0f8294cc2e3252f190c31f8578a52b086c03f828ea3274a548cc842123254a56213841b234d11de23b8446a52704f4267529180764a22947c1d903c605aa946c3cd0ce219d41c8528b8436020c14752898b0a0ffa401c845100549260ec81e302e147a6081803d065a485c41ad21102492086422878e8f7b0fb40cd921b24921ed640287918fda1e423c1c5b323d11dce1e5876504260f92351c52d103a208444f88730efe20d407681c5097904ce3af870c805f07fc3aa85290c560f240638379108e213444f88730f361f1c44e878310e24a0c16b80ed01de194432982890b3e014c03f802f0bb215ec14787bf0f7a211443f877310ae1ed40068559047e04cc35181d70e4a05d43668394a50f1d94942c21307cd4a0e31583c9018e0b52940c75f07cd0f6e3a583c304020ed41ed527f8c5617e4328527d8e9a0f6293dc5290eaa150293cc21107cd47f62c191fca3471eec3d247cb911a1f2a0b9c1730b16161c8d14173a086160c822416f82de076c0b94341878e0d0292cc3c324b149de1fb806301c2105293ac34523d10be601591ef05f20d4a939c53523e200ac0bf81f4a4e3227c3e3526f909249b644a8794a4d70834934c13d02e1499e36b86d50af1095e10f8256a3d3087c8f443e987960fa2932c5910b8d498e36c851b0e1949863158652a4bf18ac11982d6a4bb14a410092590a82496e3fb884f90a2213a92cc20107b9495e024810b00554956369817d0705494e1e686e324a318d43a1524f8a660f343728742a49b19fc08d8300a497084407e41c18cde1a5a0dfc1bf03b20702924c319248f040409352458b0208b2921c0f700f5490619482b9045d48fe36d8742a47b1d6c383523ba4521ea291cc26f2269218e37586028edf1dbc43185fea46f15842ad8410a46b085c01c82bb045d48ce2eb85fea46308340b6522f840605b2916c0c3035206bc0fa522b8ffe48a643f8862a44f0ca4376868ca44b117c7c047718ee221ec34652238d62051c1a9521f810e487a408c811111a1ff2910c811111a1e92115c03b04360ab42c6822aa43f021490ec155029207d290dc589007e0ffa90cc103024d485e2c5832d045d48563588147099d484e09392118f561e36435878ca41f07740ed82e70e720d52906c63b05cd482e04480c28c0b16a413b834900ca0962300c6050aa21802904c157029607d2903c5d70c0548162bc86470ce21d0a085c10d021607d2901c3d105c91c4629b864509011c3e38787270e21475611191d4a4031c94329889d23ff227c4364807911a20423b5c76b100d1eee44687baa3fb1bb4301482b827a07d2404c77110551db63b68808a3f7205443f8828911f180c408888d10c1206622d90de8f67223c3d942e187a20b823bac77510311ec644687b0a3f30fd420051f7822204ba8fac84d23e721cc3c151f18282051401551ef828604fc01551ed827204dc01543e787960f9a8f5c0c701dd47a60348258a3cf081c1f351e58fbe227c4484c1787860f6a34dc10f06011a5634d855f0d292c1e60b836906b60d9c5834c17a3ca305c1ae8b14a3cb0d7c1b58afea3c73d9415d90aaa3c33d3480a91df856a3fea8eec2bb1ef947668ec83ad23b70e645b251d996d6475e1d08c28a3ab043c33a8300a3a7076c0f181bca3a3080c09d8170a39f07740f281bc9e67106421384231e6544d610b822aa037087c2b382f704b5406680c9135203640e41849138a033406418f83070636409a8e5d1cb063e0c6c80b51cd8e5e1c9c0c18392a0370c34191901aa393401418b90bea26b472480cd13506260ca480c5135a0620c3c89a51cba0060ca486e51c9a05244c418b9152a38f1cbc39691c580c201940fa51c386e604ec0b74f43809204ba755d1c31d5600bc0198f429d57470c76180391d55470e0188037007a3ab28e0c2bd05663d928dfc2b305723fea8dec20107b1) (ReplayFast.packedGroup 6 0x9a407753938c421b6c3ae851d0e194d361db934ca72308349c5538f85224d543998394a71b1b441c2538b86ea0f829c4c5e705414e1e2cc91f8905714d441553858e9a4e0e60b86f72703217c3f8480f901e21329bfc12d025600aa9bec7ed10b54dee41984bca6f3137c9345319a63219429bbc5f508d54dd69769202a5671d54959927aa6a71d5c9a9463f85c20b9c31f82a4a6e71ebc4025371a3ea150a9b7d2710efd4db60f58168a6d7083c2a65369a3de0d529b3c35902d14d960678472a69b07e49a6534f8ec61a923e5c6e509fd1a96106934e8c631b440bb83c50a121d2c0fd8529108e21243ef926d10be0e141c181a103461bdc37a920f00fe176433581010bfe21843dd87cb10aa0a3410e86a50c6221629b1c07926c3082c07e535f82760d4a9aec0c908e61084329535b8eca084c9a75359818e4d5e60b933101d90bee36f818705f60e5a9aac29124054d4e99a9351a63619429a7c37507d11e663cc889aa69b142496544ed82fa13b29a5c2a7058d4d260ee81eb02d54d1e02e8256a68b4acc2a053438b52095a9a0c18509f94cfe03780eea67b05e428386cf09d94cee2c382bb246a4cae91d8602a62b07ec995443f887e025a450c6d1114218ac145886d24e21f7c98a82d4a67310ec99bc18f0dca13f232ac73909a1193e32a87150c9d4cd60fc93338eae305a998c7850fed4cbe3ac8c16a65b066c7e0532ba4f649bc0d1532981aa4c1a965c75925954c9e0b7813b06ed4c962c885caa64721ac32953218db213f298fc629263b1014239531b8ff221da98cd30b0a854b2e9658540a62f10142155315839a0e12989c05b00f54c462de930f8c52194a986c5412617213c43a5309903a1dfa983c63b24054c16322920285af18cc16b53038b26169c2e5530181de1e1c32952e590122002275c6cf09d54af60f58170a5671bdc954c85f10914a961349012a5332164423405b80b2016c0fa52898b1e171a93fc1d710b51e1e3c38876a4fb0324077525da00e162480b52518e96142429f524590d61942921c63b05c548b63f38852a44f046c33f8302a42f003c00d812ea41f1bd42c186f6805f0f3401742df87a20b7a3e0c0492459086e10d87c088ef0fe423b42f9879e0be2172c21f05c947a61e792a8a37b0f4494c48a3843e4af2450c74924fd227e2c5922690c7160c431489d8786497244ac53325c9224e36b9250911b0ae4959488587924a92179c3d105e521fe1e1927c90f7085c8f4487387da4a223dec03f0f7921c60ef920e90a300f490b4845842e4912411c0432485089e10b822687bb0f0c1ee42d587920b52147c21b051d0a3610d828c88730fc421c47fb83fa47aa2a0c5290a810d0e1e38342847f086411f423d843208f211dc2190475090610c824085af0f2416b443587e210d219fc3c7067d0cf61e3833c87030f141c0422d842e08b2114c217045108be10b822e89430f0c8de43d987860f621ebc3c307ad0f561e183d487ff0fb41ff440987e612821f7c3ef081112761f9849c894b0fcc252449f87e6127a276c52b09d911c629784708f371fec3cd47f98ff61fe23f3c7fb0fcd1f763fd87dc8f0f1fec3c341d790a2075a3cbc8510f2d1fb642888228f0b21443c247af8fda1eba3bec7ed0ef9210642288408ef721143bd482d908a20b2435c87310e1203e439880e8f8b21cc3e247d3910a1f4a419c8851065217e44a88929073225441c47e1912a1f823e8c8950fa1216644f88588ed3227c3b44837913e20da418c89f1061207644f881c8fbf227c3ef47d5913e1f5242ec86b10f520fe435883e8fd721ac3f5483d90fe20f240ac87f10291de643f877890ab223442a400d911a0032412c88d10491c96451872490b722843924859913a1c922f0c85f0bc1156642c855890af215c2ac485590aa15623d1c85d0ab11e8642d855883af1e840eb479f8f3e075a3cdc7a303ad1da63cd81d6801b1da4006479583f614a42a08849112a1e540bb81a111261b4437a8847113e1f7c18c8382a483085c2c1924087070f141c14385878a0e12275c52b09d512f629684bc88df14bc23744738a5e11ca219c3f1086510de1f8843688630fc421844a387e6128a29fc5290a7d14ee294853a8a7b14a429e52eb84024baa96fc3cd25bd10061fa840087cb0f2c1f252bb843e4aea949c53525254b2611092c8a55f0f3495752bf87f64afa93ac5b324e949ee0ff927aa4b31d6492c528b8bbe4a2a90dc3ed243548d62c39234a46f017c91b5255878a4952906c3d124194b1e2c991f885c70f4417142e987a20ba2240c53709010a7e110829e8547088415142a184420a8227bc53309ed111e1fc84468d37088c34d4351879e0d421aac3cf06a90d5e1e78356895f0fec2574397879a0e5a1c8c3cd07210e3e1e6838e84b3087c12c4255843e095212dc21f04b50a9611082a485fb088c17e430184460c0225bc3fb096d12c61fd84b084a7087c129441387ee104a269c53509a5134629a84d0899f14d4267434f879e0d3a1a9c3cf06a5479e1e691e6860b088c18242ff84460bfa181c22306050a9e11082a688230fdc208440d87ee1032207c3f7081d12d61fd84b4899714d426544cd8a6a13321f1c3cb07c50f861e583e08a9b14c42a644ff8a6613fa27dc53309f513e629984f889fb14cc27e441587ee105295cc3fb2571)) (q (ReplayFast.packedGroup 6 0x201c21a4ce799ce108471c55199b220aa4a828dbd1bca368423382ad1a19545633992acaa130f3c6c883d123fe09e466995151b223a7ca848dbcaa2f09e40b855159b220f3c1e885a904b6003c963551383da077c0b85511879a0f44a86550f8ada0a9aa86c2cd2a170b0c2f382a6aa13106c6e155078cbe1712a82c3cd079e0f44a76c2a129da0a7aa81c3cd079e54060878304a9771654a5d54ff900219ac42e868aa9fb1aec5fe54fb8ada1a4aa7cc673256139661e783cb06ed37de1e683cf1cb2532c6fb54f781120a9aa7ac737079a1d041e783d1055253d42b285f304b6006414f54f5879a0f4415482af05423682a79c5f1012a0a9aa78c033062e2112a77c5df08693aa62be83191d51537e2c58317045952ce080831529653aa633594de905b20b43d64e9f879e0f4474bc5b300d2096a707ce0f1d523a7c35d8e969d531afc35e8ea89c1f383c70a86b91c3553b62b2801904b553ae2c3822f2476481aa27c081289e028aa6ec08129b953a625f94e780be104aa72c0830bbe10daa71c0810145538640183fea9bf1ae434554dd8f5a1dec05146878f56217434354db836e11940dd54d98ce61a42a6bc3cd079e046c33f8304a9ab013496354d3879a0f44a5a54d1879a0f449c454cf824a4bbc345536783da077c9b354cd83da077c0b454cb8cea0bfaa64c39d17c1531e9e280a2a98b01fc05154c38dd21a623bcc7790f5153060269386a97f19cc9f641b5836a3d0aa5ec7050d2952ee3828698a9732a44547839f153d52de35c8bfca96b022414f54b3824a484442254ad820652b2a55c03d295552c625f92b0a95f169c20954ad807a162ca55c835045952a6117868b294f21743d554a5809a47e2a51c599080152862c98400a93f19cc95f549da3ea51b2a4dc3cf07a2526602e8252a92f0ec443f5495878a1b4442c54938eae4d5e0fe9356a923088410f82e2895712ac26953bb8cfa4eeaa47c6d10ded4ffe01592ed27fd089e01e8226a91b480c1738295048e15e2a45c20f027a153439484d0a9131a7c26d86c0a77b033c9de5487827a05aaa42c7290e721992a0ac5030d9e1d2c0fd939b077a5052a41c0b7040a06f2a40c20d07c151fe0c786e509f5505e3a59416a8fb0344069802aa79f01d49e7547ba6620f72a3cc1770da20e0aa3bc6af06ad51d63a585030a8151ce104854ca8e31d64a3651c78e56471c173546f83fe4f72a36c1ff0a8551ae28481a2a8d3441420d90f6a8cf1424592546584d6404a954d2a90df1518e80a826d2255518677d90d904de400a326c84b109a220c43586c90e3e193292bc0890442495aa2fc507194951767bc82bb2025516e2dc8b309e8f06740cf8f46a61f16ec9875459a01e448415d8f74a8af051c26953458d9e4d128eed01723ba44baa2ac69f0d89514e0bf81b6822b046408a81f4a8a306f495081810549513e2838436a89b0f340c181f4a897060c1ca5449830a110427e5447855a358a21fc18101b610faa22d0051eda0ab484e540b826a502aa21c5c505055106a0e9018a65f0a2c1cd86d302fa4cbc1c287e10fe11f1604487c38bce0a8a276c201265d0b5636984ec857f0a2c1cd82bf0f861f1493887f505aa1c5460b543f83064abaa1ec35b147950ee33a8696a873148410492a0a79b02747a647c98da61f222e7c859279917362e6855b0b9d50de06481f7286b4e6ca19d1f501d950c606e824d05cd1e7e3cf80eca85f010c0615425a84a062417e542d8b2a1a4a941c645250550ae170942983d60d5aa12d24d284a0bfaa13c6cf0ded509633e84fa827f04fc1a7542381824a82a10c34f0d560c0aa0fc2ed24a9507608782fca837051c2685419827a1342a0bc53f282b4aa437a53458e964d12a09d2ed05cd50461fd83f909f1503e17690bea507038417347c985164a0c3e48384a81b060c0dd540b8d4e0d02a04c30d24a94dee221818d09f9207e9bd881ea80f06240fa54058da21b3c61f540386de0fa49fec7290e564ff2922c79903451f263f087c88e3717e43a5927b2566213438d9244a803012406147958a121e529ffc29324054fee12182e305c21ce49fd53fd84860b9c9fdc1eb06a91efe41087bea7f316cc0348412a7ef0a44982c0e126094fd63be8804a7e716448fc53f1808a016c01553efa55214fa9f6c5910d2d4fae0c2851503794fa610092caa7cf15742b6869685eb0a5c17a53e5840606f29f1c3710ee54f8660b81a327bf1e5c3fb53dd819203b29edc76325e14f663999354a7af07741f342f585ea00aa93cc76324f14f5612385c4a71b05dc9c653d38c56497c3e38650a7a305fc0c0802aa71b0eac9c653cf80e200aa940c21125011e7e8f9879ea79b21b432853cb8b7a01bc98053c983064a8a9d3c62b018e211c426927123e621ac94193a701d94f1e39487310e194f163be8868a7871d7436d870ca7830a2c84e53bf8d521d0a9dec63308e14eee33c8742a773186416653b7840e4eca9dad1f908d54ece3b183e6a76318cc16a53af84064a829d6c20725414eae06093a4a753108c86f53a7856a19429d2c62105994e8e3fb884f0a854e3e0c1938ea7431884164539f8db2144c3865309a61203b2318c3ab0c614e7606380eca73714243a58540a7331d7c9785397a5e20a44393872b072a07949aa5395909a21ac8f9884724e2031c3159261110a) (q (ReplayFast.packedGroup 6 0x1c2c65540518b2e47e2006c0991bc634cca6080cb032e3944235803b0afe54c404081e103d214cc1ff87fd001a2fdc6c281bd1c6204141dc8abc801b0fcc2ca8de30afe54c474383f10a6a14dc20389c118e226fc217800d0212126c6ff88550cea166c34c860b0af100366f1800d00a210647334407893200340288e670976015474a815d19f5014602885350a6e103a1f9c2171b09065e0659531032e13946e842378bce188a0cbd5311ba202640f081e90a66065c0de8e1f033e2af20cbc5330132032c0f081e90afe00ec1ff87fd100e36440cb81bd1579065e06585db0a6214cc64c809908d617d40c981970a12553430a8c9b2ab21d5426a9318819754c47388e791c8615fc01d83ff0ffa20943e88e7f0b2a032c11b8dfb0cea1a64660819f1c49032e73c95311ce239fc01d857f07fe1ff41f985310a6a14dc2738d23192631d44e284970932032c7058e5f0b3a101c42a800d0c5a01fc23887ed0bc1382e29a8537081e017c2138cf09a4739e42828695198302640f081e90c4206f47128d7b056e2a023e8c09926ed1e7627282368a4f19d4083c10f0605041601c85810ffa201440388250efa1ebc691913504da098c13781070102028c3ce8e311c52139408241079c4a0c3c08341058d0208dc08281079b2e382c6fd834523a9041611b80810866028c21b809f0aae07dc06484a3020a041c293879d833e33ec0ad8e128a4f149c66083310fa21e72aaccdc10846375aaabc58d1a454fd615a94c527ea21ca563c52303752ae62728ab9080a2b1a96ad2d50d9155564088872aaa7175c4148809102a200421b800310e555463758c9ea57312c495c80130abe47e2aa7c5350a6e51ca6e1c2b51b8512de2b684b69c4f389c402554d8a6214cc5628c9f0a0a3292aa5c0950be2111aaa4c6750605033600c80c28197032c066800caa8f14d42998537081a103c2b28019088d54260209508aa8b4bbc34653b1819e4ec2aa1c615092555060fd95390a8154fe30a8664aa7b1d5c31481fd2a774c8c1ee5539a616194aa9bc0b926c554d63ab83d6a6474c8c3fa5381a7021bd2a99c111096d54be29a85332a5d54c633992b8aa5f0444258552d865a08b2a39c05f081d1be63a586f88a431d742909472aa572b142818abcaa531b940c78394a7071d343679382913f175c2c2889eaa4f087c13f5525a5aa1b1291fc75b247d548e1b98354aa430454956423d80ae08f274fc5a91d3d547e15d88508fc31f841c1551daa3a0c5c18c8ec2aa3b3b1c1968eceaa37155c251551986520adc11755118db213daa83c2a30aca095aa61c081013d515e0b2815303e94f860c284fea52b02042eb8434a48f176415a92949d3f0d1412c4d3d868a0c02696c6b128ad348e020822e911f02042eb888f0869345697283fe8f4f1ecc3d34d118f5a200c684c0410b1a0ffa681c16b04f605b25d0c7590a811e8e3a983d929d21b1211cc1f927c108de084866d094501f66da8d6308aa077c0f38d2d1a2a344468181b7008216341878d23045e1e943d687af104204041f68df71a7a491c03e837b0472342203ec3ed08a208641e683d1174208dc006807d2a2108e62288219079a0f441e582f1073a2e8c11c82370f4600342e8807d054d34f61e683cb16922d2c1ce8a7a9a470aa415582b91a1253446914d2d9ac611546968dbc9a6b34f41174d2d879a3a7c69a830f17b20dec6964e9f879a0f2c1938bd917ca0e6c1ce8b4f01822a526aec5d90c05355e1cf8b4a9a5b16340208d2d29a63a7c72282a91aae17442ae856d045e1ea491491fd0c06530c6ae54e98ff2222a745c75307b939861db8b669cab17d41624e3f824e1e3440083fe9c4f1e440924df7879a0f3c1e58bc717920e7454648358b4e53a222acd6305d611542c6858b1bed11566de944f08aa34bc41a8de099e717642ff4835808220d4679951919e6010471f83cd079e0c84a834cf39caa114244fc3ff245617fa41ac83529c237aa41ac3cd079e20d433382fe906b0f3c1e58377065a0104a6b825d04f608b441a87ab19e6217420d8e610b4e53d4745889f1c4d5466196822d0f5a200c90d55099a7a44d2a83d4cb1c3520d61968835045953d62c79506a9c30f341e794ca906b040c41a544f879a0f3ca0e4e5584be36ba722c3cd07a253da71fcd3d0459368e228823104f911561e683cf283a34bc22a8da3008211441318d3d1089368e1e683cf065a0bfc33a8dea9a7b53843d6445585d60f341e78455283a37dc1968d3c88ab535c72283f31a2a11442cf826304320f341e783d105fa507417f80211a7a199c2b6803d054e21146d187a510aa17642ef8e5508aa38fa74fc3cd07a2179ca7b4e39857644d26e1c5d910c5364604084e5086d339e1148cc3a47617fa228cdc308b6114471c8d631b2209741378e9e88a338e42288cc31ac6160489a87a50f5a1ea4403877b2452339c2288dc31986358c71c85811a1a112422b8dc91bb2481c2eb944e99cf379422c8dc288a3370c1fe8d631b2253d42288ce6a9eb364415495051ac60ab46d04e9fa936334a6e1cdbd1c72364474f84191b85339e6c882a92a0a358c68482af2a311146233845129ea5462661cd911ac6010401683cf07a2330c02e825b0ab647e46de4cc39ac600cc01c80411c72339c6614e39aa123782673cd911d3e116c67347778eee) (ReplayFast.packedGroup 6 0x19412c501fa09a3ea418c901eaae7489c1ab55718ea24b52ab7c5170e0d55b60348256aab30194aac554781b2551aab5d51d1dc155a61ec9567a9d21b22a92c6832a4a150a79cc68319513cbe79c8f331e5d3cc679a8f4108323cc2263c067098e104aab2c2ed1ce9558e3a386830d89033600780ccaa9f553c5b0835b16e955863f68888aabf09ec2e6555d86ea1732aadd22b10e555661a48258906320c4aac8ed5082e3b5aaacc41f084a40eaa90c2012a414c5e23d80690821203634f84db101940f626f941890633b6c81e841b208d20362029317097a20c4406480f901e150aaa8c88111161f543fc8343038a0f62aa7c35f06d22d62aa6c20125a9551e04482e0aa57080426e9520aa4707ac07e52eba5d6496c25055218eb24e8c250551f84220fa2a8dc6d3253153f65a78b8b0d062e22a78c02101854b5626e92d50a85450e1219142814b1a8436440a1814a000c05054bb80be4a9a959c87324564acaa59c1830725529e441886ea91b0354170548b8d060da48a94b67a9160ec41cc8b66a9172d8c1d28b76a80f501c56e547983b2079407e546b840a06daa32c05f0821517e3228e42a8bb0dd45b9544988f6390aa19cb17077e29baa0dc5450a49501e2dc8adea7ff049c00480a2a7d7081407e539d80320a8a673c58719cd4e6ea989520a6f352449ff45e9a52e523210dc2b5043511de2f4847685f315cc17c44e780fe139a9bbc03f07fd4d162819344a6e300f4a59535da8ba44aa9acc1fb28d522861d488a0a59707f49ac4795874a1e52451d49b114539462d18e509be7045c6f94dc783f6371a6bdc1ff1af52af62c08abc9c7300e471c4d23807a348a91fc3cd247d085e10b951ea57300ec1ff52b38b0a481a948c50528bd471e06e91c6a4bf07f49ce523983fe4b2a909c3c924bd0a3615a828c9d0309e47404e158ec60fa20a1c1431c29125e0198496a28704eca9144ab8d5212aa7f3c4df29153f7e1d594789f971464a244ea184124faa74ec1fb27353a56107937887db0fb49484851842e2142250c75909411f1616087c49d233a4474a899f073a237a74ac39f076e2322748c98513560eac4654d358b1a34d2146c07f0bb20a32747c63f053d3a1e085812e9d071ac4a0d4e818b224b6a73fc5a30b4a1d0a73cc509256539d635083409ce315a42b085c49cb71b7472d4e6780ce103a72fc1e303b606e272dc185094e146427d4e518bc6163c2bc4e498a3212d2721c5ab082138c63a087390a6a05142688e1f80c607d270ac24906a9384e13894649c17382c18b83151fbd382e7e5832d228537fe6ff914b065a3f3a6ffc317062a3f9a6fdc45104c6097c70a4df588a209846694df383d2079c6f4d3bb0605374629b80d703e9373610f83f70b66499a6e3c5050a7d365e76d8f13061e3c9a6c9c2ed0661361631480c90fee1fd43c287ed10d64d74077463d8c7a15e26bdc0c7286649ea44ec75911393586064862908e5084e10987650a99003694a85d708da00342ff4d35808234d26afc0890549356e39587330e0d354e1058895279e14cca034cfb840e0fa266bd1ed02d12ae666b81e103d216dc96e8d532a62356c67d8d1d1d06002c08f8457037216dc0058e95033614d4299853708922ae473a4d5b88b6354e96e85e119ad35361b8816c9a9319d43494d45807a484c1164d41aa562afa691c32104593406272951b1b2133ee20e8cd699e3001c0904ce1a5ba3602217c5350a6e10ba66bc5350a6e371c20a8d929983043c0974c9d864a53f2648c10302492af6137822c938b529c116485582b634ca3e8c11f02d91e8613794f08eeb0224151462d8c5a0c2418d8df48c5b380c1878df28bc3107420c8e4c8b3739fc2728e8e89cf0ac40cf80a28937142464c400b8016378c24d95471b8d126e22484191b81002e0058d331ace117401c8de30b0237346f482bb09ce175c040849a89cf38e424b826d19ae056c6d9449b8a6214cc3d687a90ef648a405186030933064c3748524892f160491c44718bce0a92217cd61082a35da0cbc6752975032e100875907ba496c975400d8c92124a005cde3001a032c6a98d49001635040cb8d452a9e109c664419788323502082c1051939002e6af800b1bc5041665185051585002e2be81051a9a19a40cb8d450b3a002a0cbc5350a6e10342cd800b801611642eb8d5a820b14d429992b8819700346ee80cb020a1cd439685310a66327465185031956116438341059bba003406581972a5e4b7429885350a6610bc75081051d2110be6f187350e5a14cc35c8e8309ca116438395511d39065e6f1819725ba39d20cbc429083a33c4aa78e5e819737740068de32a5e37041f6857f0076032c0cb8e711d0219a41ff87fd085e215410b8d7a885f14d429b859f0b3a365c20a8e5e832f378c2bf952f1ba200ec6c8881107fd032e00680cb1b82378c0cb842702ba34020cbc5570196370401d8de30afe0ffc400885d032e0574238868b064610bc6f144718d7610be0af842719c1101e06481ff07e74dc40774197819605746e08de3084e333a005c4e507e2364440b877510121e8400584a2819737740068de30196390c72d8e4d0d72065c2998c9c832f1394a978e48819700346ee8de3032e032c35c8dd6832f378c2118ea0820b139464c84d91921032e39a872d0a6214cc64e8ca30a06)))) (q (q (ReplayFast.packedGroup 6 0x3c1c83b8261201d59ae88090f308363c1ab34c9cb09b62702b33d1011e0e108488f5665a152439c1559012a8d343dc69a9012966f2cdc7858f0108323bfa59bd4690842109c8764b2989c204f42694b05960a2cda593cb2909b6137459355d985b65762b31d1ed02e1598615d932aa87b19fca1e565f8b0e08b2b2ec58502e5596e86690cf08363beab2cd0f9220e106c7865651aca25964882841721ed596620e842321d9594688090f30832447a855d0ab2ca13cce7978f332caf3c2c21290f6acab59548094f3388523ccc77f5655a1520abc8955653a13e0abc80351bfa0120abc85050aba37e42ac1559014aca3427487482af2009593e3aa9538a6471d5c9919334ac5f1d4cb1783dcac9b0a2c9d8564bab1e16e4a9c56498b72194ab23c75707b959167bc86bb1ef9590e3ab8650ac834e8c92c563fa1aa447c35d91229f2b106c7ca53198eaa4c62b1ec2010eb2150c92d84ecac774c6c99955c1a5be5704957563985220b12916ce9d245a4e32b1bc3991889581e39c9606ac6b01dc14355258b2a3522407c7512a491f9e00d81908faf106c7c7473f8fae39d22f5c7410e7e17ac153880f011a07d23eec3c50d420d7c17687250fba1f9cb19ce752c63072c1c1562fa9d21b1ab16c221058558ae52383bd145d58a602b823e985b53cc16347e1876230b23ebc7e10fad47968f2938cac4f0e8c1d28ab4a68314549a04c2f87620e9461755f58ea657d25dcc0c9018e2ee23ccc3bd0f3158961de8c40ac47076c1f356218d061d1c0fe8369292e53a4a2a561f89be05b2814cbeb06be3062557c503155d3f4e7e99131062a40a2b0ec2010a85586e20884d2985b0e9461656198c3a15e2abac28704fe01cc12d41338c4204caa1ec11b09691c1e2898706973f0da41b18b9e975f0d6c5d74a2d945a55d45224a2da87a0da41b18a2ca87b50f45fe554d8d425532b0bd19309a5585635083632a99584e35083632ad1561602b9584ac231a0c52b560f83fe55c2aa6c7532a995836b0683b1076e27e2b06ca07075e28e2b05c74f18a952262969488ac13106c8d4560788f640f2b01c1f92c05581632b95e6ac070ebcab455f58e8e31a2353c5090d4d522634f8683292a2204a444097852e025a407c0912be910ae407842aac031a5c38355ff8cea0c02632c7510ea63192ab4c7532ad157f654c8a9b0a062a7aafdd5fb084610a479155fba2f6109479555f9877a31baafbd18722ee109c79355f58bd60a9aaf9c5912b7957c62c995bcabdf16ac206552383b6548a631cab50a0a318a0a1c14305f11b2eadb86caabdb0e641d783b1155557ae11082c6abd3313c26d8c5698b7319c26b8c5aabcf163cade55e58e9a32f2af1cc0f076e2a72a45c3b1291557861d783b115992eae54483b71755575e3a087330e7e1cacaeb55df810e02140fa55dd8096030aaedc00f025d464e0318410897b1a7c2029193097957662f582a296532ccc26b8b28ab1b02440fa530ba6165632ac8c72b0e72137c81e854d0b565642aebd2b704b557561818356aa371aec8db51e5a3ca523a9acc13106ad371e294951b1b8d1e66367850702f21e6278ac5091e2a4d62ae9d4a70d8d18fe00c80dd0c7d50ae110821f044650aa98bc5ab262d574600e8410ab9f01e409d8373255556ae08781b4ab235644ad555cd83f20ebc1ec55cb843e09f2ae4c5b72b61561e1b49586ab8f159c2b686468f3306843cc929cab8b390c26955c383b6133a6adc5230c2a356a53eca7d14f60e745a44a7d875e0e6453e55c183160a8aadfd2eb145114fe3a381fb0a7d1c662f1862286a3087c11183508a7f0ef428486830e3214faadec5a30b8918f6320863cab770ef453f55b9a07a519474a4145899e132c0a28410ab6f0fec1fb84caa807088c1fd867f0af10dbe1b79403048621c2adac931126615e2495c929125615e2ad9c7ed263d56c61b180a4ab5f0cac82d4b8f863240825c6cb8d172a135c5c74b8d89ba136c5c64b819702136c5c455ada092106c8204add819211ca389c5b90b7e2b72365d1f109a11b1e36587130d8d56aea32840d0822521c00d8e31035604baad4c1850371569e07181f4ab4b145c27e55a38d062c9238cc84b1092220c42f86c50e324a72ad0c08d054511ce09a8472a7df1a0c57946a7a7de523a239c4050d4e11caacfc1031a892a0e1db8a82ab3b1a0c5a7451b8a364d02acdc7510a85566600d80e2aad7051c1ab52a98ea21a0c95455479bfe382c2108ec8a553142474e83bd255149beaa3863ea03f090c13f4f15a4de14fa6ffcdff203e3c548314ec99d9255aa37cc85f0df13c5618c832d2049207e76f83171e2911ce40f8472ab2f083cacac45d0a994bae28483b725d5564e0f18356ab23003c208558f8eaa150aac6c7550a75407e6ff8fac9c17382c80f519383a211ca797d1931e5d40ee21384212075562e02083feab131d0439f873906ae0e1c0fa5587875e4baa66bc5630ac2335aac2c5a107dd560e0c78187096956060a38354aaff1664235557d808208b211ec5a1047954763ea8342a84f07e4922c3b710fd20e641c87f08ef31de489a522182f24914a134ec9aa3a3b2418a8f16834f488421b41a5834a070c0d3557b807a44d2abcc32d1a691e563a58794aaef104406e82e0a8bf55b4034945eaaeb28ec1af8a2e960b2c4c1b18b04a09b) (ReplayFast.packedGroup 6 0x135415980b7015a02f404c848d041229349ab92cb019207f40628c170fee49bc3c280f116da01b40a98cd704fa4f541434b6d818202b405e82090a62120c4d789ad16d949be5d28bc117762efc1b4869f0b7255a2526ca3314a6295452683690b721a7c36494e907ad399606080b7015a02f404c848d041214c42418b6d018a4d5c5198a5314aa293452483690b721a7c98f95610d912db61e8944d03ea39949374a2585664d6c05b8b6d147e03245124e65848a4b5a5b6c0b7101a0acc9ad8c5709be135404c848d189e28fc62a869f0d4628962418c468d471014351480d856602b405e851f091a082429882130a9a1484393872f0906118422d844f268220341fb8a21144a51cc02f927326fe07940dd4a2587ee02b405e8a2123da5aa45b6806326fd28862b595d0901b1ca4a0c872f0e4e1d1451080c116de20342b585630b8a3cbcafd8b812bd20eb41da8964901b030405b80ad017a02648f6966302d62db41b9812b03524bb47328395215628945c08b6722ee45fc20d880c9ccb0a7cad0839316f315b434d4b6f9ce259a47974b6d815a5ad40b54a2597fa242c5a58b4d142e2d5448696630b720d64a9e4a218e5e02dc05696cf14411a8e351931e94435b2cb6896cc943f18a4b47480d9442074440680c916f22da45bf8b7d09b65882406ca1d144a289c50f85b9101928865b683c326ae28745128a271442287c514852f0c524c7c367869f26f92db65b68b7316d22dbc5bb8b750a5a1a7c20284db0c524c7c3678e6526f95b3e395807303d6038ca4896cf2da309ecb2856cf82da4dfc7389650ad9b078c0d4816cad9748740dd42b38a3e123410485310566153439487270e5e120c22d844f26821734b2880b7017a2cb4b5481a92d8e4a4c41592bf2d93159c8c956c7815a399c20780632d695aa6a438e6702d55a662ad85650c45529e86c9699200543fea53865295bb2fb45e68bf517f628cc3148adc9aaf2d9c5a48d5716ad2cb602f807a856712342e684df018202dc05680bd0a3e0824298848308c2116c227854705662cdc7338415081a103c2b28063289a4a941528b2f1659317e87a84271e112cbe59185b916412cb6b2a8ad68567173426f82090a62059c03d947300ba05441f4801b00b2433cb55944d24de0a7c59784b12d522cb488c912b221e42a427282b317052cb65968c5f083243c427290ee98bf43f427290fe965f0824298818526821cdc9894b2d965e317c65b836d16592cbe2dc85bd165d559eab383dcad6f1884387563183ee0efc04e92208e7f357cb5b82a4838707140e1873e86831fcc3f787d90fbe58c41a056c58e661c9c332564b8e9e592aab9c1471d064854ab69572ad8703040df56c1a9ee0b129d1c7530402496426e93a2ad7f04ec1ab56bd8b82170c9334ab99572378a9a8c75726a20f5ab5dc58d0253040ca5541238252001409156b997f62f94519953d17d95ade04881bcad6b030405b87c0ad6709dc2e655418eaa55028d4d1b9084246a2b58c19b033e3eda996d32d1ef1478e1fb91e2ad5f29bc58b83ab16155ab63aa874b18d95aae8929103083243d2b54d0df21ce106487056a78b7a193ab2ecf79055a42a2a53d4a70d814cbe100932ea0c31634830564f8bea5972afac7512be931963a78c64a6cb18cc9b24abd80662af271cc5871c71146e36c851aab031ac4ac0556d8b6655b2255c14109553f2e3708fca8f1f040c3c753d387924f4a867d0d9219a1064867558fac9e563ab52d07b04be404aa2fc5ad28bd5a66131906ea3c716ac2bc51e1ac7e1af435f912ca3bf4784b4c91e3055a3dea8e0c26320f93d9e13987b70fe53d468e091df1ea20abc7b351df8576477ab51c05f1c855a860a781f4ad3f403c88f826320ed59de02e96769fd3142c3ffc83d0ffd3d2e7a582b11fd15a768c8908f04c640e27afcf7904c63d7ab4dd0e72d1b40141319070acff136c64a5095ad1a0d841b68c209fe7035407e4ee99dd23fcc1378261212909562d68254a61b1d549868650a13359fcb234eaf9d82099c7574f3f95aa2b7c1b18ad09ddb426479f82671dd94266138826521315a668f082af23c55a5e8958f0d04de4052b4ad5232555191e2d5847b0c8d5a4eafd95f6ad23548c0b5568facfe4ccab46cc6706ca304ab45cb1116060d8c599568784025a1ab44cb1103f229cab43c1fb14dd5a1686c90cd084e3bea75dcebb08323b02b41c427083646aab40c5bf0b7a329ab3fd31b2c8553be04194ee9ebb0adc1558f5ca1673e2481982ad21653ac61558eb09dd33ba476e82631e7959f67a68fa3033640423decf79225a43dc7e090c50f7a4492b3dcf5904c23d8ab3cceaf04c63b02970cf5904d23d2a7f9d05d04d23fca843c22105893fd68f692e09fdf16248314eeb86da0d945ac4ee384d63b8a772c58b225d3b2e7f78ee51dbe3b2c1338ed09dcb3b94136825f1dd53b967728f209fdf3fbc138826504d63fd27f7d0871fde09a4816508784de098484350618b0a15fc830519f8b02161c2c6919eacef16b412b4ee584c63b9292ed25d0b16163487d5673a14a0abc89052a5a54a3c2cb398ecca54b59dc9528feaacef09bc130907aaceb3c2c1368eccace709bc1318ee2a06f19a43464ed3a06e3cac76982631dcd40deb39903704d23fc2b39c26104de422ab38cf0d2cdf3b341578eeeacdb)) (q (ReplayFast.packedGroup 6 0x2bd42e6807b00ba47a4a208bfd23c22dba57ac07327a215ac2b185c52a4d298e94384830566322c32182090a3e12342988a63030651348cd81b9027604e4733814b025a2bd47508f3327ab476c2e6534b8b5209f2750c55b04b609f42e68f3294c7039c61684830566190c104851f037a06fc0c0812d053e151c53191f908b2156c2c991df081a2e04b334a6381ce147c15984831d4208240de81810a8e298c2ad855d081a111cb28858f08d5298e246851f01ce0acc2419287185a3a8410481bd0302151c247864314c60d645b7829f26965a6420685c52ca14d2e23591df088e2d9c5c085650b8a57da073d287091a147c15984831916123c32182090a621534073919b830651340a681b8985b30b43b2c76525e530b628f820928460acc64586430a6230b49a5854d1cca1cbc531814b233607d257ad1f90ab6164caba825b254a4f545fe8af509b630d29eac695160e43749bad5a316454d2e616851f0412508c24182b31916123429884d50d2a4d2c0dc812b02be05340fa83cf08a20bf4118827d0b9a4a9461a8b071ad6386c18b8df0986b30d45fe534b8a3e0824a1182b30c86466e0c0950c985b147c10494230566322c321903d0302466ca858c2d08d5466e02391f90b2e15749a5503d841214c40dc921d02ba1cbc2a64a638412298a7bfc69516de57dc89183132185399694781b898070acc28f82090372190c26f8c029917147c15991ce98bb466cb048f3a989b106c87d4adda1ae436c37590dc92a3136c25e46438a3e0acc8e78c4d12a2057c0a684df0412147c3218221025a31741e882b3091a14c4a2681f50302322c73286a31e3201ac126941d059a188434a901912a2137c56e8f19a7f20b9c32295ee95bb3134104853112a205343218221091a31742478e650d46137c26a848300d6093456e4e6587ee3c624a8c2090a3e190c1108c4d18ba0acc246853104261534394872b239e2544531d1d302e12546173814b14c61a8ca18824506ed190e15982c30c851a8e096812b07a24bb40fa818126fd190e6268e6502be137c982812d02563174159851f091a08242988f7f0c8657bc4a885630d4617248fc8b3692a304ac0968f7f260a57bc399872b029a0f4481e944d03ea0b840c0926f26fe09142e68b3708b21c344a8526f8ac215cc41986970e1540f678c92ec9eff524490182e325da4fe478cc3f51ce22cda732cc4d025a04ac159851f091a08242a685210e5620cca489374995f16ec6ff4c8ba53e0a942ae85e7276931165fe85bf188931761e882090a6231340a48c5d030203640fa4c5d8412147c626815d090615343958729025a04ac2468c4f2b6e51cc73883f52ca1313ea48802b25da01741734c4d8566147c0df4c458b722bea621c21f05d121be2dc95d310dd30f61fc83f508d5254634a84d5025604b40af91f90abe0c0c80c8950986b2bd457884bd15f525464a88bfc984f156c8fc4c038412147c24784830a9a1cbc3938729105640f4949919300c6159c071937b257d2ec61d283b118512dbe5fe8bfb0b725ae2531c3f707ea56dc5b74a2583fa305a073c4df09aa06fc0af815d0d2a289453180e717e6301425e8c0e81cf039c60183991761300e6218c3d097a30d2073c0e71763315462684bd18b9039e3a9836922a63dfc78c83d71e7258440738d8518f5298e5fe8c4514ce31bc6478cbf073228e60fe8a38944b28945fe8c2f14c528e63ab8a3894c7329c62b8a5518f21d240fe8a399b0a305a512c69512a2522c62a8c4f0b721d1c25e8c27176218aca44495197f62fb425e8bf490df1d3cb24483387f20fd42b785610c4611aa25ec6290e9e16e4329886f10ea20cc25e480da8f603b238ac13b02d11a8e10f856b0ac6510a159c80d144a057c0a68caf05664d6c06080b7015a026429887150d4625443a48a630d06315c52a8b89076a28e2531d1cb21d525463518715195e2894531880d029a0acc9ad80c1016e02b404c853112a22e745338c6f075a1d5c51ccdb526ae03143e049518d4632bc5128a63101a057c159935b016e2544b088a4706d243724a8c7150b721d3c6578a63101a0acc9ad84df0132120c63d86290192194c43a87850fda03b498f81fd18b91a8e38a8caf144a298c406814d05664d6c26f84d5016e02645fe89511472301434f86a309062fca351c0c90d45254628f8951225243ac3788461225d25465fe874f018202dc04c848d2b3a28cc5f2895312a207f41da8e65259649ba38accaf14c6123460187151e722fea531c51f08c21c3a38ac48d101a0acc9ad8caf09be030405b809918d6298c5cc8bfd19160eb438a4c03901a28940af8caf05664d6c060848d21d64f546018b99075a2ff29ead1cb17d1300e657880d144a057c86e8deb091a137c2988c8b06d211b460196c7080a44229bec5670d2d4c762c885c50ace4fb2657c48d05662034512815f02ba0a1c13e859123ad12f63f684bc991b1654a7d86229917203428f848d090611846458a2502be1c3c5f8948b19191c5606481fd26ae03b438a87530efe32bc40e931ca68319bc9f652d786d22fea8edc27d23af16a42e24b6d8ace1712512c2b326b612345128b6d0eae335e3a98ca696db582c62b4a2585664d6c060851f041228940dd8183149b29345b691db169d2db61d6839b17b129365b591d717c92896512880d09be) (q (ReplayFast.packedGroup 6 0x5c2a818d02d0d7240c2ae1c7292b85282e506836314155c3e588836316055c36166808905895c2e23882a1011a0b9a7d6cf5903363eb2b84d22724455c1e06a82e6ae0b179c1608d5eae070d945e4559b83fe566ab80c6150eb64bdab7fc13b209922364469015056e3deaab5c6b12ad5364e6c99044a27311d485b4fd98ace157c2e24fc7862e0ca41968fc69fa33f4418a832722713f467ec830f1fa14cc699880eaa66b0e7499a41a382ee0eac0d152218a0e4882a7dc55d29f552e6a5c95ed2c4e2a9ab7ec0c1037937de19a83071bed389e01f8e26a77f14d49df43818b964bda19ec5670abe172a0e5c2ed1096211c3ec87df07060e040e58289067a08c417156fba0322ff2a67c6690206533aa8cc58b2a311cfe8e991cf0406513439f55d1a13642f41bd90ca81e30114ae840eb81d6071c0784c038e9e1fcc3fa888310d6300c36456f98e9a05e42838238a9270324a4956f788c21c32b58c2251d9959de3b183e2ab1b42dc74155398632405a944d69925114be62ad92f8aa3b117416653ef874a05ea9d3c29f011a563296ac36d24b141be12f82611df53b8e771906ea46318ac3aa95391cc944f63aa93a71cc940de9f78afc9fdf50f4696421d821208727edc7392cee0d5273ac73109a5364e7d3913d062a3f6a621c57f1fdd2cc62b485610b8d290e2b585630b8d27162b2855d0b8922461108c4291033a0cab6958090ff0f443b0863b0e850cc61b483b10d060cc23f1d3d1036d1f7623a94ba8fab00dc0cc80a28f9f161c6618e388f17011474381ab2439071626e87510b7e0d9411980a525aa22040e2951c8c1b1834384476f86c208cc837464b87d21d8c2e644a3ad623d140ce8f6c86834f14a62433f8a6a14dcb77432f8b16271481b41d38206070e33484a282f70d7c17686a10da21d1c34187d50f9e22044488d93065e1b0c379803d0af6070c3f18fdf07060e040e7817b0bb20abc3ee864b02421dbc3c541c38d061b443a382ed06be1f5444886f30bea1bd428086a111021b0c2db87cf1b26558c26a832f023e0d040e1887f0efe0ccc3ec833f1cea098c0e8813103a61f74312864b09ba2cc45218c5306ea48c2521c213041e15340b5876100da01e40778a4296632cc410983772deb083c0b64b3196622c44b19c7630cc9070e1af82ed03851f563ea87df2c655bceab680e1216d5bc6732925b2c8d5bbe2d3840c894f063425356ed827a5bae101816aadd31c0434a56e784f21732b72c21107c15b8e2c885c4adc3063c3728392adbf169ca7356dd8ce64a4a253c1890055051625386a902891f2e0c787caadb7145c27b56d98a5614a464c56d78dba1b842bc56d58f5e38e2b69c4df19315b46297852b18e55b3e2d286a90af15b3607f94aaad9757ecb63c19b102e177e41f850c8097012c8fc40838a5e14ac04185df087159a6b348cccaba710c4ae99656abf714bc29595faad6b0cb409156a9acae376ab52c15d1aa959a6693815d1afd595e29585292c315926295852d0cd21272b20c0890055588600d92acac1714ac29686692c1621cab0cc6eb0a1558460ae8d42ac174b9424e44318a5e14ac2eb8430ac1309b469155fb810210caafbc19b0a1957be295852d0206127aaf4c4332ba7201c41d55d1822200aa10ec66d043956de29196b6ab5b1d7c1f155a380e24aaa8e2c5d7086d468e11882e6a1731d5c57a50b780d2468a81dd1c504b53e9e7d3832d062e3f22779d0b7217210847794f8f9f1e3e4c20c8f9a9dab3b5481d95acaa8f059c0af9546a34716cc2084edfa34608ba76acedf1daa106476b559d9bfe1074705501d8d5a13427d3cfa706324072abfc63b241a036606c82e2aac315942ae85caaa174eec17f54a9882e3c02a53c58b295119ee4e689cb0d06254a33bc67b0cee1d0aa45c6a90e8619ec26940d981b20a92a44d2a70b4e464c034920ca8f719c43378742a88709dc96d544183ee0efc04e81a2a87307f41da8c16a60307f499f527383fa0e6c60b42d7819e0b5a937c58f0b89498610096408f0f1d5c3fd878724c1183630696189eff07f47bf521383fa03243ab86292601466e35884df2ae53dfea3d80ee9ccb1d54a3647c78b761d3c06392610f8e484a645c74f28da212c426888310d61b04601c71f0ca513262648067082512b625684fe95eb18ac06393ca8c87012c96342b3a40a3c1c88f842721e5039e28f848d041214c41598c8b091e039c09e84df1fce300ca2682130a9a14841fb81e7030a06043948483099e28843218af506b2466c732812d257e159c2af85c523f2489c7bf9205acae10a42118efea3370fdc02f807724e52bd674a807715e9190e104851f01ce137c2a68729042614c4645813d289a3f9c24786432ae60ddc74a816d025a2cb281ed4a71d435a9413682671fd520ce0b3965081cf120c1598c8b0c86082428f848d0a62039c290875d287220cc0df4df3881a57bc61ac5af0e85298e73f85c4906713540ae814d02be20cc0fa83cf283a1144118827d0b9a4a946b18dab1b5e0c2461a4833830a060441984590c42186c0f38a630e161ccc6f9901927aa0a1c61a92a5185b55b459b4a638c36182c37d869724de159c2ba866f240920ce386870f0dae1b54223957f0d2d039e0738729250e123428f82b3185a20cc2418c8b091e298c81e8183037e04b40ae815b0d2a) (ReplayFast.packedGroup 6 0x3a744f243c787ee0fec4d08949133a263c1af86a12ac6135426642f1878e1da40eb87930fb61f944c582f112ce27cc1af956485e3226c1e393e9059e0fac36883ab03464e347ef82ed05e2253c5fe87470d42523c90787250c5e086a3cdc3c7272e07dc3cd8131026a23cc00f83330ad209642b08017003e15a403d85cb254a23da491c01f0ac215a400b890900f6172c952491b87ee0fec26f84cc91e723f447983f707f64d6c352892f13a123f61fb83fb13aa24bc35248f387ee0fec352872909a625543ca898e91cb22cc0fb93e90ae615842b7856907ee0fec479891b126e14bc06488e506de24441e3935b12563a7442388fd0ed204c409a86a5124624be39484d291fb0fe41fd817902ee249c3e5891491cb22cc9f488f31236032449b81f70ae615842b7856911ca23f447293e9123603240fb8e9d109a47cc99f48fd9256123449786290e924f2a479c193004a005c06188b327d226dc24689dd11e623f49e6822512b523ce04e8193004a005c061801f00f623cc759809d00de50dc48448f3adb623ca4eed34f136f22cc04e8193004a005c06181f70a024fa42b0856f0c4627744db8f7b0bf226f406480ed23e6213493d935b13d126de04e89b713de4a1ca1b89e093bb22cc0c98025002e030c2b0856f0c4602744ee8f4d1ef617e4484822512cd2776480973f12c52666970826f2cf50e069cc89a283e722cc4d181f30701234e46989e50eaa27aa469c74f0ea22782466c0c1059915de0ff931885bf081c1f241f3919a15dc92582070ae6007c012856f0ad24bfcba2863b0ec6479c1f482a50dce55fcaac920304b207940f982de919b081c9c54577a7220304979872b040e0f8400f8569239e0b9c1b882588703268c2bb8025002e030c9c8928727d2124c2b085690ec618641c04577803e15842b783f5002e0fdcb9e8c3d2e8e234c47085770c46197c03d8b368aef4fa446685f50c32236431487490ca221d4427857711ae07fcb9c85408aef186445d801f0ac215a400b877306e201ec2e485772549234eb9e88f7187a5cf400f8569002e234c32f807b254a5cb412c48d3ae8e30f42fa93e90ac215bc3119397250e26640fb82c30512234a4ccc3f907f6504427b81d90e4e0f9a469c8d31d6e27744f789630f2a26624eec62913b93ade4c489bd07564792469c9e912b6234c1de90e493bb4c34284850513b93ac675b8eb11d595d1e61e86152e8b4fa4ba1d28709250b7e1a582deae830fe41fd9510ae7f02741128f4cae7b0fd41fc846b2e7e4d3c2b0856f2e795cfeb9f836f272e5d0461e861912f626644f7896327de27aa318ce9d0f2a18c2ba0c62118795cfe9f4864926b6124ab9ec6232e771d7c35248d391a6141c28489d691a7235c28188d2ae73233c28489c6ae6f04f426656db80de3acab25c4dd2c95523e1d5948eaad30fe41fd86d92db54fa632283f707f2038424053458e1a1ccc332532f8e622ca2925c185282144de4678d97a26e247eab48d97030a270c0c1898b249622cc0ff891f13464bfc4e69345074a254a994c3f707f218943148481135d247e6cb924b116655a461e81bf030a270c0c1898b02ea4ca448f86211399247e3ac898b0da615cc2b080250ade0fdc1fd891f054a49cc1cd87ef0fbe0e0c1758953283e25c469689c113961a5c26c901902be42ca994c201073e4d12925d329123e55a40df8d97030a270c0c181e507ea0fe42358621139a140c4c5924b13460e7c9f4524ba496056c94d5329aad2365c0c289c30306262c2b080250ade0fd41fc82a9054a4ca44d1927908d64bfc311532987ea0fe4100875907364cbc49d93291392305c3fa886b08d617d424396432e6718a44d755699b2e060c4c581e501ce271cb9989a32ad21d6404c90210182247c1cd9356ae674edcb995735a8de4dbc9d857339b2e079405b88b32042039c4e38185138627243aa81ff01320fec23080ed23e62134a3a85431396273426a84d9278e4a4c4e0502187ee0fe406380c9204155a605b88b28e23038438853e5a39a4bca6cbcd9712a54d161fa83f908d617d49a253af92e234b44e05021935e1c4449d4d97a7ca365c4e690210776030448f5021a04244de07389c6a043365c4e694111386140c8724d978ae6158434b870f1b2e11849d74d978ac215cc34b89cb00520fdc1fd898b0606080c0dd901902be056c0a58521099a271c4e0869f09b2365cab4897105da451c89b8329204155a61ac837106e6268c47b8399040255a41379032ae632b5456f8369159d5cbe101944cade75bcc90155ed876e52e2a64d4b92bda5322b96c20d0ec65cae1b883e8ab53080cad45729890a42dab93cb1f09ba2c8a813c4dd18ad3ebe7d783291fa13ebe8138faf06263e92813c3110656409a721d2831c860b9a278c74309e25c8ab92c4dd17f15c8e33b84b4ae4313741b49520ae3f0d54b8ec5af0d62539ab8dc37125b1071635081c4812f062c04b442b8eaa16e426e842aa48b121ca394fa788ba0b1a31cc6392d45364e7d38d928df3142492283b70df21fc22f1c5e30bca1d0aad3d5df2b4d5c662ca94d89f9b3f947d583171f995c5e30f860f0af15c5639483e8ae274a5c2bc85e7240547963a5850923c9467eab5811b2429418633984b4a087467c83090430af64102b88c3bd18615906110805f07ee010cb20570b8bce))))) (q (q (q (ReplayFast.packedGroup 6 0x141c247848d138622d445989c9282213dc24181e303ca1cc44d790212652134c297885b2b662702014c3ab13961d1c368836f06f2230c2b98029116a19ec18189530dea05ec44b897111061b141b482f113451efe3df812486df55a41e289cb06de270c29586d311a2123445a89c90e9e247e31488dd8b724802468c9af09060dba45ac9cb07ee0fec49b436f9396230c468875b06de275c3a888dd003e249c30b8491116a07fc2a1884b1106247c9ed89a2923f272c4eb875111860fdc1fd8b2909c21ce469686652b9225d246ec751090a26cc46e849111692376461946d108e214c93887f924e604d4b26893c91a73d747a5436f91a2271c242861511a6230c4e588cf0a0a26bc1bc836f2b0e254a1b7c1fb118600942b783f707f604d41b782a70e722ca446e48d38a46247a468c9c91386271c46988d11166121cb9988d313960fdc1fd8933126f1a7c35093ae92670f144618dc7119e148c6cb48d18da614ac1e289cb1186399442389330d3e2342499c8c31cca211c29589cb07ee0fec4e08d2d12e21a84468c8590c5218ac46889ae925f080c0db492b86c64e8a491c5bf06ca583a48dc8c30d8a1b1c35088e0922b03dca2c49118ebe547a486c4191f71242684d9003055e436a482c1ff227924061b8948091fb0ec41b484a091e7426c80182ad1ed523be3a5943924b651b2475c52d0a56273a472c3ab25cd23862dc897a91bb230c44d801e91b3078c0b648d78eae194a461c8c309b6272a461c8c3138123469f4893a9187135446148c78d9e1d3437a48c387ee0fecb9b4239813a08e245dc01f11760adc1558f689177007c7aa82b11ffd222e445900e913759cc807488ba14a0ab47ba47cd83d21d0a3cec0410b1a34543ce45a18b1a55f210ec3350b4208723d9c135127516863e687b30a7115a6408929487eb060c1c74057a2fe10648c3401f9136015c2b4801f244a1a941fa83f704f6117c7c7401f8d4a007c00b807b118e1a941fa83f701ee3e3a2b4c05711161a9400f85610ad2005c1fb85a1205622ec13d88c28b43222c2d0841900ae1a941fc88d1235e457c13d88c691a3222c2c6803b0d4a007c00b808111a2097403d80e5013e1df440292b891a3222c2c6803b0a7a1eb440192b88b43222c01d80570d4a15cc014801f002e0fdc1fc91a5208e456c04085a1013e039403d815b04ba0dcc13d8fdd0602469c9b8913e8b43222c1fb90470b1a015c8ad86a50efa20149bb815b1fb9015e1fa83f72ca2222c352857300520fdc80791010b1a0104463825d04f244d483b87a500ae16843d8823f06660cd418090c2918f1a9400f85610ad2005c461c07b0922172245dd0470832415a252c52d0a56129244dc88b002e007c352889b00f609741fd88bb117e414245dc017003e1a9444d807b04ba0fe445d88bf209d22ee45d911c917f1634a8448bb89ca0fe41fd89c32e82504492584f7139a0764393854d2e71226e35285610ad201e42e587da91170fd487947db87ea0fdcb28479b86520c9c7f24765abda5322392c0330b0e330c89a471b8e963c52352c3f507ee59aa317c373060114f62c691348a731684b1443c78e621c221b7c53906de124c4d1934f0c2a268c2b085690b9658ca1b7c9a30ebe04d4248836f127e25041c0c6292c950dbe29e8847103a4d94202838106de16f42dc86a512090e061fb83fb13d6274c696897b038a1a94480436f8c665502108c13d123507ce05c82c2826b04d44d181f3269e0dd403c8e71050d07ce0f980d505ce084400f856904b20dc41f041f384221cac1f341cba78e2ca209ac9a303e604d41b78381078e22cc0e589630a0215cc2b0856f25fe259c3498bfd0d4218bc48686230bf219ec897462f8e924fa44a786290a5e4e5c3b2894912b65254423927a839722cc28083f907f618bc28f871b272e4a6c97f92f306b21c9c39593e103964e4448441cb83964fbc9c888ee839727ac4f2899d280a49ec1d281ca8e3715cc199802906021c6c97f893712664fbc9f289148e37148c28f88b3139214044e683bb0e36271a317c01f066615a412e82590ac215cc01483010c5e4a6c59892a502b64bfc3498fc71fa118be2b085730a461a6433d9016878f0e049c8939911c222ec46c88c30ae6158446e8b310d2616ec341912c87030ccc1c093b7269e22ea1c0c01f0ad2097412c920d03ba4eca1b7c135134607cc459850107020dbc1e3929a87d70d2c12c43c787d60f1c1b885730ac2260c4a283bb06ea1a4c4bf88eb0d06089481c43eb8ae600a49cb830307d61d949db87250c5e0dc44bd472586e225e2317d27b1092217c1b8898312d625fc36883a525390fae1788944878f0dc4488436f8ae600a41fb83fb118e230c1068d2d06de0dc470a88d111760f1c9cb830305e10f1e46c88e10a0215842b783f707f622fc31183bb044a17e438d904b20a6235c25d854520b10e063af92ff118e0834b954135934607cc1c088e5272e22cc9f48135019226f44c483c7129e4fbc4dc413591ca4e5c4598501026a0f1e2b98029060625c4178c20d06e204ecb8a8352826b4fa4178939707f20fec09a817502f205dc4c984ff0e4e4bc2178c3f707f614a4296852f136a26c426f9736826b0ccc9cb81f7003e15a43cd885311160bc40988135078e0fac47e825912450fae94383ab07d605ec74e895a87d7) (ReplayFast.packedGroup 6 0x56c4f88caf13d924c649888ac917711cc111821f2032056c7d7969d0d063f1c45d897c926311cc4af8bfd0f8e250a448d28711aa11cc2b18571043e088444886232156238c49a88ab125a1d2c0ff939524f63a74a3a8501117a2494103929b030a290c0dd815b254923ee111821f2e3522ee1198ff0916f11cc2ba82230ac6087c49a820d07d224c4349890b06e21a0c48782332106423c1878ff8912322ec44888b700de238a45bc8b71176224403788fb1341224600a801d00f6158c2b588a90b96224245dd28711aa22dc3a58015003a01ec11180230442269c45d897701863ac44d6838f03b24eca4d6c8c9013a22ba4d3c4730aea158c2b8856b1156031c0ff80ef23e62134a3684dd2b6925de111822107ea005400e807b117623b4b588946917711cc11083a905163bc245bc015003a01ec239928711aa088c11088b7126a22ec0ff91eb0efe49c44bb83f5133e0a2c9d88485137525de49a88b70046088400a80c311be027475848fb8446088447183bf075223ea49cc22304420e941de88fb91da0fd445c48d593ce23ec4ac822304420e941de899507ea235247dc8fb043e24e449483fb13be25dc4f18a430b76422a4bbc8fb08e6088c10f82332e3625da4d1c2611df90fee11083fa9273279c49c89df13430aa40118015276e2676061894892730aa42b185710c9217e431190e888e724e410f8221291a11ca4ccd2d911d1264e2dd8652931f263c4c98913077223224c9c3a1074622f24c7c90b128e0e9c460498b9316242c4a383a912c9262e4c583a50776244a4c5c9350742267a4c1c72b27ad224610f92a488e724e444884731306124a4c4c37f066e0ce493f4983843e0884921497f8d3a0d5a458c74d2871229e45888af073a229a4bdc39f12251a960fe87570d4925e64bc88bd073a244a4bcc39b076623224bac0c9123525c648b89ab075226124b7c92d134e0e6c4cb496b8a3e473a4b3c06f1235258e4cc96791d59256e0fe8a1e92ab0e7c512489181c21914448447392725244110821f05c207740f287330e564a0c2ba8027004615c423984470a2213ec2a684df255911ce49c94910e56088410f82e103ba254c941854d09aa031439c942b0c4a25544d6847312dd255649c9491043e4a0c11082e112a61ccc0f2801d03d615d401384fd096a26fc39c95c492a7117c110845d23be57ac48e494f8442252423090aa92930884a22494584420b1416185f5013248824a0c0c10c3257aa49fc6d90e1524f6060962c9277088c11083f4926f15d42b18696926702d4b1649278442188416241f3844207ca48fc2231fa240e242dc18f10b5246e3a98f7e803f007ca3840a58ea2029248ac5a904f24aea47ec4bf27f123de32c866128f523aeb8e91e891c318ec7ed48dd8b1a15fc80948d1808e01ea467c74d27020f5a461d1c921d522ee483806f116d22d618b94a68947128c97448b387562faa44bc1fb03f207dc520485b8446088437283968def142437b47e5802e07ac06d80df02e203c40b647db8fb60ec41d78ac48fb72ffc1db8a948f672c7c5388b0f25d62c92362c7572a751b063608f23084245ea360c41b08323caa352cd852c8d19ee21091548ae71d64930456f9e3a106479045618836109c8ae44bd836a0b0a250c15d050d0fee30c82c487f309e42e443f781320b321e1c65f166d0dbe22f81b6842312042494135a0de3b8a014c7330e15009621390ba803f47d43fd4017802e007c10889c6803f04d400f86151ce21f6c10883f707f62ca409a801f004a4a041fb83fb0422138469687290d3a04d430a89cb0ea21b6c46189a32c3a212c44180290d02117438540299186246c1b786c0803f009410883f707f6007c594872900510dbe1b188e0805304d436d85730ac20f0a00fc8c30d4a245400f40258052262a00bc017032604d42919136802f084409a88c3004a005c1b784e1003e0aa406183f90c2a51621fcc21107f24fa424943f9804a005c461801f0552030c2b782a3117642ca1b7c1350ae615841fb83fb027a134c394873106de11741e1c6970e110dbe1fb83fb027a134c3988729026a15cc2b0836f0c2a58021b7c2111396230c24993e9116627244e3836f1275084610883c3090626ba1e1c9cb118612344e484bd13810dbe2dc9230826b00a44e583f907f622d44c589cd0f961d1c4e1852b0d9e0f0c09a89af27d2121449d89c90c56237209ac9cb139a1d1c1fd83f90052262c3e589c30d9e04d41e183fb07f200a44c587cb138614ac45a89cb091a247c4e44135878627341fd83f90052262c3e589c30d9e14ac4e58747116a230c4e3850306de211c42987f910b218cc49d813511fa254a1e1c3c307921eca1e2c7fd24350dbe3a8853a85e31b6c967417b8e621c2a014c02901ce05ea014c029119d05ee01488cf138e0bc4925817b1396270c28184a112e24fbc4a942f18a02272c0bd87470da20f144618519094222d44e389710a520dbc4d7867b0fee216c319893b026a0e7c17844a1939605ec3a386d1078a230c1fb83fb1a5a23ac45a89c7138605f41b789af0cf61f943fb885b0c6624ec09a839f09420db41c2835911ee0a249fd467b909e14ea1b7c8c327d2121c242893b11662724732862b25310bc61b184a0805300a40bdc36f139900a60c983c513960fdc1fc83fb0da21d1c01485012e72)) (q (ReplayFast.packedGroup 6 0x88c11092df08e60afc0eb84730446087c1cd8399115a242c4af81fd0c560854b23835905a24b644a142d186c62ff215fc8af132e251c0fe862b075a244c10a964706d2266a0ebc02f0446088400e92df130a252c1d0893d122d00be017848f057e075c01180150d9a267445e42bf8446088400e92df03ae2324017875d11820e6494288ca83af1b3415f82230442007496f8023002a075c16888ab114e2672168c48f005d0afe017928705a203941118221003a4b7c01180150d9a030c19d86cd05a624740728023002a0aa406181f708e6031c110809d1ea20afa19dc94912250bb63ae939e85a7039436682230442007496f8985004600540618391122d0b460eb82d1073a0e9c366891685a3088c110801d25be075c4c286cd12f1075e943802e82ef0b14310801c805f00bc00e8621210e00be01782230442007496f8473043e0cec48988bd125205dc0fd86f706ba41c41bf82d305a20bb448781d72732245a176c2ed12151bde1118221003a4b7c4c741d78a5211cc1e48223043e1d6427687f70fde075c45c88588677088c110801d25be263c4a7402f803a4e64017833a8de70dcc1a7433b8446088400e92df0d9a0cec48b46cd924e00721fad281003900be15482230442007496f898f005d0e461d38948867725e484e402f8442427200ec02f08c222ec00e402f805e252400e402f86760074154802f044608841da83bf12e20fd4465433b803a00bc111822113560cec1cd83b3133e0fd446f433b803a11cc2ba82230ac608844b2833b133e0a2c8578ffd062e1a4c85a433b8442427419d8359005e26ac239822304420e3c0c188df03f20f543f7885b13b614ac47f898107221b341e4821f13e21d4c350885905a641c219dc01d08e600bc4d5822304421bcc145899f10b60e3c47f818313b605d44c088df0a5607e44b2835b06761fdc1ea46f38446087c1109069215e42c419a92d9130108563fa886b0fee1e1423982212c86085492f433b88e60f24111821f04420d6c898908521620cdc16881d6803b00bc11182210676007449a86f311f20edc1c7818311791bce00e85750ac61bdc485401d86760074379952704420b142b1856b0c321712379c5750ac61bcc4b2893d11be0ebc37bc6f70d2643aa379d62d01821bca37bc22323911bce3a6835904420b142fa962d013222a444881f9284e25143f8885f0de6255c42d89470da21bdc4ac80b90c32120c456895f29262532379c221058a58b411191c9284e1fc442f81f90e9a17d437c88a50de5224645488c10aea158c349889111b522a61d883b71181229604c822304421b343688391132a02e430c8483115e265ca49898686770cec017894b135615d42b189a90d2622421aec223217d0cee0178917114a00bc4d5893b11960ef44a5401d805e0d7419d89ab122e261400e83a512950076b16802f11e202e400e433b915207cc239833b06ba00bc2ba82230ac615c410f856b044224d448988f90e9a41c46db9005213a08cc169825f121e0f5cab587ef1242525434f95b491530cec1ae802f115224d448988ab11f21d340fe8a251b6e2312454c02f2c5a00740608e90803b007410f801520e24014130807b1df90cee1ae84730792088c10f8221120e238c47688b70e9a07cc45490711b6e427485f80c703fa2554169837d0fee1fbc0eb949502620cec34e835711d123e64bd8916919f1724b4d48c58fee1fbc23983c90446087c1109071213a42fc11982d305a20df4487949503ae22e634e9358916f241c1cf88ec914b24f47484469818223221bcc0c105850d761ae890711fe26041118221071e060c46f8473046600bc4d5821f20e20ebc4b2435d844608841c78183005e0d741bc88cb076223021bcc473005e088c110838f03060d7445288ff116e08cc42d83b7077a245c4d2850711720b0c10f837908d241e21bcc379043e08847fb906b212e114c849928b0f761e942329557212122e601783b7122e088472a48b792da0edc46248a591e20edc45c435d805e11cc452835d046623e447148a5844608841c7818307221b3447f885b12da243c4b988c503f2141c467435d843e3fc41119081044241a41c7818307221b3447f885b06f200bc45288f9116e0d741bb908491f3088c110838f0306216c47888f911721d340fc8944919f5be410a9384916f087c45b908d043e3fc469a8459211122de10f802f06f2216c111822107221b341c7818320d242047f88e55114b245c4718925117a0d8428381f92df2233c9c18039062e162c76f9246805f088c110802f03e64e4448188e3114a0e4439388b6914b00bc0f9890308e622949c888e30466088c10f89131316242c1769080914b158c2b8802f24f207cc31188fb1149240e2b18571005e49e40f98623117523fe111821f04420e441c787312b25235605b89489177088485548a5844242ac487402fa72200ba448c68321d500be44888bb005e0fec10f8a43254900be44883fb05524a1c46a8473044222a447f890703fe18ac01788ed114a22e410389031af6085498649038a02140c47c81852df922963688221075614240bb8e79262a08562fa8099059500be45284730446085411083f5005e3a7445c48bb91220fec2ba82230ac623ec52186931176241c48188e70d0624e480c815b123d22ee2b185750d26088c49890191176) (q (ReplayFast.packedGroup 6 0x34ea4b2c321064e380a4afcd6d1a520c746b7494d8b1a0c844a649598b22510a25bc4b7088d255e1a2941c8bc3178429a85371c9a38f4214947319d5255601c94a692a7162c18b894c8387471400481c2929f0404a55468d8d1a155c8fe494dab164dcc2d0494b8b7216f453b49478afe4dda2cdce272435041696e8105128e375a299cd110b4104162cd85310a6604124a4c591067a1a5a4a3c5310a6a13744a2c4db19251cb61918dee8b3714040f081e90a6606f406089450b361cb44a1cb8b0a062e0a396c1e90a0207840de81bb128a166c4a1872d128e140c5ff83ad07ce31624a3c533193e0eec5fb4943aa5e14cc714844f08c2389471a84e5193e1bac34a8e368b3707a428081e1037a030429885330b3625244a3844f128638924a4c5311709251e4a289470a620eec5fc459b928a14040f081e9037654bc0de80c10a6238a44a4844f08c2166c3788b97057235f24a4c5310a662e4465a83bb180d251e2988ca4928b14040f081e9037a1cd439696f69287139464c4941803201ea49ecb350d062cca366cdfb0d9924ee3f888bc927320cc86749358c12184c2bc493381220584b504931864a533a204c1030811234e4698141099924b62c88d48925349343e549279536141c6034925813a50d2491d64b17f924860ff875109ba150c48fc84d23e647aa48ec6d92add2466111821f1331245e0ff80ec92271d5432944eb8a0e13aa487cfc51f660c5c7d1490ba4da5102483c32317f9240e3b2816a91ff163c31148fb80ce387a47cc5072c6123c61b481fd0d8923b604e935691d31f340dc48e3812a17c415148df840606ea46dc203258a06da46bc3032031235606f802a907302dca3544eb82f213ac41c942691a7132c74186a90601000600080070249233e2b585630b95232e2b585a90b4e01ac015402f8ea600bc1b186a12aa1114ea3f84530f9523262bc88930b890fe62d483f88b5716ac61a48c587764a7200bc0172e25230600b9716917b005ca0940f1802e03c2306c0170c1922ee00b96d69173005cb6744a7802e129a3f1c0170fc522de00b8c4e916b005c9e848af802e5af2351c0170d4522b600b93689157005cb3148a9802e3fd217ac01705e918f600b863c914f005c6a948a5802e3942448c017279d21fe00b937890db005ca3e45e9802e17a242dc01726fd216600b92568fe3005c94b47cd802e4fc231ac0170c691f2600b91bc8f3f005c9334769802e47ba3b2c01723d91c6e00b91f08057005c0154579802e15e237cc6eb0c011bde2ab88628de754e480046d3807a19ac45a46cd88a2361c1338d6a8d4f079c3e6421583f60852328c1fb0e3517ee3a689548b9f18ac46b45758d42248a2b8c3d30ec914f61db96f8828b159c0a244e984025bc2256c1fd217111a6064930083af083c0eb41438aea050a09ac57502690fee020853c87eb1d64b0e43c99bea358a1c8c6d92b490dfe01c951886fb162495c435d8b1a310a19dc5812c110ce609c95a2866f07f4b2342f98a6221fa0c4c18909590b4e3ac96ac857f005c167847325d908563a586a683e70d648f041d7ac0e56420bec3692c05050e355814282ef19cc9cd41358d560be2098c3992c4d00be3a995b0804704d47f5900304ca3b3200ec5850bf50056239822103ae07cc9e0817703e6075c017801d08e60f24111821f0a46250430a846906764f1c295817d042a22ac06381ff002a026401189190c6651bc3cf877f026249c43ef8357110a495419b890e804712140bb4015803a00bc0bb875b0c2a498c0118571002a1214223401582ee007430a8014842b12440bbc1f303ae00bc0bb82bf126608544a982d3122e243c19c892909da1fbc3ef9483030a2494a0f890a8673123c0bb42d383ae05dc46a802e842b05dc01780b7042a088c10f802f003a148c8e986f2842b05dc0178933042a075c2b1821f0ad6233c47142bf87ea05de017801d25fe05da145c17d0f9105de110817703ae0d7410a81f308e60f24111821f044222ac4968917018e18ac0fe8757266642748388db70fde0df41bf876913122164098897f121d08560f981d708e608849e041f383ae088c110801d25be11cc0f988af0d9a244c1458997042a26144a4875701324b2a145c2230442007496f82be83e700bc1118221003a4b7c05b81f32742244a0f9c02f016e25240ebc1f305a60a2c1118221003a4b7c489802f03ae148ca418185124a1b4c24789290eaa14a405b91d308e618ac1e48575004e008c2b884871232288422380cf002a17d432885cf10ea1a743f6931f124212d42694015805e00742918563002a4ed2145c33908e60a2c0eb802f044202dc1c882b71ec90e461108ffa867311cc169862b03ae00bc1118221003a4b7c1e4821f016e123c29194831ea2234c4ca8185090e14a43aa8991130e1944067887510da1fb493893bd263e4ec44c682ab056255ac7a78f5712d213a419c85ce85a707cc0eb82230442007496f82d3250225ba169c49103ad07ce0f981d783ae0b4c1c8839b07320fec4854469803a1d6c01789410c2a498c4924391842a0b4c0eb83fb122e0e844a5433b805e2504246892885a7088c110801d25be075c15fc2bf1226185485542cb9eca0aac7a642bf805e064c1118221003a4b7c30b84690595075e017801d25fe075a10ac01d25fe00ba0ebc01d03ae) (ReplayFast.packedGroup 6 0x1b7e2f286df0af1319e0078cc28d5b4efc3568578943f287c6334d3b8e8e23e25c7cdff1b26108c4e4cfcd13922e3c82d4d398ada0a92699ca01147e29449758a568dc70bec1cb86e30af134a608a92ac9a3b3e0435c8f829a33328c655850915851abe2d584108d571abc35585789803129c27e4473859e11cc16c829d18013456b8582e29a0f179c2bc4d01812211c2676c485082133ae457870c99cb02340714cdb99b633948c886bd230d339635d86bf23113386670917b083a45d2670c41708464602093d545024d00967798ce1004a3bd2670c41908363bda61ac14d02b207d2360c6c1186a45d266dd15322a21ae48a64ccfa8f251aa664c72707250fae2d883ea998b08c42288735069a178c2bc4cc3803622da65ac1e503ba06ea0d9c1b3035a07d2657c27725a5019604480652801325e02f90b71c85313ea1983b3076a29e2621c58f23ad30f619094aa80cb022429b81af00ca178261ad181084e3c92609c203105530063b2897297231bfc4494b8382c2053c4514b6d8f8624ce0468932966305840a781f4963712142064ac582c605440fa4ab9916a07d2531c10f005527a637586f121d51bce4f486f29487290c7ad857b1eb1290e2c085871f3d29061908325202d17b645d85ec944b1d949174a1f86be304a50cd54f168e0b445a549f3943628641b18a268433402c808900d04323d324f8d419171927be45d84f693db00dc410877b27fd27ae39b84fc93d30cb47e849e7a37e441a4f2c58b007a54b23bcc0390ef227824f1c71b0999278601c94c293bf0aec2eb87ce939b27345fe41a78bae069a4eec093011e1f024edd00921420ab47b849d7865a46224eac7350601274e8f485a50b9517b62f6844693a313d435349cf8de218024dbc9b7142d215e7b383dc8f1322ec27e4559871a0a9a1f8c48d0b990866081819b006e25943c481268387405c80590151fd6404480682190b06175c1f884e50cd2215c2ac88151012070a4e6c4dd09b630024e5c32706523f124e4cfcd065a0c548a34443888613e24e1c9c3200a271e801831d1f45270e4df89c1a1960c9c7da49bf86360c2485f49bd831626ee0c3802a93733c9c20d917e936f2d4c2ba8b46936b15c486549b383ba4db24d8c3cf027607d24d7c3d1027a080c351882b02d201dc45a49ad841603540fa49ab91721b2a0a2c40d028a552a4d4c75d0a2615324d3c75d0a3a15324d2c20f027a587a4d0c06500c207d24cfc11b0cfe34f2204c6690811267601b819b2431266e1c381f49333517cb79956c932f1f344cac1a903e9264636d870a931f2234865498d812207d24c5c0c90c524f2a4c4d017130f44b41378f0e930b44ac87c842708323c34b51910693031ac40a39573233e00ac436818b03e925fe348897d0cde19c432d8663067d25f65b6869091f72c1c5758bfd06c62bba005c00b11f516ae00585aa9267002c49948e9801623a2464c00b119123de00588f692f7002ca8549798016569a2f1c00b0bc513c600584f092ef002cb91497380165cba4b8c00b28ad25be00593a68e7f002c39f478b80161e2a4b6c00b291525a60058de892bf002c53146a380161a8a451c00b2bbd19de00586769127002ca3d4859801637ca42ac00b20751f4600593128f9b002c74347c1801648723a1c00b1cfd1cee005923e8e6b002c9dd472d801651322f0c00b10b1045600581148b8f002c3e6405b8016016a29bc00b0f8114d600588928a63002c95b44d78016228a25dc00b24a510be005921e882b002c904410b8016042a19fc00b0e8507d600581f483d3384cb3a41e18406397c0b64197801623ec20841058016087c37d86ff0c164adc2bc400b801614c429a84e11bad002e0f084170016378c21181e0801707840cb81051bba14dca5d81e91a32117473683ed032e14dca5d800b100a1ebc91a8d7683c307846e043078ace0c1a18fc4d7192d065e96e819683d3041422f8ddc832f375c0828ddd03d2065c22b8cea832f0ff420b8196860f157c2e341e9820a377420f8457032d078608284571bb9065e0cb8de3067e33b42128e3c832f108c2f0400b832e002c6b38db9064e2152005c1e903c204146ee830719ca333c66d83270cea332408781b5198a4fb40054307860e0c7c0cb81e1020a37746708415001634cc0af8dfd2b56347220ac32725ba38b218fc3070852378a183c1e90b220784a1d8dac83d337bc0f48db883df09dc74f41e98652359a0cbc1971b6507860cb8db906220c3c6b692dd03c234a46c0815b199e0cfc20f8d7683c304146ee8de31a66002c0af8d071b0211942118d72832f065c4b481e11bc6099c55c41e192be25a42c8835903de1cec183943b06a5065e0cb831f0e5a065e96e835903de07843e8896d15720d6439d81ef12de0d542d483510b220d4c33a8579020a3774a9887350a6a07840f484151b0235f4694842f021e149c0cb84bb1ade06d41ca8d8d1a0e0a6415e951715b1105629a853706b21cec0f7896f06aa105418d89712a6214d47168e211c5212ec58d497186b21cec0f7896f06aa25b455c81e12a2d25be1ac81ef03c20c1c0b6496d92da257e1ac895e92db0d6439d81ef04620d5418389698e5a0c7e6c7831f1add18b6022812e860f0d648ea862d1ad20c1c6b74965900e20946804927924e14242818a9892bf257c4b28d390636)))) (q (q (ReplayFast.packedGroup 6 0x44b2487d25d215e1bce379890e8cab195477a50818b7e42046354b13a1022c4a6b6c3cf1ad93e667cc81991fc10c161c3950f06093c9e14a8f26a1674c1494f8710a107010484150b185320642857c6d31a6a0ffc80b94ff2001428602f9448a12f470480a509391c6477a848c5970801423651f80cb14a141e683c912504c64042837c55f0c452b2e83790f694eb067c8d6494b92962b2c2df8a74a11707ccb1f90d90d724372844c7f105cd421e7b780371f7142167bc9013056e439a841c03b1e9942062de85b9162941be8398263200d0b96a4d805d293203541724f27849e15e20edc1db036d05162b3814480cb541403241058c360412476c3b311d92a1e09d95d48fcb07743f24017802a005a3f1c0150fc51a8e10186a294fb3c9c53e42cb85962a1a793c3ad1e4d35ce16c8d72917b524445e506b8eae4c42834c03b27e917a600a85e88f9300543e44b03960636ba65dc74f197541960fd92508887063422149ad87a226b249ac75f13211b7600a893483131b740c446118c22181c82dc0150af114c611885308c9b1d3c32650598e9e4c3a11cc3b304711f3e15d87ce85eb088c17a5053a446093ca014e719ce2438a828ca8516e9413e07181f4a097401c87c82bb1edd40ee7dc9007062a430231ac0150c693ffe87d9007065a3ee2369d0fb2182401c3698fb8928300444a04ffd9ffa3ffc1d883b71535408e1948313204540e632d86630d4d0d4eafa874b18dd0d461a983510ed138a600a885b125d0d3e714821f069d37ee6fd85caa04357e45594fff97ce0ef45584ffd959231a41d78c0c9fef31641de8aac9feb4ac427f48ad86a222b27f8c29b058d2c2e08b81f49607114412f8d62928b25146514aff91f62c0ca908b1515fe2c2c58b93ef15dd2c3609e94190e7a3bd2581cb03166a2be459993ef161906969ef81a48e8f1d1c34186c29fcb3c3c21290fa94e72be459a83bd14e522ce4598bd4826304c4b884e1f8e36133a31ac6351c3d3f7604882a6863f137418f4fdb8ae25aba7e8c11512ed3f361d88ae081f703ec07a81f48d5b1ab419f4a7b96ae29ec5a546f3823e1bca543ca872b762dda10ac3ab04293f1e3ad870c934740144d1907095072a0c5b84faf86d63e045ba4f9d9d060dda59fcb5d16d61dbc59f42579342095a7cdcfa304c63ec27cad0051a6a437a7c9d0f31a6a403a7c8c1f907b93e3e1d58b629f1b224c9f64f8186ce0db45fe4a85950a0edc5ce4e61873a398253dc3b714f53cae2b98b949dcf1ccc3864a8395062e5a543c3b1075e2a1a133c2671e560994845426784e2099c7734dc78e62371a4c0c3cf13013bae08a84b499bb061c44849f189aa27c2665c45119ba099412f8cca96c33bac5ba836116c133762288cdd04c235aa7b4d56d2e3d3d9e26a84d911022b62298c4510a613d965c484dd17093d767338f5c9ebf2d4c2b98b4a9ebb55b4a3b840c98533d748bd43a798520e9c5564f5d9e4609a48444f5ba13e109c7774f59802a06f40df804511693d5e25384f893d7079c4f54f55a8ce29c27a8d6872d113d3e1658a91076a2a7a7a5c3a715213c9e1cd83b3151d3bde77b91249e0310a478041e983d2518278ec4d524d22c9a78ad33709693bde784842122053bd64b6901d0af13bce86690d121ae42f4869879d20053bc67be8ee5a02e0ab48564ee39ebe3d32583c3cd03e923ee58388fa9dbf3dbc80382ad213d3b2602487cc9d2329dc536836314dd37d66fa88aa926300c44984ab58eca00ac085816c95573a445558aa707522ad275ec5ef067d3aee86590030572436a75cd0df084a3bf247bc3cd070e23da75bcd0d1bca0aec6b1438d879e051c35881f5071a0cfa758d58d2ad5266e1e781471336488a27ac1e309a613d425a48fb91f62ff41b6970296132c2458b836316713ab62138f0c9d3f439c77e842721bd279e4f396592ca6106cb3742af9b4237941578d6295570e6c1da8aaa9d230ecc1df83a718613a1e3ad87089cff3de47b784191ee139e67db832d21d539c689082b9201d39b676690090836401a72ad0132012106480342ab9b420aac6b142cb875a0ee41dd8ab48563511416582b705623fea726c2a929a23932728d0cb1ed60adc801488d911a40147b682bb21d124367e0890d1f7539366d094471a1938f62bf857b21f138de01f8fa29c6b5c945fe4e2d8b0e3b92714c6ab06a5389e355935e9c2705747094e2583d618141734e21a852483270ac2071c29387e2f985789c27057c13e4e039bba09f26fec091054937ee96d94769beb01240b74cbb8ea21d1c65d48a9816602a44544df38b121634b2790649bdf1644349c8930d2537a604584809bc7382c6c9841b1d9137762d488548faf3af43eb8f929baf169c80e4dc78be622e26e0c75b2a7d2abe2848aae88134b942044db98bc6188a47bc1f502262752332c75b0cc91a662ca88f70d3136de30d860b0d5536ce449942c9b5b488c9fc4d978cee4ab26c7c1df03e203f26c6c55b10a9361eb8492149b0b3e6c35d8f9c9b03002c2094d7d8042038a6bdc9a104a5081610281b89aef0d1c19f4d73aa0a07746b940f981f203cc0fa4d73ab42159442a4d6f8b0235126b6c6ab067d319e00c8c669987330c75d84271f2935a62b392ac9acf104c7974d5388ba084a69ec53104b1330e7c68f9108423ae2469d24d11a5) (ReplayFast.packedGroup 6 0xdbe1b781ba9bd32ddc2b98b968a6f0e2429b4db9a1d643a437590e499973de42138eb298b702146f4401d803a21ca511ca0d2a4228424ffd60d2c5627fa477d4d31d7a357a440ca1b0ae6288a33dd1590cf63c6a308cb910df616ac30845ed8bda2c5c1d68afc8ec30234acc460d95ae2c945878b1f11de283a2f6c3bb076a2bba065cb0f01962c7a00ed22b00390be601a80411da1095e2f880950bda1ab209ac257026a5214306888127f23cba12bc1352d8a5214306823108a2492412b8135290a183444081e9164d095e3b0820f05f2095a440d7292831183609a94852cee47a447d81350c1a45a478f842722ad1836306915908523c6a306c423084a3c8209ac48d0269178633b84ae826b316c2d496ff02e2080cb3b91a702de00540d292172686096431d9355026a157c2c88593020e488c9af93f90e521cc444085e1208e18347ed89b89103316c2d4816f2dfe05c4101921704b24d0c0d291a7026a164c4404135a60e0a4c665813500920b326b3c59325b5332e00a8f27260d316eb3b8ccb0b26316c32588fa98b7316c86a4ccb98b659dc86a88fb16c259aa62dc0232e4d26e64dc917696c312141f24ad9ad820b324e9c63b1179192e96d89d28bc32734593836b06ce316a0d2c5e10c9607a40d2877315aa2b7c74a9249234e083c4d88ad915a2136c1b190d49667458435c9164962b2d8479f489b8b7a2e62440cefb219a109486a45e18bc2220422c82b291031784359c65f0b9917860d287732492469c10789b1233e069410781710272469c0b795130bc2226cb38864b08525952325c3f1034914de2f786e684af14c412b43e5a16e3b6a1d3cb0b060106966658ad707ca544c8d38ccb249222040d285370c96332c1d3813b1bea1654a1d860b069d0e9e3258ccb1bea00540d283e50a6e544c665816f24921bfc37d859523aa0e4c3058655164e43548718e9107660e9a32ac13d0d5a195439c96dd23c506961f285370c96544c66581a509220ce4955906f2d321d9c09d813d0d662c9c6dc84130b2e3cba0d2c3e50a6e192ca8991a7199605bc08f9249034a474460988fb164e1a548158af2834b313c0d28cdb0b2a5364348866f25262c9c87144eda2762ff20d2cc4f166629dc5098b151672027428481a509d90f9610683e51acd3c7602687cc9acf59dc29b820d02e204e4935864b19963c7422c96991acd453656d857315a914de665853721562b5a29bc015199614dc4468ad69beb422c5914537a34e05bc29b8089041637d2495cadb15be2b544958ad0910347446098880a137116c1594f75819223b27b3c13d1d06407412c49e788263c649ce49098b4e1202325c5cd0cbe192a440cb2711f64352325c5cd235a469c6658649260e192c44091df15b62b7c7b390a52242403c8d78f74910346b48d393070c9622048e8849102de332c066914d23d21694209845b164e59aa325c64b235a1924665890913ce477c56f8ad515a20d8c86d90031ed6426c8d7c5d90f9d24264848adb15be2b545688ad906c6136486a490991f624224f3d1ad199604f49348dd70406172c2c98ced13ce59ac56d84dd15bd46b62e6865f02de469c24885370c9616dc66591ad23a246bc593945915be2b5456c8a690d3e05f60be8acea35f22047418485291146b60b791a7092214dc32585b71996467c56d8adf15aa585456845378442012404494d30eca14da325c20d0c95469e0ee92bc9417282c50951a58b4e3602665c1e9199605bc2e69047004616a4b7f92e302e20774101914d0cb6198c8d2888d171a488c358921511020cfc9138389260d46962e6816f004616a4b7f817103ba080c8a6820d25c6411c7b2919f91f6263a8a6c491019a019498393429f5f3e047d78b4aa277472c89d914d21d546761868bfca323224c34b5047a32243527e8cfd103e93e1e3a185789ec71aac1aa4edbab02103473385af06a923e632288f899db12440668cec9d5f3b6c210904691f30384174426591f23abc13882651ec53e0e808826b1e113d867868ecd05763aca75ad337287923e67c18eb504d23d82347c38703211a2634785530d1117e62fc874911f1347668e8f86a3330c8c80751919e0e09ac80745b1a7f248543c184cb099a16c482651898bf2193a8b5c62b26310e5608b8394a29b0c8c802502ba0564534194916aa3032c2c181513ba396432a7fbcbdd073e30323edc7db1fee2f92837c56d20dd40fe8cc8d3520ad30aea2d8b32980f30ac1d28c688b6b18ec00a86090dba1aac12785b4921f40fc8ce8317227513ae54d8c0717ce13ac60641db83c6076a369c6d3121e1bcc69a8e368dc7061c371517f864e555a899ca412177422c5fe5081a1763e8a585c11316150856576821515f140b6a86838705852c4e8408b129fab3f5481683152265188e2ca85e30df6188a8bdcaef0ae62be28aec2e529193f464e88fd0a2b757fc33a8b07822e044c58382fe948329048018fb5065a43728aad32d2249454e7da90dd063242f285fc327217d09062cf8240a17f0c5485f5147864634d289ed0031f6a0c5485e5137ab8e224a849c2a9212544c65fc80cb17c9421e843803f00763d1210acafd042a29aa520ca411f460c8c7e250bb8656405a77acef5202542e6131907e9cf339e480250b5877e0ecc5f549819302088cab550af865a52da77acfc1065a)) (q (ReplayFast.packedGroup 6 0x191c36f496b93ee27ec1b8896a93f70dd44fbc2910c42260e0988e9e92d7124c2a192828a3f147c0608209058625ac2f48fdc917322e4a0c42e185c2260c17149f59bae49ba494c92905fd25f6046880f80c6038a326c58f12f90296425864d110602945e845778df61bfc4af45438f06124c810844d04a514fe29f880f0d4229b20e3c577140e150c0e381fb140a27d44fd8a0327de4f4c4fe939713ed150e2a18a65142a280a532d2a914a928565028c1f13e9281e81f8bfc8aef28545338a0714ca307c8144215842a15da81fca09146e307c81f4215a72e085281fc9f9205228d281bc2bf05c140ae16d887e874b0e941d19624a05307ec2a14d7da42e1f346be812ea04b49dc17350238412147ca114fdd837a4a847ee502189263fe622687108dbf179c11085b31d2e1b7c6b64ff7862242fc8004fed8dfe44dc34b4fdba7f2485474b4fcd85020dcc74b4fcb8d563e82776cbe52a422fe21a4c9a10692413a733d305216e1f24b6482e09c8b0794628c1dd036d293e6398a4f18a2256c64d4b39857e480a584d011224a09bc7844b07a5261cf4722485990da4d821c5c3cf081a3d7442c8e67081e159c031838a94ef4a34a1648b3abc24082134cb39077a29da12acb091dda0c4c5838fed04d24092098c8b3297215c40984253aada094c12a8061090122ce2b888b32971322e2dc8c8a997732ec3a58755197d235606d88d49f5f178c323833e80531cac014417b8e5205ea7d0d6bf06ed2c267698eed16113d5631593509e6306c40b5418983120bf20d8c1b1035607d2794c58b0d0e08ba627ca3317ca2e945fd81fd189d187600a861d0f3e1c2a33ed41d0d3619f4a25438b83ea0e2c8c04a5794ae1a0c62b8ca714aa256c63c4a0195822ab4500895b156d3c5e1ae858b0b02468252bcc59195231ec4ad8a569ddb0c3c1948f1704de452a770c67725613b3e7949179084e462a61dcbff0a062fda5d8cbb118b20e6461d4e1597f22a54284862117fd301e70a8c0707620e646204ac99592591a765cf55163d3a461018b609cb748541bb4e45827a133c608c729182138567fb8be6989f18ac84c4211889a084260fc5bb0c99304639887390d592bee57d943c96c306fc950810695f754a4913457795f62be45048ae30c5615da584cee120c609a47fc4b079dc20c4c7674ac9a636193a554c6210d290e9656483a515512b66811905f061e4522561c7310e721cf43564945960e0c0218fc31f12892a8e6228e35207d23e647c87830e211f1e5618ac115462a2c50087c714e1236e2d58578849b093446d49319f5e5cc246dc13b0d464ad2055c0ab11b50a167989683232a10848d0426581ba216a09ac8bb09fd02ee05d8135050a59dc1324897a6ea40dc5fe413595b2185409a8ad905be02ec44b893095b304d405d8ecb0506385475e8e9e912f0a1444b42f595b20bd41b4835b183d2bfe8148c6e95b30bd4608835f18ad2ac63ad934495070f9447d4135826a185456c496dacee23ea328d48523d104d605d82852cee04d4132c61912d904d624680bb050a069426a967709220054b4281350c26182457b8b151d962ac45b08651161104d605d96772d0a0a1457f948523d22c541328134924b24945414b61989e2c52558cb1514160274748492b8d7a1afc7d04925924a31a41df8ab0924b0ed41d98ac884cf07fc4924135892204d47488a0b12562c2426a83bf013a1942132ceed04ca0af41334aff88c22b6605d82852cee25b6a4291e911f624c605d9684912f52148f488fa8ca33a44505968b112e24940e6865082fb3f2c72d85788177197c0be88cd04fa02ea229c4e121a90bd65fe8be506c62f32178c13d12d9072e14892428177197c09a84d502fa59dc32d866305e20b3402491f7091a117c24282f503960b34ab082c51c8a008c19e8def01760a440838fdb25b22bfa05dc2cd0132008c56c8453227602ea17ad217254d0bc632f956102fa196c4d9920d05ea0bc42d2873b15b10bc6ab0932505e22b6217ac9b3241a197cab0817d12624b6409d82cd058a2d84a7b806b017e0bd2498d67711f624c476dc8fb2cb524c632f813509aa59dc2d384c702d2083c01187b28e2b43d4784841b220505f6b3b865f0b6e12440be802304fa04d419e84d527da1c54ac08f268e2b1a6c47d90bd21b6400c86e831717fa2b3c5758aef14120ae476d417d82fa4b14a6689b318263c9c0b7417dacee197c248817d0e2a008c13e813511f605340ac83cf12622234b98471582de05f438a967704fa23ea38ad5810e2a083c2704f3f8eea42aa797cb71172a0d8c5af4c21841e1c52534cefd21be106c870469d8f3e1c220bed6770cbe16dc248802304fa04d426a8c21029a056479783cf23d224c4446869d15aa2b7c0be8a689e5f12446d78931131e12344954c21984227048014c218cbe09f409a802320063ed486696bb21a6596c25f84852ddd065e00581f5032e036c0154a1f943e0d6c1b48c209e4f12342704ceb8eb633aa57bc6ab23d114f6aad860081772bbc57e8a6b0a7a2bda055c0bb01561d9495a498d811a2632790c01329e102f605e80ad0ec93c7e0a689319146500233dc10f12d115be35d857d1261158633d85610add3c6e375801c9db707f4b094ceb802a33aa768c8af247913c626084f0966b2c441d88b349d7b17b45678fcd15a9) (q (ReplayFast.packedGroup 6 0x12da347c3cf13622c2c347487f8d7e546a40fc81f10fd2a1654283b507662b3269dc57d1a752d1e785841f2209207e6e8881f083e375a43fc87f1ae62d1c82b4d739ae60c5c7898421227d1a3e048868e8dc351fc94f82a50dc213da40fc81f1e81375e82491ab062e45026e8c41d085235cc78883171e692d1e18b9144838b2cec5a381c516a5371e2dc8c0293f716fc2de89fa985715cc6154d739d5e10a420e8ed69a771ae4342430583ea2c2c18243a7988a33721cac3a72b420e5266ed1b323723f8c43d905685cb01e4a4c92bb05ca26b42b28dfc8317062c66e4d0788b20b32670d34908b64d8a631d24f068e5b821a4c0150ed20d241ab4aaf955e318a46ec8dd200e160487b4b65acba404a469ce8311a50aae1558db496bb0c3c7d9424384864a0a592cbe5113a2fe258ed0b51e9d27567db90bf2009081610289d491b7178c46d4a1d96ba2e245c58b4f27de2d92067c0c7019e2872493c927141d258e04280e2924f29c45918b251a762c7212acee912c63b4c12a8927033e2a7a56fcad315c22b449f78ade99972daca908b8498ff14a4296852f18fd317e62f8af6998b116465dc61901413196298825a966b2cd457c49f593ea2f9a62fcc1f1c4d317616c8ce496cf117422684f8860b024418246e3802a4222013c0270dc50eee1dd8b66887f02b421f4c4f9c9a3ada626c1e51ae5298e1118a62987708846834c3991763fd2618c7391b8d13d639884f496db53445b64c1f844633124cbc049132d25fe2c8897e927324e459b4b33a0a65602586d0952d152b0e54a8be507663bb2553cc3b17f1050e0a1824b118124d69c48935046d2996532900695474cdc36c937b08e129d6520869b203129ce014871894db0b9c68a81e5255d22865e08c39195622846534a65a1be0adc7b74a57967a15cc5a04017ad3241bc00b45f98bf22fda51dc8b503790e861dc8a7d07422a9a1ddc3ad07420eec618439586020e5417f4a158bce57049c44a0798ae15cc65148f791ee41fa08bc30105fe045c9514135898204d2502ca7d17aa3d2c5a5493f8eba144c49f4a03ab124602317c6f30c5e2902083c1070d3604ec4b949fd862640024fdccb90ae631aa4fbc729158527d60ff8a2e93c72ccc8af49d7a2e2459c35c916c86cb0db41b28a3a93772c2c17e479b93761e6cad78faa84ab095476948b391662ff24ddcfd713ae40ca4c1ceb5244d260623180a091a3017446842538f061c44129496b88b2028247bcfb1065a3faa43fd1a91e7520ce122902a906321fc12d41c78222278a050c0a12abe071a3ebcfcb06ed015e670805722ed071e05081c7106517ae2a3876689d717ac240435d9e2e0d74822857d2081130e26184c11fa1071e0508167038d08a680888bf21e908161e682fc838f028485086210d2a02840e3924500f2056c07b80f500ea058402f82a9089a121ca328a210ace08a410286f304d1081693a82ff2e0e26020e3c0a10c420d640e3815b029e0584230845d089a120c6a980e715521534a3294730e52159c26784eb02360812275c5f505520b0c3798c4f052204c47ca4269988a51a2114c3cd012e26ec41542059e2a0c0a0e3c0a10c420aa422e849308c211f40ad814f02c21a541028941038e07d41148aa3205a1bca114c0a100be390c93a96c304d1081631080a102b61a540b0849308fa11842fa835904ea0dcc1ba82e70ece313c16186f311ee25ec0e3cdbd1ba6108c6f0411d8d0e08a2052d109189a3c3a050c0a50c420282072cccb1edd02960e3848f0566057c0a981c708c2082c1598b371b1e51e40058dd10c421174226840f0a7e081425f8d1909f2350499692910b72326a050c0150b1e32bc2db81c701ca0aa42fa83590b9a27142e2960508ba1184b8382c3091e11346c7952328f2520caae936106e64be43b380d112be0a9c1c49337014213540af804f0de621b45fe811d18ca12542758e15014a14ea050c58f0b8a169c2b389f5063e20c43eb89b901421dec3d6837f285a3172050c9e114ea02824a5c2151d2d1d862d3926e8a8759ac2a184252951150e77f841f21d9147e7d18d351f710e2eab58f5c838f071c2e68621038e0e2c943858f0bea0d644e285c52c0a159c2d392f908c2120c28f82c31296083c1b985430a8e057c6278de305fe0c043b088f692974a1c2db8359052204c44a58a572d71252e8be918308363cb21c5c1c7071617322a1d66b0fb63ae21c5c1c72aba11840e382c309261134307862108ba09dc941858f002a1714b0287670b4e169497c848103e202348e7833f054e4ce41c487150716057c2518de32bf90e2e586831f2cd5071e2a181c7250e17d44a58b371d3e0acc31084df0a8e15241ac837702a60e2c23e8c4f0fb625cc5d8494b966e150c7e64215a60a08522a1c1c70c42150c073894a8a870a442a1494ba50e04c415986c109be1f2678c80dd01c2103a17dc7c905f640da0e3c45d038e5b0c3dec15f05651b7e12286a2838f071c2a1c461058514fe62f912484d3128c4a587bc842b399c85b855b2aed071e74f85f5058218844b589830c3e1b7c2a192a508ba29cc1599205042a09a41b8821519760d640e3815f03fe128c29f8a788a870dc42a146df8bce00543b38b370dbe0ddc74f83cf02761aac1ab813107123eba4c1c96b0c3e188414083750dbf2cdc3b389830bce) (ReplayFast.packedGroup 6 0x3ce4e483a68163029c10580b108b6135c02680f301fa116c06a84aa81e7029c058845b090e135c017820b294a156ca60804d1e3a33045a79193103d02c605380b101e6341a058c0b926c1029e07c84910b9a02c40a780fb02b603d407b80a701f200bc105848b06e2005494392f12732062c395869513760b9444a8b8f2e0e0712245c0f9014e02c407b814f01f600540c5889502b603d4017849106ee226c4538f651702122c8cd8c971d05229e82b9187159a3f8a44ac88d1a020ac2448d2a70a8502c624880f90b9a02c23d9c5ab082502c601782b2814f03e424885cd014e124405080f72bd603d4105814f03ea056c15480f9005e0b1c04888911616045405889fb0e4e37fc66e848f1c6902c60538491014203dcaf580f50416053c0fa82c70122224408a80f9005e396c9229650814f00bc10587b301e6029c0588ec91206521c947856b1b02150a3d9c49111e9135e105802f2d2103e607c845b005e03e410580f31d9201e40b594870272330c2a140f989ae082c03c8ff3005e573ca3c8ce129aa03e4a5244d7890e00bc03c820b26c63fcc0698df30a8503e66c68280805f00bc07c88a90172121c24784e109ae04f424885cd04161ecc45383cf1da60f949118d2d043e0e0408d8895112207a2453c02f01f222a405c8487091e138426b87b30922173445394992079229e07c88a9092217340f444d7827a082c1e88ff301aa00544538c97070245741498891022a134c39487310e72135cb8347b3891e138409e88a901f22b0c07a87b306660f3c7b48919114e0e023d9c0f9005e22a4b72848f017213549d288fb0f652b0e0178ac301725472561c0f9005e02e424784910b9a341c9d286a79d9614fa2acc0910d4e17bc2ac49fba5021a524d6c0812389266658989fb185522a6017849112d600bc05c82cc81f322a406a81f103d607940178079041612444cc8169091e1384143827d01f216a4911926f021e3d0c166499991521244079802f11ff341c47ac0a1059922a6a9b802e8e4f5a0459744ab80a247e48ef855d2b41045e10588a71dd500be017807909221734247802f02ce01e408b84ab0796526c39344ab890e12aa393c49111363b4c58a90d8895700bc03c811709c205440b3872701f603d42554727a07a2b5a08bc487022d18be03c88f5114d045e01780f702a2313c07d84e101ea059c03c8491022e12ae10f90b70316229c17283819fde488a08bc167207a045a0fdc459111903e6701828681672904579402f805e124405985cd03d202cc248848f090e045a017c48f005e03e424880b30b9a0dc41ac845b090e07ec3c1893883f712449528117963e2c645918a71164207ec1c040f981f20d6426a848f022d03e60598377005e054c0af809908b601f407c84910b9a03cc105848f08c2121c27084ab1a7242aa255d56b072b42dc59b40b3816609f41188451005e03ccae5820b1d9222a2059c48f005e03cc1058373092202cc7ec894527da057c1ba835909aa045c3798ac2816702cc143411799962dac54083af169d02ce247815305020dd408b8245135a00bc22d820b04621144451821f0166117c2308487005642dc08c8b29278e29ec3604117805e3f3422d8b36805f123c08b8491005e1734a91820b01fa05a406b80d5072a56842b2855d2326529459b4395822e124401785cd03d20ac456b4117892200bc2e6820b01fa035408b95a10aca0d6406b91931272082c07e80d701aa045cad085652326124401785cd01a60344a8392a50ada157434b87c311c60884a3c845723f21e2400984b516524b447658ef6822f124401785cd0562045c1ac802f15ae24e44cc92a4822f13840af802f2a46124422b845923be226c75a8ef5169d00be10580fd01aa124401795a10aca15742e28287041603f401780d52b421594248855d0b8a0dcc6268280805f123c017820b01fa034c27080d701aa51e46c7828704fa4a9c6ee922315f634b2017c37506e6057c1ac820b09c203f406b80d501a6548c6c784911be60ac40178eb708b2013c3938b371ae612ac4e2811711fd00be1ac83751be60dcc0af802f1fb227149f6862f1ae6493499783949ae73ba46f18d728c5f4fb422b85930e1e47e453d80130c5e35ca017c35906ea13546f9837302be0a0459b823104b6115c733855b0ace1c3c8fc8a7b002600bc3179521169537ce9538fcc82e737cc0b94ee994f61bcc7744eed843e01a40154ee9a5be281276bcaef259a2be2769d58109c12da62ad937c96bf0d8c5b4402f96be2dc45ca802f1d732e4c2dc8b949d6f1a542488595090e3fb20e2cbfd038a2b3a69cc091070e34e48c04eb588b2121c7334eaf93ee134a733c5990d2a47e434b93c7001e159c339961a9c9b3f042138ec494f70b2c53d4adf95be2b3a721c543295e0aca054c0a901661d926b9cd7317f9375e75c90e29ba3512459b4c2386b60da46114bd185a22f426b9cb532a562d2a661d4af0f923f325b1c5cd21752c769578b62942b285411b4a7b963a29ea5b1c5cd11f62d8c7ea8fd30742226a5b1c5cd188a28148a84acd864e281244dd4070e26226a156d46321b5009676a8025055a330a142c5611daa0c8c1424a7f86b224e21d1cb63074629fa393c01510b1188e140821f10b10ece1d98a9a896f046425b44f38e621c9c31143a18742281225bc09309e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4191826d09da155c99d49cb8b1600cc191826b045926be0178b2c92eb097c691495984f224de02e8822924f017403d491182b2244248cc02f02563c82488c02f1e3d240e8bf88f9a422048a477c19b0915024e0498ac491cf239c1de83b715dd239e53583b114dd1ece35687b291530ddc69692272ad5229e73c89cb210122861d3820490df164442c92fc90db1a5c0e086731c3d0cde9988336878f1ca41e348598e021bf44498f868d871d4c36142df92622d345fe8a1716960b7c4ba47ff808603dc3e8428b969e28cc5d28bf717f60a2c5ec47e38906552a343c7ff07fd17e61f28d2c891700e4a6e848a8b2f00e40198eb289db162c19186870459110ea6293c51ab90ba63b192f685bf285c0378ace84ab0ba4226802f0c26165c27688591aa6124c38880e10c3611741e882df08c216542c7855f0ab6095426484432b0608340fa444386ea19141b888f904a65c2a12acd5304aa110c370930484ab03842fa825506e208344a2425584aa1f8c3798bff17f628cc2fc8a9484ab485c0ad837106ea096412a892715ad1f1e15884a315010ba601784ed05be1184309858f05d221641b8837508ba1f1c393915490b30ba430d859505be118453d845d1f6e128c8759005065a2a52174c4ed02b60ba227ec4d1099a1ca439884fd12ed20e6022816c89db165427685950b1e422a35fd0310d7e1af483142df805e0ba416f845d08c2056c0df456381ce124a174c5970b1e0aca16fc5950b1e0b7c8458b8885bf16542c7861310b20b7c230845d275a0ba484588a085d32164230845d10da4eb42b181e11072006402c805d08e20ba43958cfa90db163c32b48598c36184c2ca858f0ac6156c2fa844d0cae422c52a8cab18ae329c45881fd076a5a3c3fa895b0c4a18ac4358c791782462438880e118ce1c9c4d794e69073052435147e3971e2d3a32bc2870349088e0df82231501181e3ad85910df6181c32b8b911f0d1a4e2c8833f115e1a4a39bd24d28fe50921f5d2832911035e39680d684ef09dc1f5434386861b3611892828c5f371c19b41278cd6040409345cfac76173a08ec58b023902e6af980b88c47433445f90028b3f43ec45f90168ad71cac77340eba3ea03aa29bc491141d148600c801100f700bc03d44d789ae056c15944d782b643cc80788bf2cda256489190f3201e34d419490e2895701cc924448f891a0c7a245c0392269019616c8064877f08843b282a505460afc4b943b38a4606fa1d3c013003601ea071c05901c50e8e2de8cbe871755b41c54339a1f63c3c213912c860f148c38742e59d5a43e214fc2a3053e17bca5942af8c5621ba142cb870b722e2211fd1d3254225ba111c2231e8e3e62111cfd71f12066c8c2420b8e3e55c20fdc46708ca1c3a0e2c3b317cd062e5428c6f077e2aca09bcf2b16e9045e5a3841d1e0103f61c896990f1103ee22f870e81eb29f41d083a31409035e8c0835681a71bbc4f4912e81a3449c3769128816f1cd429b833e816b39347dc40a99f1e2dda03ac5830af644b2038c59f047d00be248802f00e2034403a80b50152056c0ae80fb1ba61b3434a85212e4d02d603a8071079a0f3c068941d0796124405a815b02ba173447d8e0f1be2386c5fe83171ad502d60388d8f00ea00bc068812b00e21cdc39783cb016a06d438583c91d7a36d203ac02f016e01d2068c07103ce20e401740a9805e02dc6c78071805e02dc248807100ea173203cc3230a6501d6017807927d6034406994791c5101c601780b7015201c4017820b01ea01d43c58f5880eb02a4038820b005e01d43f140a9815200bc07e812d0256035ca52856310b1035e06b802f01fa04ac096893710b1035e01780fd025604b408b802f27d6216406b856b2325045e09b8117005e03f4095812d10b2087c11192a5103e239a09bc02f01fa04ac0968622822f00bc07e812b025a057c24393eb10da188c10f8a21207a0a1447340fd999e00ba05cc72b0e661c22054c0b7005d029e2c396611c7100be017820b0922029c1e781ed08a202a407e811700f203dc1838c4f017205b46d78b032a062b4419a8daa817302e408bc02f014e02a46e983cd0e821cbc39e8d8f11de118424782af1ec903f605480a7092203f403c80f71bc2313c44d40fd805e029c6e98cd30852378207cc45104620a02054c49101f202a403c85cc81f72da493240f9805e029c6e980a900f203e4366848f2e4d03e605480b980f2396405340a9814e02e46c740a7892202a403c85cd014d03ce59f8ad68163438486f841721c5029e05480f500ea029c017820b016204f407940b18152491405480f500ea029c017820b016204ec079c7cd02d902c605480f500ea082c3e680a7015203d4058802f041605b403c849101e6456c24880f303c61a544888b1c81e729045b140b1815203d403c802f014e0ce410580b1027a20ac7b394192e6e05b4086903d0d5218bc25a40b1855202a407a807900ea029c017820b09221f340b68137027602c48fc848f0ab6157c2cc904d1a520c0481e972701e502c601796508153029c01780f9034a082c0b880b12b9602a207cc0b90163029c0179694814f00bc10580a7016252842c9845b294a5a42058c0a701f200bc1058491016203dc07a815b029e10040fa8487091e157c2b18599246e045c0c581fb23025cdc079959d1399) (ReplayFast.packedGroup 6 0x58400a8121008609042cc83d10036315a120c12104ba4a94750802f074e590449c4121879e41e4b4d819d059e3b8c01b83e71596237495c87fd100a1ec43c8877d024604843ea83271fee001c07f90851fd619d4180833304810f9e952825d207a05840178015008e16641d383d1917a24ec39c872b0cea0f9c7d043cfa54a40f40ad8f9b1f810f36a7984ea879753cc22782c8878303fc2cd437b8e5a18fa15ed3db06ed0a3e15e91fc80070dec18785870de217641e087e90fd61eec3d5828f000608ba1e4ce9119810e3e4dc838f083e105c791438fa2ea1094792431780fa338217dc2fb062e2f241db8bd2862f0ef41d78c1885f72a8454683b115490bce14882fa855716fc24c41f18072161c22141ed85220e3c0f282f283cf01cc03b89bc83bf161c2c0912a836f0cec3d5885d06421aec375868881f31aec7e240a7a94a157ca58407d836e37ac03e94a301f2029c6d781b71bd6538422882310e7a0f2c15540f9836e37ac03e93f30c8600446278d0d01f201f41e681df03ce0f44a6d950d1c0506de0f88dcf29ae11440f681b71ba6029c6d782310e7a0f2c0b382ab85023e820f8c4511ac607b46f0826301f234bc19694ac83db358c07c8d2f065a162c0f641b79ac603e4697832d0b1606dc6f081ed83da27943c78dcf29ae253c6d541ed80fa52841e441b79ac603e4697832d007a114413188450f561e3c42e8dcf1d52535c6d540f9836e03e46f541b7a98201f207ccd6301f2313c0db8de11a1a029c6d7944f1b560c5c335815f1ba61ae44aa40a7814e37840db835900fa07b40ef94a102d106dea6a807c814f0f341e781b71b56532c0db8dab289e029c69741b780fa06dca608deb0d7646720dbcd2f26ce029ca51807c814f32746f540a3805e124a03ec1b71b7a0f340ef81e707a236d46d094f31b9201f49c494d30542379468685d10b0a0af470782bd079a0f2c0f88d630916029c1db8f8e80fb0f441e694f31b9236f4154807d01f2343401d80810556064c051877b0f5a36f40f88df2855701f407c82ab19760b32155cdb500fa11446d7944f1bee36aa03ec2ab19760fdc03e42ab85520aac6b5807c85570f441e694f31b9236f403e8d631606163424541b789ce0a240ef81e700fa0aac04c81b70586380a273cdf1051236f407c81f1055636d46b190831a1a37941fd87ad0ef6139c22e8dd89be3386c07c81f10bea0a248ef8dbd1ac637c46864e1b8bea0a240ef81e7058a01f485580991c1f06dc701ca811ad735ac6974dff80e601dc0154df387f6358a6f8c58d007644d43d6880307d928b60178a2c9bc712fca8a4db98eae3e426d1c9f71c3d363e9f387d69b1b198c32d8dee9b0311ac242954a8d1b1bb42c1868c9ae72cb402b4d6b833236d24c9c74f13251a7667585c310b21a72493c047124d355e00d801300f534e6190826b29551e3e3d6803d065a1e3a4cbc0f9132d069e2c381a6922303e44884d298b0a48ca1d0c2a907412a8e3108aa299d7197c675442f81f210ba383c75d0e0d2b0e39c8ac298bb018462e49958092030c0d780f91329095e110825689e313c46cb4d078b3246422dac6130b692a8e28b8aa28c3b187438746118eb6184234ec0150d39340628e96b699f70f9474147078db21c1a670c98d054528ee00a82031475045e08b966699bb0cf497e4cd385420a94712898c999f01348fb481faa8e207a621d5e729a21d7458b8c4324de1d0c36d8d14962f53449c486db0e8649ba4ccc99921b129e64738b1715fa0ebc53c4ccba3b60a1a661d01b0af2092c18040d581aa1b8a2d7c4cf099a16bc2084917a93a245a64bc4e102d91f5601b87d5033200240904c79857622fa0d3c0811c72069c2eb82bb0916141c0534c57808e01ea494cc6700f5062692689290f9606224edcedf16ca10644ed4c4d84fe14c4aba4c2b91162d9435c8ef098233eb482e47c7837e1f1a570c32d0a6527ae87a85332021254e0f281dd037124269118c1f2b011d060df8a808c97163c325472f81a22b822a6d5bd1212171227ec3e12b860f8a07dc61501f5034e015800b0e3638c427e40d19b72034c0684455899e396c39492f081f3026422d84551b7a03e40f88d631bd6254c6d541f18792056c58140f981f215340f88dae8a9b03e41e783cb11f507c61e791d508a208c439e83cb1f4103e639e81f102be374c07c94bf263a4a4c24740f983e2056c07c41f188a208c413f8da308be077c397815d0a9a374c017844f13d607c4a4f849329765cdc24741f182ba1d040f8873d13d61204a4f92932dbd2fae8088f770576449a5ead6e1026214640df4b9197fa2f4c1b18bea971f092c57b4b8982022d8e0ce803f1c7d15de2ca86070aed2d1e2c796990b890eee46984b2876b357c6fe81b687370eec1da8beb16ae0e6c5f043b58dd2355c1d483b517a92cfe1d38300958f060c56340bd802a02f258ed23316170204a6348ff818223fa57dc0150b8e22aa577c02f234e0234071467d830619f41c744b5894e12d2566d54914812b0e394834704090bce9ec82f28d1719a434544998ea60db4ab343f38ea2137403783f2886f48d43d6877b0f4a201c01c85d7010210dc99d80a309c61262265cc1109952ace0ee81eb02d929f62cc804a94df2da42084a05828e252a4fdc19d024527a62e692db0175166e192859a89db)) (q (ReplayFast.packedGroup 6 0x1c02555c015025a05241e84a8b802a01dc03983d092f31d940fa4063827a005410196eb12f204ac09681ab00c623540cb85af0ace4afa41cc13d04060f4441c926894572f045458bbd14564f6c5d984dd15a128ae5e08bbd09ba00bc51581ff15a90aae0fe82aa95172aac9ad8aab17822b4c57393db177e1d3c5db802f14562efc4c580e703ee2a2a555cad3178212345d98bb7005e28ac5df8aab0b7225441ac9213177601b474a4ad397822b4c26e848317792b4e5e0802f14562b4c5de81ff090a2b565df8ad527222b9c105836b17492b565d98ad195a215ca569cad309122efa569c02f14562b4c5d9935b15ce01bc32485cd178216e43b9911f02ce3c2a569c02f14562f043178ad186d22e92314c62926a50eb61d68a9495972fec79c8ca6919f1d6c4b448598b262a84a6093a50aee2b2cab085cb0b9a4c0c46786370b4a216444689f104452b2e2bb8457159515de00a857695974e94a60859315424f1c4468ceb044617142d389f0958b161c995913495432b14550851d0eba116434b856b0e792b1628e8ab988b21c3a233c46717f92ad62738bfc81b3091c06c4aab97662efc5db86a514552a9654081f903ee286a550c61b0a3a16643874a039f8a1aec7e049fb94722bc24eec6810e1d01f603e8b82937701f466949b980fa36324d0c07d1661034e03e80d2931b01f46f7497f80fa2bea2bbc07d0aed25f603e89dc812701f4049497b80fa263242cc07d10b11ece03e87b28fff01f43ff40d780fa035a437c07d10dd181e03e8606899701f4265469380fa1a4a11fc07d047d02de03e80b692f301f4798497780fa26ea46dc07d11b50d2603e8348860b01f418244c380fa130a4b8c07d1dc106c603e81b092df01f46be44f180fa13c233dc07d0cf50bc603e82f08bc301f42f0496980fa3e32308c07d0c2106ce03e81b2832f01f40cb425780fa095a4afc07d1a0d195603e865492ab01f46cb494f80fa4602499c07d234913ce03e84f28d3301f434c46ad80fa1ab2481c07d156923de03e8db291d301f46ee48c980fa30d2451c07d15891abe03e86ae912701f469e485580fa35ea415c07d18251fc603e89a08fd701f44bf400b80fa002a2d5c07d0b551fa603e88e88fcf01f446447d580fa25ea3e8c07d12f1178e03e85e28f9b01f44bb47c180fa25c23c7c07d12dd1e2e03e878a8f1b01f44b4474380fa257a3a0c07d114519de03e86768e7b01f4449473580fa2152380c07d0fa11b8e03e87cc8d3b01f4415468d80fa1f02335c07d0e8518fe03e8734822b01f408a45c780fa171a02dc07d00b514d603e8534882b01f420a410b80fa042a19fc07d067d07d603e81f48b3701f43ad86d90e85162e02f882289d7275486f85332009126e6a092910936327a273caf317f62a545198bed0e9e07dc4c544d380fa126426981f50fce104224cc1eb2c2d11fe03e898d054d119e5fd8bf5073325445f6432ba1562b545698acf15a20e64a0740d981b21b8a082c07d02090c4e0228cc081532aac5408e6101510c4618890c906563f2476384271f9d0c4618883131f8911462ae858f08873cfc446420bac9616e410543e780fa263455a43d180fa080c55c43cf818a468a1ddc07d0b82197c00a875b0a6a1a721c3c88d09461d02131d35f05e905de03e84bf02ed04860908263070e404cb2a83cf07762b2c69a83272d350eee09092a5207a056c1dd845708b61f1a1ddc3870242116c163438784c60e1c22c90f6870f0f3c131901302425a6cb3282dd864e34d2131c2dd079e0e1c77180370242098c952845720f2066c22c91df212e15ec22186eb29460eea1c3c45b05bb4a9481e816705ba5a7a131d06704c63fea090c3d12d1a0f44952903d02ce5a7c09082dd88462b2a090c12107764a9481e81672d3e0f4435c8387079e0b7423390970dda1a2443e882113f6119483c43d1870e5a6c1e8846122550f461e79013007a04841dd82dd057249043d587a910ba48a434643bba02e42e4896438780fa3b8c952903d12660f3c0b0815b2d3606641c382cd111a2a0472292f51d1d0e1e1c38ee3079e5a6c0cc82dd02424a9481e81672d3e2b2c09184230f1a44b480990850f5621421c3d09125490b76090825d254a40f40b3969f02b63bd447b826305b9048612e92a5207a0f3c0b3969f2d360484193838682430f3c1dd803d02410eee12e92a5207a059cb4f8387a0260b76211841d200e4024092c047135d048603e82dd02425a6c952903d1266098c1c3812511ba11640ef438785520ae43e1912a824b5a6c952822f0f5a2084a5183cf254a3a845658903024a066449c80ff2c823b8a16ec07d02425a6c952802f207a24cc1e781671fd641ec01e8581064e0f4411787ad104227ec16e907901fe0404081906d20ea19d41818ac30d2a0e241c383bb0e020cfc598847f12f90f4615482b90f8641f216ec3cf1fd60c9c01e812484832eac5d141ed826207b453d412184ba40f4750824107ce156c09083d106ee3e84ab58739204a24e2090c3e70abe0974952903d024200bc16e8371167d0b760a7816106ee0d1c16e96e900fa0cfc37e869485bb01f416e8a0287cf01f4090903d04ba00541f386751a921fc49cc87010dfa35dc1bb43e7a07a097400a8d8f07a34a0c01793db2e85090600a859927ce1a54a1d93990fad0486952825d207a) (q (ReplayFast.packedGroup 6 0x19cc9588861106a20a424b83fd0a5e14a436c83910a2e078c23585950dfe18843058aa3002a27dc2bc86ad11b619ac80e863d02ba00945bd43a5905604b446a41cf9052218424b83fd042e073ca8884f708d619c4a1641cf90c220a43e588350a52146455f88610a2e140441a811f1a1e085c340871d0a5e073c0e487170a520e940d087930f2e1f7c44c86f519123104243838514c20a2404e8fa7172d0e9643085190a2e20d429483a517ba20d443085190a52145c1d283ab1819218641a96d8908316e487f483da3f608aa41ac2170a5e14ac296820f090620d463e84df134e1a5241ac217041e20d433992b109be26a434a48359052120c28884f7106a1cc426f929290532cfc2418828906b14bc2968c7090532cfc22582170a5e14b43d98a6f1fce31c23d9c0e7242d1df685b8d2c8def14ac296852918fe10ec65646ef842e16542c88ea7084e33fa1e4c6750791143e20c84979a1e36fc28782170892116437794a3092d129637b8d58892f085ca6084971a8e35642528d26892f115c59886f7092e360c4b88d788def3a944b88e7c892f14ac29484a5092e39dc3d6819b10821432377ce7b1d4e12946c4450f9b7e11246df8d0f1b96085c22b94c108b2379c10b852f0a5614a494a84a5102e349c6c1883f0336143c37487ea8cdb165437f860b0df61eca28ac5910cc619ac2e544a58a5e4a54403886110361ebc3be87230392075438b8587057638e44f093cb2465082628a8185041206e21e0d4c1042d08ae33681090949085e1e0821704561bbc6928ded08ae112468f95d31a351bbe22d83c08d0f10c472043c18dee20d41e08035105208ac22786871d4a1c1c73b46879bda16241ff8801107e08ac29585290d0e142c3778e32906b1bdc10b822b106a37b21e0c6f7042e08ac6f683c1106b345c72b8e4f2ba60f162278e408783219437b822b07823a946c180410e0e20f21e0c865045637b4447803f0d0e33fc02183c11d36105c73589af1b16097457043c1845637b401f868707823a9c4ac8d9f008620d47358af10ed60f1241ac0150dee14ac29487dd106a017cb6f8f572da50f060218ded007e1a1c00a822b0846106474d8e6b00be05440b381630e8238641e0802a911f21944479669045637b402086871ab233fc0ae8e9a911f08ac6f6888f1ab233fc6c584231d4e25640ad8d9f1c32246e12f8078911f37b4b2b8687084620ec02088070862105c6c48ccd1af21f746ba48658dee085c41480411a0920f62278e768d0f162434348299bda162410b822b1a4a347c343c6872cad020e045808901051c1eaaa84308def085c22f8d0e842f37b448d85830dee00ecb0583ff1022200441f9657042e39bc2258e84842f1bdc6f6891b0b0620442968529042e1c1c2258d47105239cc2a28c93097e057472e841b19dd20a601d858307fe20143d78811084a105c6778e5d008a00bc5968d7904ba0aec1fd47078076160c1ff8801107e595c40287af1b060dfc71742179bda246c37b803b0b060ffc40287af042e200441f96570e0e112c6c147078b0620446e546f7923637b458a87070892115c37b811f10791bde6f6891b162a1c1c22b84491cee595c420887d107e219437588291a8e53544478e7b1af239cc15d86f71a7520f66bc8e771a8e595c57d821690531c1c58a891b1bda2c0c7379649105220f4b2b84571ced2c0e2248707962a390448d822b1bda14bc5818e4f0dd6595c41f88651b86369459f87e30e0e10ec63d4b3fadb210ec58dc52f0a5231d2581cb03162b37b448d8dbf08ae14bc94a8817107e5aa2581c44b1c812bc6297852d2b0913b635d84ec911f246c6f686eb0a02160c04c852f15e22c544478d2708922c0a447c52f089252942af94b11aea223c72e4b15845638ec25b846a95e31bac2c18dbf089214bc5788d271607351c447c2bb111d2bc6a6a8d650a5e0aec4478e7b02ba10846774971810214bc29595e91705246e1158de68bbf1f742128cfe896f12fc23a840f18fe12dc2a4800a892f0aec24b40839b4a020c72044ef8cee25c495f84c109de0cfa115c459045636fa2e4ce53084233a2115c22b1bda162440884611a1d08ae2ef8459089a2bc42308ded1a3639046a3822b08ba39da115c22b1cba106c677815d160508ae58a8d7906fa1ff441296491cde20143d786e91236095473984231cf6197c2d385c9046e09741158da6923752c425f8567163641ba2efc459089a11846f6852b0a522d642ef8ded08c22bc42268459123615f45ac8811167d2e0e29585292bed2d6629585291a2e117490d8d1f100220fc286819d1a25246e5ac8d171a3634842c7865f08ba486c68f87fd1002201c41f80831236342c374823696b314ac2948b590bbf390422e921b1cee177c4004b59967e16244084b3f8a5614a422e95fb2d8e393a2efc19b0bbd2cc6295852919de5b2c67c4b158a5614a47f4837c902357ec40892b89607162401d83ff0ffa201cafd8e73082e3972578caf11bd92bee3d7884295e30aa46b28459198a36fc8a38db084e32bc466682711b112bc6136826b19f9246e29585290a15024e04780928aeb2c54440914d14ae04dc03780c712362d642ba8b7095ab1534aa14ad397622f945ec839f17fd2b4699396ea92f311fc163480d83fa2032149c015057e0a4c4bc43cd8e220f320d6c043035a) (ReplayFast.packedGroup 6 0x2c42d408780aa00540128049010a066410b83c1000e19cc9588111032e00ac2058b1a800f00940248e47000e205c404822b198237e2042c025042e0214045808713621a748ea94f9072211940418e47107a37e21c8c52f0a5614b429484f918fa120c65641998002009407ec45b1c750156012821700aa19cc69892b101fa083c0cb813d0e81065e0128049002a04443d9802a81fb0094088819701fa06bc7a14197804a0054088804911aa2c6a07ec02501fa078c4cb40fd842e19cc34e92b080ab015407e8197084635520cbc0011a86169c3ee8d271a8e010438394f51ab103f602a8425198d015602a842309aa109407e819900820094227846119de1c1c67f406780ce006c02481a9035e065a0ccc015004a0124217800980020094297852b0a5a113c68487fd100e209424f800901fe10cc015805f1cb903f601280490002085c7318cf51d125b7c2178591002a21b202ac42309aa362402a8425199901560008d75004a01240ad805f297610bc00a815508fa240a000c0fd00aa00040cc84191d3107262308e9a8333105c07ec055000210e4729841d1c9501560008439004a0154725800710261db45788d95083e25646744055804a113c0cc800100aa202c40a84171d3610c473940558b6e000420d8af1082e03f2000c217000219cc9f680250392118421c805483930e4421c81c90413394c0b38e051ae2057469f833b0f4a201c00341c9804a0e441f784190b0a39ec218881b10261ebc3b6820915e2367402e81671046385c0e48d8887230e4420c841b19f90e4621c85c880ab0e4472b40018872000401282171c8e106420d8e8919ea06647408e8d1b322bc44058815086201521f7c44f004901562278e6e800f0094230844f0d0e395a002c085010e228a000c02508b6001400080551a7d000600380051c96040caf7882f104e1e443b68af11b2a14bc296843d1ca610842ce8ce907de059c0008e05064235c221ec2170b223a040cc944319d2395c7028d710b0e34e21e2c45f0049015600380051c961254201802508be0f14115882f104e1ebc3b6852f0a5a05740af8ce91c0a35c402a826b061200cc1f7854f04590f160128049042e14ac29685291bf247542938cc11a5a51fc0738cac800f001400388270eda0f1221cc45b00490f16012845b15e23654012841f083a33a44ac8e52800f001401282170a5e14ac29695ef093e127400480070aae15541f7880b102a10e421e94c1078910f6012819f88b634fa002c417000a1ff4402876b104a1ebc20d8af1083257bc21e40058a5614b40cf849f093a00142a983fe833f20bc41387af0eda106c578819f083210f607e820988322bc410b82092d4a3a040ae8d2a84132bc420d8cd1198e082420c8cfc8413085c2c8819925b6057ca1d8cff199a097466f8cd900820c24b2f419f904e1db4578841b105e1ebc10b841901fa067c67e8cd10b22066496d944319fe097466f85851a4633320cfc03f0832209c3b68af1105e1ebc012819f1b3a059c02e8d891c2e208c2c681c984ba348a0cfcaf1004a25640cc88731b3d0666230802481fb009467b8d9b12b23a62012c19f0896067c0128497039203f46a78423082e10946aa8d430fba331a07ec0fd0392084c01284971a1e1c8c2978483091a10f41048ab7188e066463b443d81fa1234241843d0392084c0cf84971a1e1c8c297852b0fc631246428487033306640cd932308463a4a243c4971a1e0fb4400883f0a5614a428690691b5110f60cf843d089a072424b8e9b08463a9a21ec1c9033e125c2268e9b082e177c73541c9833e343c24b852b0a52376c0e4843d0336143441d883f104a2004af783ed089a067c73584b71d1910f607e8547033e009424b82171a8611d4510843d198e109c6aa85910b4e5bbc2e285cb098a196c34941c99a1e125c0cf8025042e143c2438d55089a35641f681c90ff9121e6878497007614bc295852d0a52066c286883b108620fc3b5879110024ae42a78cf107dd10f607e8547033e085c23a805f289248dc357873d2da21b6434841c98ed6106c5788cc71d0234aa0cfc19f004a343c24b82170a5614a40e48e771a8e066c286883f1002251c1f68e7b087a39f20e4c19f004a343c24b803b042e57ec40b883f0e0e12940e4843d8cbe0eae2bb864c8393125c68788110afe00947518b831aa905de25f947308fa05da0cfc0fd0a2203f4297852b090631ca07ec52b0a52326407e85170d2a085a07ec0fd090a2c6a07ec49707fa085c0cf82a9039210ec23580150b2a13cc07e84f703ca19cc31e8481191a07562ca86ff0c1616ac2bc41c9833e0724687852f0a522aec04e802f1495067e01781c9092610ec1d58a81033e07521d5c493092e0ff421d846b0c42085ca1697190ce213da0eac0251a1e388c7db89711c5d067e0128d0f0332067c6a841c9839200940e7c45d037d072629585290392146464c41c9839e121c00a8485004a125c1fe82170e4614ac0e481d50e2e14a472f846b08f211d421d86f7087a32c452c93cb16560eac26889f70b222a2c79943ab8a56073c294843b090a32c410b86810e461c8438b84d5108232ca1c8c4191d4d073e0e7852b0a5214bc6418025089656a20e7c52b0a5214bc6418185092e0ff410b851b0a32073c27c4025842e009434a41cfae3211aa012c217039e)))) (q (q (ReplayFast.packedGroup 6 0x432c8ec8b488383527c0af845504d9021e5b19006800708e404280030b2a070404280030e0a06fc13293c904a2165437d86ff2756005497f80e7010e19cc137822b02fd09be949826d971a05ea043c08500061bec37f833f0bc61c142ca80150af222942d6808684cb021400187052756179c39f4251810a000c38293ab047206fc8e991cf033e080c0fa424fa5864b04122ccb5151508e623080028457181c3a1421782961a8a043c08704fd076e8639015062a3f0a000c001240105ee87191d9169d05ae0b58e37200d05ae020803d1f71000e042852300064f1c0b5856b02f64c740d4812d025602141018b6903b60dcc0048087057e1cd20edc17f12fe0a1c0a4874082ff057c250417b877619920b5c523278e15ac04293ab0406039c0dd8cb5258206140c1817f15164b0c0b5906127ce0ed49018b2902f63f32001c523037e148c2b593ab025604b40ed814b010a4f9c0fd91df02be056c29183c90406039c0c982170e5206f40c2949f25262e3480790e3214a448486180032239085e4b4895f056507ee101897b077d076e0968523010a28ec039828702f733ac98e408d93aa3fdc5ae8fa2810f0a040a7815b196a2a2c1404085ab6e148c04680850e1e021c2308208811b1c3c014817b03f64e240ed8085010e11848e7843f089a1204046812b025a3bb413f41fb82f64f243e285e704063f720edc02f0ac6021c00a875b03b6356ca9f41db8cbe3b420bdd3ab0a46076c0bd870e83b7080c291801503064f2414e89910376471c42d417b82f6076c0fd4209840606e472f81e515164b120fdc2030a46021c00a8d15240609140f281eb0d4606ea0bdc2030a46179cb82945081e7397c101816b037207945454085810a0ecc1838523005e03cc043801501ce00a4230844d2a86474c240815b011a0a04034813f825a0f42046c6150ec1021e0438307011a03ce017801501ce04ac09688d52a85023604380f3011a4eac97f820302961cb40ad8b4f149a2b5c4618957134503ce04693ab25fe24c497f93ab011a021c0738203025604b409f81a515561e2c00c805d005205ec45688b701e504fe26a913b1ebd023618393ab010e067c09f8461002a0ac42f3808d04ca56820cfc1a90306225209fc19f010e4eac346813e833f067c0edc5230051067e01793ab010e0c1c101814b0c16186c97f8377033e1c0c0ed94510561076e043830702b6057c0fd81c98d660aca0cfc12d0256080c00a8d6d0d56148c36a86db0f3e2a1c12885b3049e28ec42d88b518b61f420ccc0151b6d065e36d867a82ef2c2c903413f91920692094c6f3068a290208cc7f104b103f65fe893116a64e8c5a54087a7564bfc0438931010e4eac18385f525fe039c4538b4b159e2d4c92c87f510d61854b538b54810f4eac1838203010a076c15892f50bce25ec152408588c20c1a041c8a7226101564798b650d763b94b22403f91da073411c40258b5e103a004c14b02ae265a003c5910e7a15e2000c0071baa0f140008085042e16442d385c50232000400a80850b4e085c2c880250a5e14ac294844f091a12144f78c8280030004012800901fa0004004803f1cd10026043808300aa0024036852f078a04a409f8ea31c2e3a2413881771cf611d489c8283163105de004803500da085c3ce87071c021bbca1d413f807e020a094c0830012109c6c4408781060024003842702323a62041c055001201b410b852d010e10e47298d711c0a09bc0418e47097e378c47e84b30506365409f8df9066a2c02041c4391ca600246b8826f0b02015470280f71a7e020c0878df9061208ac4168abc810710e402a8e051ae2020c18d8e1c810710e469f80250092394c0048d7104de01540368529157a1e944038825010608ac7768df9050633040738af881ef0c84094405581ee015208cc3c5042e19cc25f8de3096e12bc00d811926424be420940f78012001c07b84271d3103de10b852f0a5a057c01f8d5501ee3a2425f8de318e2046423e87c081ef3624af788091002342201fc4270013085c2958529032e002401f8ccd078a33e46848801107e142c3748694807f001c0b38dd48013065c0038001004a085c29580091c22337c703844f02ba38240b18d3708c205dc70c8e0d2aa657ba004c197001233341388d110b420c6c6714009832e066400380091afe09b401f881b0f5e168418d8e2a807f001c012844f1ce610c40e440098332065c00080092c2206640008197001235d419d87ad1006065c4a381988013009407b8005002a010c10b805f089e2cb40ae802b04ba058c23080ff02ee002401f819f1af21c1c6c54009804a00540218d270012352a0cfc57f187906660cb80070002009474c8e6919fa362402f80f700861634596815d002a001412e8d5502ce00ac70b80ff1879065e10b8087032e528c1044197804a085c53e8ce8811736b44a54087800e009422d8e4a800f001c66a842500a9001e0438025000e015401f844f0116108c02a408b9cf61c1c2308ea6810f02140128043000e01544d7825d04f635944a68db0810b00046e24055887236fa003c02500aa067c02a8025010a06bc00380211e860092003c025035e012410b802f02aa083c0ab8015010e00ac08894c1000d021e10b94c1033201a410b8007017619cc958840b0925021602a8199004a005404280870352) (ReplayFast.packedGroup 6 0x1cc03b80631a06080c0788485082216bc45c811b0952174408586e9003a38d2085c7eb0a4a126c52089ea81e3124400a802b01e21214a3240f1802a506445c87310e72111407885f31eca08e444640f1815e3fc204ac31f269e170c013865f002a097403196ed012a22bc3ad870927ce195204ac695012a0aa471a8fff117e1094766409594f6375a031c063012a123c013830704fa197c73894d509ad02560318027060e197c2e0825d002a09eca73848f2242403c83b90d5220202542eb910b12fa01cc0228a6301e2430c88a8309043902563249121201e39c486a8ce70636438a031c027060e170c32f825d002a19240319121201e161c73880950e4a339c2ff8f0710d209ec3d790d507f60c8c87994c1224502562e885d70bb2442c8528095021609f4a5284d6821701144d58da300be03c2033c15507cd018e2e0810b028a009c2e1865f002a1214a5d8411001e006c8fc95db02fa018c033846a828b04f408580270b86197c00a84d1186227dc0a28089053622347b241458cbe009c26885c3099a529408886a9002a042c61883070b820514007893b028e05f47248d810182234c14f4147802a009c26685c3294a051408895da828b03c42a1410b889e009c183865f028e0fac849810b004e170c2e092c908ea05120a3c0270b8600540a385f11171051e32f91df02170b1c7b240278216009c32f8265028e404489382b921c9051e12b825d028e14cc0ac88a6828f0994154865f002a009c12b81d3028e170c2e086491d9a405480b80351e3617442eb85d90af2402c7fd88e30c76025433186770dc2113c6c042658c92197c0a3825705320bc47669015202e00d437c922b04c90bc614c802720210a6612b825d117d095e0e9865f04ae43e20acc02702b2384a14ac2f109c1095e01381d3028e097432490f5200e3bfc2c3803304ae44d43d492290c021bc486f425783a6401c111c2b921bd04d63d585570ee1020e87885332019009e2a281d3028e097411181350fd6020c05d80270409020e11187eb026a057c9a7850109aa020a09ac22309c204f40e9814706b202ec01392b5258a149400a85c10b8622ec331865b089604d419f4223802a22bc3ad865f0cb6088c1e3833e8447196c46741d383a6051c12e86490446115c22d844904ae3b7475f89df1e6d095e32f8beb04ba192488685d70e4a4042124cf030bae3acc3e78ecc8447115c32f912703a714042e185c1002a09242e191f90026003c321865f002a14040e986811da253542e08449091a12144f792a709362ca41048ac30de62a9a0e9c25729aa170c32191f9001e004c08585010b86197c2e0825d002a19248ee90170cc6196c246848504461384953813d1d5e174439281d284af170c02581470cbe3c34324814702163acca6a865f04ba3d8478786f904ae21a4b6a8ec284af19240a38eb30336197c7b094d51d561be4433877b13da538c19684491db109268fc80130cc6196c111c4f112aa1f343c484c113a1074e7e1911b00623f0c897901513ca1eb441087a5104a0cb419781d30a0e4862102ca41219a14cc801414784f612440a3807702ba0814002845f049e030a102cf2704f209ecac0934f0cbe081417a898e840b4d3c0a394a104f6097450c8622828f01dc0b18f27028e09e413d9581091a05749a782830b6e08120a3c27904f6560432d86630b861f541798146840b0bd41114147892200542e085c30cc618fc2bc865f040a1f544a2802109760a640a38c308447454c5fe8bcd17ca55345fc414788f2038a013c65b060e056424290b7004e4d3c0a694d50b86510c13c865f0b82097424880150c92198c2a284ef09c2112c5948eaf0bf230c462e81b1111a174411181472cb5088e14a921704b5056624290b7004e0c1c9a794d50b86510c13c865f0b820974331865b091a11ac00a864909c20bc412b8579058e477c2e884410c460e040a3d54f0445042e32d826e804f170ca21830702b21234270814709220924060814d0e82012432f85c1002a198c32d845f089e121485b82f10af2009c464810b098613d44f790b10c69009e00a81e500c231743c4883114c630c401392bf09a509260a681590e820054488899500c2216a0a3c0490492051c911874114c50e4610789b0865730e4a9943158fe21c6c531802b03ea488c088873501c216ba183d4d504f2076eb948542803b05ac81d801d03b50a0e4a4848d0d2a4d042e080150b221d6c3f386930ce618e45944271942e2d4c4908b3a84df198c4b4426dabe627147ec886e84cb16241ff42518102122ca7185510eed08e6044942e844759646738e6c83e3516411141c19dfe22fc766408580662b12001c003040602140e0867503e24f244a78523196907c60f8800304064eac04293e7158e357a0e0d43f03e2000c0e093ab047202348558b4e847302149d593e71abd07c61d980038a464eac09682030382021497f819300060f24a1f81f127ce51420f8c88d0dd22d3c8ec90e9200a3db40f8909c80074eac001822b03824f1c11c422b829608aa11cc1a9025a04ac10181c100064eac042801525fe1d044cb885b0b8e0afc3f8823927924f9c0fd4239a96a55241ab832b1f42008a0e0c461038108ae0a4814d0349070610180850e0a000c9d592ff01ce06fc8e981bd254206140c0819f0a4e11c449881c12ba2)) (q (ReplayFast.packedGroup 6 0x1bfc4498531002a1c142ca816709ee30ec3e344f78ada19d47134267ac8a3daa0e6c2671d3a0734485884889eb094c94144f38d9a215a278c0892bb913be2cc943a89b70c8418d8fb6815b03040568a25040606a448c897e89af103436044cd899a135a1afc35f173e2ebc5fe435f975a2e8c1af8bb489af30545f4835f18d513366118bd08997012416684cb0999134e5b4829f0565133602482cd005b0114026802d098a00b42c78045012a4f52016c04d008a00b4128d0071d9a109c809402d8c3200b4026804505520a1c0f480492d0a039459b844d005e1334249846d09a6064c12890ef1e06109c88744d3808a013459b828703d25a14266845d0a7e188476544cd8ee6120c54144cb809a32ea262c58f13d108860178220877f04341c9422184420224024940127ca043c1b88b79077d088602482210182485c66089bd19924bc2261cfe1236e4154abc919687db3d3480590070ad20fb225dca7b020d12de42794748967118c65d44afa31a40d415d8f8a893f1c3c24f4107820e011c02894a308ae1c3c252c8a7093f03445ff41af88ae1c3a083c04729465284083815b02ba336c097810f2df5041e00a8107035e06a4056805b10b5041ea51804723f2157ca50849f00f60164083449f808e01cc22b8a3a820f056c0ae810719b65bea24bc2830b99062e0c584dd124909c61388bfc887f09e421f44958b222da41d9448f8b4e53d2245c59327a9121e14f8cdd20c2166c2e64479803a4c72232d5ad0d29115614f85a70b4a4be45508b28888b097429943a18b4e0eca0bdc7c92b42279a008d399089a1c4424180030dfe186c305801500220e843378673251a2ca4265817a8743186c34b417b96520c7c0bd83a121c5110639e810487cf09ac77e431594f6432a0aac05d0802156c0bb8457008e435422d898f0292055418a82c71eca2e0424190b71fcd0c5610f897b07ce079416c8aef09060c5418f443f80ba4b4c094934287d70fac937443d940a4fe221cd00321a652b486e4431994e4b5c62a442f8aca15741d94241886210bc4ff82411ffa48c4af1442fac7a10bc54d81f7146910c65178be9174648c45f3442fac7a2e9c2e78c0a88372cec5a98a1724622d52208ce5f2569102e22c845b059a535422c845708b60e1a1f7c66b07650fae9a585cc87a31d4c3a68cbe87932a445448a9d03fa173a1e2c2cd070d0f063d7957a804b11f401243bb8f9253da0eac4f30dfe1cf40ea418b831641421dad5bf14350d964a18b848683282c1b283408767172c00e85c4871f031440640858bae02121c6c70f0e5d0d364de8dfc825304a400e863b0cbe24a416fc043059904a61a696df02e200749ed863b18ce056c32f8491002a198c29088232ac20e341c782a52afe42cc8ef85a905be001c094438f82e20e341a6801d27b6056c1ac8491071e2ff41d982df16a2122426d8f5e8767007431d8c671046197c446438f803a55841c789b9114d0e3e331801d0c76005439d829b068e1bca1c6c01d057a05c21a6c171003a4f6cab08f9d0cc600740b0863b18ce4a9c3ee821507d60384129838d137505c6331817085cf405c69a90fa82e3007431d82e702e201144944171803a0b9c1d991a7241a16a4b7f81710406197c6b381a527b60d3424290b7059a03ec0f6838e87671644a6089e885cf0d34173816f003a59dc0e98ab3241a245491189b1041e0c7c4e490d517ca0d867c08af285cf007431d859125b62acc173434d803a18ec31f834d06c206948d3816f26aa54021b0c01d0c761244450434d8c7600742488361125204ec1d3804502da07744389307069a0cfc1c4878c86c300740d2865f0c7658e433d816e869f4ea48714341942629141b08a3c865f0d0467943098b0e0aec245417782ee528c86e41778d02116c22c898f0892116c22c90dd1f6a05dc7c29163006e115c8b7819b29c61dec3d68851205d05de22b90dd0b06116c7da8f6b21ae434401b819b0dd605da183c92702410bce00a855b0aca2e3a178d403069d0a7eb71801d2649081e103940c8537001c28a85a90db655fa14cc32913f9092eac0824b1211099626e946c84af4dbc93e422783fe082a0ecc2310241074e0ec88d883931d749b54011844e179c3e180912b4223240e981c90bce0a8436d8010844f074c22e822683a7197c0e942278f86179c15086db0392000c04895a10f8a0044451828703d20872008c7c30022008400c85e70542088412a865700f609fc6268cc31c4d08762518a7083a7163c2f395a111c600bc58b875d15a907263e185e72b42024400184150f8a072438186ff0946229c54a41c98bce56843e180910f8209540e489a1082a470c15086db003231940be81470e8507262f387c3012256845b687c108b207220bec7c30122179cad0827f13420a020acc20d027635320a3c01d0501051610683e90ebe1a54520411b88363eea085d30b122503ae075959a81e348ec428406180c2258a04ac01d050d018e3a9880c80971d4448b402780862cb200ec01d004e403c013801d00c653547de865f004e007403185c300965354224809528b2192412e879b044e1ea491491211c5a48cc885409590b21a52031c01d004e197c12e90f3201e39c445f401d803a123422d84570cbe0b340318386803b12342e185c1004e197c00a864904ba0c7c09e809504f6) (q (ReplayFast.packedGroup 6 0x4a8411f839b23be53f4875400b818a002c10e82170006056c0af81c501ce00bc2308255239e1c6410f8210842f085c10ec0c511fe002e0018485018a056c0af81c5025604b4101802f043a10540de82bf12c6116c0058f32843b00bc10180e7018a0dcc1ad81a9059a06140c18181035203140a5815b06e6057c0e2812d01ce00540a39485043a3a5ca7686cb05b90d6e242954308c2186495081bd033e28721a9d4fd06ca463a10bc0c5029604ac0968203002a0afc10b821d06f50b7634a82c723be2e341b294fd236d0316a4080c485931b0476a831b0ac10a6e5f4839f17bd096e39a84ab04b5080610081ff148907ce5c88aff06b60da4612413f88ea11aa067d3f9027a033a062c0c5038a0a1a067c12b025a005403490b711aa04fa062c15d01ce00bc0e2800300e60054555812b025a235406283e51d060c7c86a8695224607cc8cc8bfc818b031403682f521aa0a6c16480cf09ba3dfc52a42c999462944afa8f7e8537409c629421d802a1b7a0f1c01511aa124a0e2c1c5040600bc00a812b025a039c00e849311aa07d41d288c902721a349638e42838b000c0f281e31516060c0c081a9025a4b1c00e8203002a08740e288ab06ea23d41cd421d830a060c0d481ab01ce439414d821d06c90a6e0d48185025a4b1c0d58183030204ac14d846b059211dc1e5883311790a6e0f281e3151604b40958181119653d20e2c18302be5204569417389c626b2067c75906a502e601a80411d990246217816706b20244205801d0cbe02e40e2844302e6192426a80cf01aa3b347868eff1e1e3bf419495570dda1ea491485fd1a52176478188e31ddd033e2488545250e122438780d1071a2d145ce8a2916ee033c4b341c58172024400e833d0cbe102c32d8015085e059c1ac84d502be21bc1e28775215607141f880d4838b3b3477f8efd05ba3b1205cc091003a198c32d8015085e02e414d898c8173024400e865f081612440b3835909aa02e42429489038a117c170835dacb239b415c8a6885c30344387838d16fe2e5c5ce8a2901920abe0ff83f2838b223406a8ecd1dfe3c3c77e83291a69035624893db110201bc8a640b9891a0246b59802f012258145a380b925060b8c6218492817302445a3845d08c2035401784d502be000c2c785b7114e128c12689f915022a2454e8c43126a48c40e283c8812310bc05c82af2b420a8c04887c0855f035401796b30b6e0d649418493250e057c45396b881ab3f6413680d525f909b62bb8b4681ab02e47ec96b3002a10bc157859102be09b41c387751abe4a0c06a93c309250abeb5985cd005e1c3c22f8545111a124c941835c81735acc15783d101720b8a157d0ab1fb217341ac82af28ba2e6c26a85731726151497e80d0855f42acb5985cd0b6e0d6426a82af173a1d241708b430c56194c43b87f906ea2dd409b953501ce2a12170d48d25060b845138b7d2a7a2dd2157d0ab2d661354157948d25060b8417184932be615141f142afa156173426a83750bd60abc2a283e32be626321f1c359005e0344514862f16ed0abe2db835914ae37a41578683005e106a1e8d0ab0b9a0d761ba84d506b216dc0018a8107a20f8c5ba8b3d06ba18ac340802f0e1e2a942a2958f16e10f8e6dc81f918061b143158b4287a3000c54085cd0b6e0d6426a8b9906ea2dcc2b981f9172658bc2a289dc86bb000c54086c70e9e300c44488871b72213c43590290ca618ac59e928716810d4638780d116ad0a6614c91c886931bfc220434185521142192c75707a10bce1b982f284b30d241a8424d85861f1a10fcfcd050d087615488948167087c1264055819231da013d09107c61acc059802f12820e9c0ae832502ce096410e84d506ba009c3c1903d1646015426f83411ad2539a02ac49325061f0c02a857486bb1acc059832502ce0d721f1c6b301660c940b383e309be1224848947306b90f8e35980b302ba0c940b3821d212213841a084bf06bb23ec867434182d60d7452088fb1f6a437486c90d3087216fca6740b382ce192c12c802f128200540a8815d02ce02cc470848d0c12184c7b18937090a117433083e5052a16d41f140b384b20c940b3821d02ba02cc0178941000650bc1a088d108e2290422e8bfd09f216fc86c44f994060db458990f7202644b4892932d24361ed4b5a447180062904591826708ba08144f58a03033629aa1a0c0151b6e47a2059c167068240f40b3821d02ba02ca1a0c2592d32059c10e815d148200bc4a08163268e0d04073848315690d06b4c84930c8a4c1407084710bce266c4f38210864b059ca40430d861a0c947d2430b9f8a4324185915284b311640ae8167043a18642e682a9148209a210ec25902ba00bc4a0834100b20874906845d08c218641f1c7c30f8d087624b815d04b2118410e802f09260d0402f805904221cac2268711092e059c12c806d09aa0f8c0908ae7161e2c7c00f8a0e8683059c1a085470cc21bfca4087668683005427c83410c42004423d866c868313e424184f7092e059c01782590b2a528c34084d5191a005415483e30c1e2bdc0908b230c462c145868c8b068113e627b8823005e125c0ae825909260876073845d0242087227bc6150d31096627b859500ba059c12c84f9285913de310859500ba059ca168259843e159c27b825889f301740ae89370df6) (ReplayFast.packedGroup 6 0x2407941ef803a0eaa0f0c0ff1a89076e004862c81d714dc59180eb1619073600481e0837b14240e6418b83f214145d0416594aa28fc1b68a0e82af00540a8816300ee01cc3c789bd19ca228a06acb5b16be2df2062c2c5000d01ae00e82bd018a055c24680d5090a0e2c03540c5803a0af4062842f000e5c34162848d068e02a406a82a70cc6196c63180b682af10bc00a801d0b1e19740de8dfb2c461f5a094c0c7009501ae0948007059a116c054801d067a4bf416280d5085e53dcb8682a9002a02fc3b481570e620d2c1a386b107261bcc4e681e5137a01ac0b38f9282af124400a80072e1a0b3405f87690cb60b1406a842f29ee198c631845b0152156405b835704b225640b281da8253001c06a84910012132c242815712dd03569ed81290cbe001c16682c5052202a400e8485291202fc06a80070cbe0b14148801d067a10bc31d801505b21f041bb94310696129c37390388253001c32f82cd08b604a424280dda912150a06ac8a909c1031630c80068153001c30b85b7059a089407d400786b2007432480910cbe08ac24680070dd203747b2900f224203543008f0710d2056ca5087af1f7a45fc8794007891a02a4048865f0456001c06280dd9eca438a062c01d06b24f6c5408491154a24940c58491076a03546f48a57123e419203ec07d285d02a60018009018a039c32f822b276e0d64032cb4b17fa4e8c5a940078c7638940488129000e0024b754007a7b6001c04881290cbe0b3c0328efd21d240147b680a9066603744d190711c72014c3d3823a81bb0244094801d1ace375a054c01d06ed019600e837700ca198c31d80dd01520d1c19f85ef071255fa054c0dd241a079432f85b71c421cc41c982251d0e02a206ec091025200746b381da80cb0244094863b003a0b8c90193051ace03744484007800e4c142178064800f197c115863b03de16a43318491002a0074ab0848d08be001c17041ef8c760074171956100cb197c00e806525064834a4480dd1046024422d854280cb0b642488065011257642d48605045600546af823503de09dc046873b047e13c41368763000e117c1a8426d811a08ac0f68f94847f06cc8e6800706a108d6248800f08e60332115c88d21560aa42178775012204a422d848529120d72112c591044a26e43ad822b0dfa0fba115c75b0ad625a2112c4f703c508868739013210a0c3c69a421d8c2223da0f1c45901421654136943b21ce431422c94bd0142404c18781e3191a000ca3490852cca07ee02481f5805e482a0f1d12521ee439c8628fc111ba2e2208ac1f5022a12d2033c0450292019a0e3c40d081e159cb1041c58b4a53d20e1c10f001204ba0dec58f25b506d68a9830b06460c320d8c00911bd06ae92491a7072106a6498914c81570024055414d81ce314a09ccbfd185e2ff4b1b8c6e825b1f8414d412b8042071a069c0950349033e0908df4818b023449688a680a316ec58e40238e5a25da005c8cd0012080c9d996c313024a6a004c00b001218640624009825604b4073802f03c6031402880cf01ce00bc00480d305b60842004c00b01820024101802305850316466800a80a3034c095812d01ce00bc02889d300c34a0c249405180160304101800b00120b34011c2c10bce3f72004c02300160024095812d040600bc0d5805108c61c0403085e7052611fc0a68139027a390a030c00b025612f2028c00b025606d416640238306008c005820300a201840de40518182002a011d29b0306002c004812b025a039c101802f002a000c34a802300a21c0426281e9112e034c14b885b12fe1fc406240d386f2002a011c00b058a000c34a800b03060024095812d01ce080c00a829710b6171c4bf87f10046225c062d0dd1da623ea005c009025604b40738203005e005411580c50016000c069818312e60afc46a9481033e42ac4bd8c5d15de171c26a80230c19067e34a94fd126243720a5d42123d1034e004822b040604ac09680d303ea0afc3c7800300160314a40839b219642ac49840d3801652040c281ab0006002c00480e70736034c4988365229d034e0c281a90356000c00580c5001208ac095812d01ce477c0fd856d29f6235c55384ae801704ac00581b5018a2234001815f01ce1a540d8400b8006057c0628009045604ac09680e70406034c1b8869502960afc20a872d030a067c068800b283a0d9456c8b568297000c0a590ab036353f47b2912282971e3c11093ac81a7000c34a802f002a04ac09680090456080c073814b03ea235415f815f018a06c48558e7103f625ec4718c5d0aca15742b680d306562c9c4e682251fd6070c11a8a2a8363031400180d11715052e0cf81b0818b0314004822b025604b42f381fa818b03140a581c506e219f41b8815b00124f6c0019289191a53f44c48ade838b052c0ad815f018a04ac09680e7005e00540d8841511aa07142318493042f197c15941c588c2473a0d8c0030356060c0c2839b0015052e10183e1018a0024498800321960e6c53b94fd21b9031623082b0801304ac09680c5029600240d882bf0356056c1b981c50406085c1408c270e69085e062812b025a052c00481b1057e056c0af81c5043e3cca030c4b30599002e34a8352801303141ba815b038a04ac0968203005e0054001821d042e002c11f800905022354030423f8d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x315201fcca702b22b040178a530ea603a4280803e82f7329c0128b8702b22b045fd83b92e765c8462a4025804a4e4462a402582f6009209ec15915823a746504025804a325465381c70fee213c09e8ca109b205f209ecca7004a59fc65381c70fe6220c3a98025192a0564560945517f62b2c1d7812b8a3a03a2012c1591582329c3a981c70fee213c012820f02563282012cca7038e1fdc0128ca70ea6213c0e78ca082571374814402589be00944d38ca8804b2fec37481d1023e329c0e387f311061f4c198869505d6047c0ac8ac1005e294c0fb87991936137c00a802524d20dcc60e86a127de1d1c61b85b7031e1b941cb881f0522087a012c4df027a01dc0ed80250255074665381c70fee1e144278753005e294c5fd81cf194209b426f89a500da09d41b981d7183a269c65493ef186e1fec515829105c5073e017826514a5071e3a98159158257345fd4159805e294c0018ca9038e31540fe874d01ce056465085010a82214c3fc81cf292e2fea0e7c431038f071c0738ca0838f329c0018ca90e9600bc52984dd28da212442f8003195205640058501170e146464d86cf118a2fea0acc0e7194200240e38c550016081c0018b87186e32a41d481b1194e061464d850302b22fea0e3c00301ce32840048203038e326c0c281ba838f32a41e9802f14a607fca3a8503108e212442987df10be1fe41ed8b8728462fec5698c37292e5024463415999521b440178a5303fe3ce49f79417183a13540ac418d837a18c20becca119ae00bca368a5281d3335c0178a5303fa039c0e48ac109be32540748099013a2e1c3108aa1090605ec2358c7707b210b406484050fee1fb423740e9805e294c66b92cb1456072426a8ca709be325434f82ab164207f41e987c902f60f643d1868109aa2ae4074417ba5ae329a074cca7005e294c3f987f70fb2220c3c2817b01d201b436085b708621b220bdc02f14a60744064817b18ee307417a834282f7031c0648a2b048631da097c009256900ee01d8009039d037e0a78a8a807700ec30c803b0c2a04bc1ba845900761a6401d8a7b025e007412e90df21ce085c1a7815d200a229c29940d98012333a050c4bf038d00ee01d8167025e00ec050802f092609d4941827b198a1164230817d04f6097406c823f1ec90366879900f111622fa01dc0a1005e113422c8493198a00ec2c780910a9a123c0e281eb01be1344721404f8dc206345b3403b814200bc662849301b211b4226845908c21174097825d009e3c3c7848eff1e063acc0f1803b01021ff440288070f5e10cc2728f0505023b344cf94df1df1013e22c846101ca0884403802f014233140279699092611b4226845908ba08dc59b82b30a7e109c887808129de10d421990a90ba213940bd84bf223108de01780a1198a013cb4c849308da113422c845d21de43d404094ef086a10cc59b82b3213e1744272817b097e43c2110c02f0142331424980d908b211843d287fd044208dc87d90df06fe401a11bc42706fa44b2110cf79084e3dba027c459009e2cda0f1cf0f06fa3bfa027c12f05020284017849308fa182c662845908c2005403481e3260a0acc0af87c1009e0d320f1c21f025d036600a82371919028601780a11552120c23080d90a3a4a1c07380a1058217d40f184a3050a2ab41d68a0081b33234050c459025e0dd4050812f0442100c06c827b0122150a110c0a1049a1d74073851d057e0b04110835905360bac39b82a08583057c0e4429b86b2120c5b78e0b091e036609780d909060a6a15fc2970e150a8624180e7002a17d45278a010542292451f862914a50a8624181f70542311c62a8b6b0192358404e9308854307dc241875d07aa1fdc3f787850fbe49541508b8718ee0ade04e93dc854307dc1ea87f510d61fcc3ec860b0c3617d435293530c9e306c61986250b72502c36d86ad19010a6e1ca828081b30934073875d09061184050812f04f6186c1ac893928ca428406c85aa849b0284b4c80e729ea29ec241824d09be059c26b424d80ae5194b49422186e604ba06cc6d50db61794097825d01b20a5c150900521be0ac445f412f805e0934110820f01ce04bc4d383f10906057c15f872703c50936126829b044204bc94480e7005e120c15b8d5302be0afe3938ef515690ade53d872721cd0a6e0978c8c849b04bc4b54221849a04bc359802f0926118422c844d04a60d1439390c5044243da126c12f0d6600bc22e8493198a1164230928305360acc0ad8b6d04990a6e09786b3005e33140908b2109264a0c230845906b217d426a8027057e45340728251056e288c14d8573120a2b9215fc02f025e124c941846108ba4bc41ef82bf02be093215fccc50bce054c18b412fa7b61864359812f02ce056c30a8459039e29ec153c34f21cd0a6e5888f5515d10a5e07a86db14f50a4e59b80272ca109de2c983a084db083c26f9486825f185409793db0cbe29ec10b412f825e073e23081ce842f116474f412f88b2057c10b4025a42e1b8c0978111004909665fe89b7159d04a657c8a0902522b8a11fcb6508463b7a11ad3db046908de008847b03a908d69cc9481198a52040178d53046a32341ba837109261164230844d04aa094c11b8121164630ac1598713159e056c77a423baada1e0c9fc8b33242908d632f8b468457058c4bd8dfe844b) (ReplayFast.packedGroup 6 0x123400188fb02425c9c8bd862d227901560758265040e15ac7e380550db653dc332820700260b14069426d840e1b6c7e340eb80d603aa132c75b040e4bdc009806b02e1033600e82070cca0074242825d0dd2081c324845b0006261482180cd0552180443487af04ca42dcb51814684cb2cdcb288e5502ba05ac89a40cd8c6e00742488015019a3c846768dd12ca200146ff41af8a0206ba126c4d500125bb418f4225840e521204ec71f0139076e226825283a7439c2138efc827b07f409e41118222076a0dac02f1ae5019e00a8066835b121485b82248047008c039801500ee22d4101800906dd016e00e90ce8047080c00484910046016c0c192f500861c02011c1ad048e008c24681b527b623ec060922309c207320d6c0230406002424681ad27b623ec09d9223192d06d6b3b8930835b00241018491035a4bd402dc491074e080c004848d244e0bf409d814b02da12143be84e08047016c0e9824d0a461464242815109220e9c1018009091a1a540c881b5287a17e418080230ace19e424c424d83a612441d389410406002413287ff03060932132c485001205dc1018015040e1fa410b846b0306111c2b683032279074e246805b09aa2fe42b993db17c9016e0048203091a00540e98ab321aa016c41c831e849b2b344e14247848e09344b6823e848f055c123827e849b055c12382070ca103ae1038ab0815b081c85582a90922010c0ab8247047e123400a806d241602b426a8099040e521409093db04fe47a407541578552124400a805d049a010c4118265241602f40568a8b090a0b640ab4265840e42aa123c247049b081c4464247892200741d38941047e0aa400a804312b2208c06187652cee01644b9814b11f508fe1038eba846f1c3c25d4225803a09fa0f0c19303c1007e5ba8a27172a007c5a141f983f20e7460b4221803a4bda10fc0090821085e00495a8840f121410b8459040e197cb284217842e1864110845908c212440ae865f0076009c13f845d089a09741038225048e087c76f890d1cfe5aac87788dd11de401a110c65f0076009c13f849108c211641038225048e087c4ed8220844b198432c8207091a0a5436e422188ba009c230815d08b208941104233a19e24344a68e54844b097432f8207007603a45408225117e10647a9819b1f51089654088bf1821088632f82072d55087e0ab8026842f116410b421d8642066c47c89e4842f081c1e1420980760bcc62f4207840e08240138485007642dc22c80ba830f061c4514213a7f216cc21e894b05e2133a104c209040f5ca41034209841200ec30c81a48413198432c89af008a087432f803b2265081e01d865f04fd033e13f80ce83c700ec4e194c103af00ec80c41d1809a070a0e7c203105624ca0e3c29103064e3c33e8c50837b117c99b41af818208920c8c31f08a50036017800c83170aec21b417d8e5213044aa417b80760faa0acca7b03060e6a0a1c03b0285050664e9128827b58ec32741378b7216f4591401b803605042d7412b850e2c8a07dc0ff1bc5000635a86b70d760002077c13704162dc4b238dc7026d03b6098805681d3002410440c9834e278a062c3a70e0225040c8400780760b3400340a99f4622fc7dc409d8d8653a4745401388f2004c04e8497002a164414f842f0b9a0cf44f492db0b4621bc01d92f90b3603246c0409d892e16442e689e90076031202ad3c70a69004e9c384550026121a01cc4910eb6007432d865f0072102c02a809d091a121448e80a901760e9ca5d87cd078e2ca204ec40b0139032620580fb013b0a0c05480ba80ab00e402a80910b520a7c205865f0eb61234242891d216e0074270838127b6245476d40558cbe0b342d4829f01f500e6035803908b610bc001865f0cb6124400e817100aa02ec4a0942f013a169439d96c0813b1244001801d1282117ca17875b053e187202ac03908b605c400e89372ada150a01cc65f003a01ac0b880390b524d1c02a4039813a01ac0b8842f0cbe007424886490dd202ec4a082cd27b60a8c8ef893121b63dac8669003007214f204ec65f08ae0274a6083c4813b197c0d74055859a069201fd3f7092500965fd80251642329c1b58055007e00bc529809d273232a4565869502f614442e68727042601bc7a0816722e50276653803f17f60564560809d19522b2c34a80c9272e30dc3ca93ef19424f8c60e40c997f600fc106802516420dac064837121b90326515815915822fec1de8055004a2c8460e93ef046630dc0c78855211d02769cc803e80ab00fc9cc8c9b00aa32840ac8ac119522fec565941480ab326c65486cf02b22b042838bfb077a0094590802f14a607dc037848318ee0324077878110be4a74653403f97f60094590802f14a6056456081f718aa0ebc1b383d50fee1e142348c7700aa32a4241803e80ab31540128b2117f60d9c02a8c9b013a32849d18ca6813b2fec0ac8ac1075e144c0744055805e294c0ac8ac103ee31540128bfb075e2c841b383d50fee213c0c5812b194100fe0178a5302b22b040fb8c55004a2fec1d78b2106ce0f543fb884f02790096012803f02f601549ad8c5480ab009401f817b02b22b040178a53170e02740fb88b10fee1e14241805501d905ee0ac8ac1170e00bc52981bd194100fe6548025170e05645608bfb077205ec650803f250e)) (q (ReplayFast.packedGroup 6 0x540088459040e5a6401f84c70076009c13f806927f242dc22e844d005e0574027825d148227ac545807701a6126a027c207191900be01d8287004f00fc00a8011040e00ec0518061005e4c143e48645002e076c358922300ca009c47e845d009e02dc2f580b3041a1a3a032c01504a9018600a803f007655b40908b2300c2069447581cc80c3004401f956d0242118422e84590076009c10f86a6807f1164149803b007e117423080e8807f00fc01d846108b2594459b829302ba09741198a64807f118400a8a8108ba1164b2896ab166e39fc0cd815d1219004601f8003002a081c01d860b00223f64a7a81c5091e58140f795ad0b52028c017821103d6568406d835500c20b0453a82b114320192030c20702f6004601d803f04fe004422e860b0c36000c00a82070146019c7fc806100da29cc89d82112b42036c16082b104e1019e01d803f04fe004410380a308c211f4143860b0c364fe4186806900761174040815d00ce084a040d13b0006128c54a406180760a1c01f40118c360054103803b020a0d2433a80a30c8a004450a808a807f081c00a860b0c36028c001803b0b9a00fc09081db03321164149847b047616cc6e6833f004e0b8482d875f05ee03d474f403f840e173400a80a316422c8c22c8461089a11b401d8207026e0a4c86c8ddf21ee443c7bc847b01020754896837d0ffa201c21a85db0bba000200ac03f0076119400a403f807644ec22c845d0c3e00ec00a929b00c20aa401f802704ba064201fc2070076332c2628268802b081c31087670c3e028c0ee825d00c20aa401d845d089a116400a802f007e3fe49828645048623f43ea848f050e082447b90191de605ac2cf86bb28d10056103861f0c1e028c030803b002a1ce4320864701860b84a018b28818700ec0ee82070c3e0054ade87330c421d9c6264015840e1164230845d0c421d9c30f860f03ba018426a803b11ee00541258bfd01d209042db8219018624e2125c20708b2077412e806109aa17d412582db143e13341af820122d50b6e154803b0c45092e22c862103ba0974154803b04961a0c0f986228497018426a82070076437450f8a2d1916133210cc03b04fe092c74b41dd80c2009c10385cd0076028c307861f0c421d9c22c81dd11f62cdc18182e108f616cc60f41dd840e173403084d5007626620c8ce15045105ae3338061055200ec22c815d02d6290422e844d08c2167c28f86d3294e19fc10c406180c2081c0c885cd03ba048459181cd840e07740908b21046a00ec22e846108b207347a882b3052616e4036840321b210acb8741dd840e076c05141918c3e00ec0ee827f091e10bc18f823500c200ec17a819083bb0184103803b0c4208d43b382db06b63fe40ee87332b7a31320eec2070c4208d43b3806105b600ec7fc821103ca07748d388e90802594216dc60f216e4fe403485b3062a0bcc33b82da85e71914aeb4097a11607a4591406186ba018430f803b0c1e1164181823b2ca101861ae8207007609fc80f963505e6187c051845d089a118422c860f0c4208d403080e905c2036c04b835701d9092e01d827f04964fe21aec20729ea0bcc2e6435786ae3f6a1adc20701450d5e307940285d3081c1744353927a2be21a8c2070072199207cc0f91f690d361b585bb13261c7c3a3420985b217a20a1c22f0f4a201c0a186eb0a0e42b4a729112828708bc3d4922929d635748514015802a0822030c015028500be0178060803f00bc00f40c5805e0312115c015045508460178210869700bc4074347802a37fa094c02f025100fe017803e82cb00bc0b24201805e080203ec02f00f9045600a811484e300bc1384241805e09020eac01503a908e60178238868b00bc55240ab802a02aa145c02f05150d0e01784e683cf00540f34341802a26f2071c02f01c50cc601789f486570054600431f802a22e218bc01511a90c5600a8b06861b00544fb430b805e288a181c01515ed0bc601789fe85d700bc4f942e3805e4232170c0151c4d0b7e0178d3285bb00543f242db802a2302161c01511550b06017942e855700543b242a1805e28ca14fc02f145d0a6e0178a34852f00bc5064295805e285a148c02f144d0a0e0178a5e84db00bc52e4265805e28c212cc02f146d08160178a10833b00bc4fc4171805e299a0a5c02f148905260178a60822300bc5234103805e296a075ca7b052e1c32054d01704d63c3a043d4c102ed020e0548229011a13ac041819d0206567c04340d382a2005425388a308fa23542548e7509fd030e2dc84cc800b00bc00280c280af041c02b402b835a5942003c5a7053e5b7c2d394bb00be13540178007008a05240ad8b2d0012520400e82792506560408884cf085e123c1d98fd90e620f1c1a080150d360334166970d058a00ac1df94f6819b286418a40078b4e52ec26a8007076609dc075817100be52ec06980070b4e0ecc13b8a41091e03ac00e807b2dbe26942648f6905be0332075ca4117fa1734b73928304ba0d0410286bd0b3d001e02f800681a75b7ca5d805f01a6001e13d8823000e1732069ca4109aa485448a928309fa24542db802f00da2f345158a3317ca1e1c3b78bfb003a2bca066c491048e096202ac45f040e015491e80392d89015601c80cd092201541d380eb04da552449b8941008600543b2814b27b6) (q (ReplayFast.packedGroup 6 0x74809409f813e0324103801d015a410c12e80df21ce038443487af07f6404a070c6492466273c22f801d089e46c206fc01d2026007415c90e68193007487b40ad813e007487b8f7904ba31e4809409f803a081c895402f805e26840f380ec811f008c04a4087811e0d2a020cefb008626bc020806707fa433a020c3f100821734008898f00ce420c86d865b0c92227c29e90d104de112c56e40418b9a3bec00880670c9202b402a900319ba117c0208add0a7a436a03fc07f0f4a1eb43dd88070ef60a3494a809f0c66095c4424067802a433201dc25d29420c1a00bc6eb065a00ea00acefb02ee057477d80df00ce528413f94a1010e435422b845b0892038459186bf002e032400a40e1a942019c09040df9df6424486d40278906009a06dcfe52245035e26f936a81a72a540fc8bd8800b010c00240cf82a208aa065c009049d030e05e8238816f1ce40be409da7fa025e10382208117081cb624081856a0cba034c319024d019e22c815480971374025405f84d603da02bc2071b0100ee2c39235026a4cea017c02f005a1734004803f005e09ec9479349039e150c22b8066805f00ec017803f0012115c22d80f2807700bc01f802d01ce594405182b308fa037a017c003007e00240178ad1024224dc01d8056807f000c004805f007e116c0df406784ee00b4af880e70012028c22d844912a6120201fc05f02a600b40738011040600fcb59842f014602449419423018225e201fc05f001206fc073802d02ce028c1ac80c1127211f43e081591d3d00ee016835901ce080c004803b007d017e22f8167001224bc22b806902b2024474f403b85a64bd40df81390a024e8c26e803b0a7604b442585b90416042c44183310e3e558a01fc02d06b2039c1018009029a301c0c192f5064a06ec04c805f071e00fa02fc29b0762052202bc02f005a0d640738057029a0c941eb87f30fea220c435805f0b7e019c14d826d069a0522033c14d00de07f40ec885680bf0c941eb87f510d632e41418137095a41ac03781fd178613cc643405786ee00bc016835905a6017c100805700ce0e8c65f8c6f02e212b4362806f1efe2f1431283cf10ad019e100820300ce2c4c635814b15ea01bc4c58bb518964a0c0708231136209cc0c287b9096e3182033c20117fa080c00492590ae622743fb87ef09aa140428187850fbe2b440dc821700da05d40c18cb7020627643fd9405187e04dc3628ac9066e0e0c1c286270bee0bbc10d4057805a0d6400480670ae61354568858b00ad019e58990e680bf00bc2df90e6807731b41138110805f00b41ac800301ce2cbc5918b21005e00ec59180e7029a0d4c1028af911e207f404e403b89ba082c0ff830a805f2cd410593a303fe0a5a016c02d06b200bc0358457127100be016845f005e0af40048203125e514c97a8e4500d200b429193db02b21464280835901ce020401d84d502ce0b8c03380ca807704ec004928f00be5c7401d4081a44e12c425f84851d6101a607380110599019e0378efc805f0dcc01693db06b2117c00e85230d2a14040738203001224bca2992f503020d1c17e824d08ae00bc898403f817a06ca01dc2031cb616c4209856701ad00be18881d31b2500b600481bf00aa01acb6193db005a05640d8402d801206fc65a92c1005a059c0218a8b020e06d2016c009037e439c77e8427103100a601384830021009e01f8027040e00ec016802908c241bca92845d00221dcc2a48b612276081c0404029802200fc013803b0a8a1d740178067148200a40cb870a80cf019c01f402f805a00fc01780678cea165434b402f81ce1d74013854500761dcc10382bf00cd00b6230803f040e00ec016845d014606fc017861f0c42352452087db00cd00b601f803b005a070a030cec502363ee201fc03f0022081c01d8461005e01a40308e51170e0a545a686a5169501a60348595040e00ec5548c8d0c160b8417a4069804e00442a38549007e00ec034861f0c1e0fa404582070076098c1868466811700ec10380270022151c2a483e9007e00941508bed0d4a2f92034c01100761dcc1038011007e01a4073808194f6019a034c207004e00442a3845d0bea039c15f8bfd010216e40344081970e2a745f4825917e21d4c7ba406980d2067414f862904c901a632788750f0a04f45488be3169607dc15b4067804a0a845f68a3917c9018601380110a8e1524103803f007617d431083e9004a0a845f68be512b61f6c8118ad2807f075c01f803b138500fe01380130022078c01d815d0f6629bc16440278022019c01780610b1e00fc0138207007605eca7a95bd085e10fcb4c901908ba000c3ae893f14da570415f828a80cf018401f8027040e00ec154817b0b9a528412e81d717fa188c032cf930d7a0b9a030c03f004e00ec80c803f007642ea027c287012d00fe34a870503920042013c027007e0c042b395ff007653d40678011004e00fc1808567007653d417e820f009e0a1c12d834700ee0a7459c872b2b29013e95d9249023100fe087811300765bd4008402f80761dca013c0112b2e00ec2a581ab01ce04ec189816c802f34744958d84802b275c43f91bb0d7a46d2008c015040e0044b4c94f5007e005c00a820700225a6423e9192802f00fc00a8011040e009c01782350ece00ec13f8207262e095400b8218805f) (ReplayFast.packedGroup 6 0x8e0118457224d008e00d8fc300461254897832d0b2600747868caf20fa09844f287ad1042048c0cd845b1ef5008e00e8f0d00464484015c4250852107c87c912b04ee441a011c0231f86007478690db202a0c84135802b2256077c210910708b6115c7bd912700be08740cd911b225e03ec6b7402b803600742458023a1b600747868fc321f24054135894c803b00ac00e80232241007600d801d04ba00b42e682ac805b006c01590f92abe00ba00ed015005643e47e1801d224200b4017c423225500b624a8ae1225d007601590f9202a16347e1816721b6348c00e87ac80573f0ca50912b0056436ca518c9d225d00ae80a94a12256059c89094a3215e44ba00ec8030039008e00e88050f5e3f0c87c90150b1a008c0098167225e436cabc897520fa25644464023a02a3f0c895833b02ce436a00ed0f91f86486c8978013128e44aa00dc02b0046123400e801b040e2234166812116462b6c26e93db035100ae011848d003a006c1038225111a0b3424290b70056249c22b8117078a0364594402b80364f6c49889388047006c19e803925fa123400e801b040e2234166806b2cee44ec07e401f88ae404200ec01b003a4f6c24689371aae010c0368099004613540b3815d008200ac4e98a4117fa007c094402388b6006c00e858b00aa008c4dc96508047117c9ed848d00aa081c011835901a232ac65293a318b1008e00d801d126e010c6ab89d308b6117c242852100460b04246858b00da015404c8207008202c415491cb01a20b140328bc5197a323c0b882892e69008e011801d805a116c017848501ba0074242844f005a117c017845b00360af42a196ef0716260c90a402f803a057c00e802d090a117c04882a908b612540259489005d012e246801d005a4f6c02a835909aa281cafa809101820b7c24280991456018c063891718a500be10386490e2a018405296591cda03c437c402d803a4f6c1ac80550036426c26a845b005a117c2468485005e006c77e90e70d823b3c21390b718523b2a017c45f14f204c445982f11ffa02b42df857300de2abc79e402d805a0072015c0550d29007e7c08be4803b007c00d801d02de116c05d802f23fe308401580132ada08c426a93db00aa0264103848508be596cb2c80a50e2a28ac0b28d190dd6031c02580c918d100be00d801d08b630b405d402b817a04ba00fc00900924f6c02a801b0d2a070c7a19019021a2f94246801f06c226d200fd01900aa0e4cb70808b09361494a6a90d71f0627aa00ed3db00aa006c34a801d009200240e181ed2032401486583e715e5007602a86950c764f6c00d89b302de13545208be5003e4d5405589b50ae223ec7c08c210039007e9ed80550d2a006c4d98a4117ca05bc26a920d033e08fc47d8f81016630842f6801d9d963b5a00dc01b011e007400d827f003e116c02a808b012a1234021805d035a117c227832b09365aaa00dc02d003e00ac0ad8043003e00ac03e80af0552113c22d845f090a123402a801d0116027c9a78073068e059c1958695005e126ca3984c30036108c71a943d121d00ae00f845b003a00aa017c275003e015400e814f02c200b422d8741005e03b424281cb01c500ae0158b36803f016c02b801f003a022c2428b37056608543e484bf216e48340f280e100ae016c00e8485166e42dc13f801f2e0248348c992f906721f2425c82b3097e081c04f82e501ca19240af80b5210e03dc213887308123c1202dc05b004700b4011405b80ce015c9dc805a80cf007c00e970105d2027412393b90199015e00f80970e8a0074174848d044a081c1fe8057013a06b4242827f010201b40ab8067059a3cbc4f882eb080e0352040c09500af0074040802b00ae020610382cd01bd015e04f825d0c92015c2bd84490102108412440819ee2402415d8e390f5248a4919844921f9015e04f8207010e3c3200fc09f040e007c02b8f0d0102021e210910680af021c04f8057003e097432480f301ea108487e89df201103d678189df1d9903ce00f8080810f007c04f8eb308423dc4040d729028d015e224801f01ea040c00e8b37010e081c04f82e505660394225853f1c7a03cc324815f0f8202d4843819b01023d6c02b94f28207007423a8b3681eb007c00e82b3040e03d423540f784ba43bc4ef825081eb03cc24680f5003e00749a78373005a057c292818917aa3a7a07ac01f01ea0d4498b814681eb007c00e8b3681e7007c04a4057831e112c02b40e1aa96112c27d402bae520a0200fd3b9003e00ac02dd34f013e00741ac802d02ce24e431c8dc114f60d3a015c01d003e4ee4036848d035a091c02d802b1caa0574486832104e1007e9dc801f01bf4d3c103802d2946115c11b401f81be4ee49a7806d091a00741128207035a091c4f8801f2116530422b81f081bf4ee4103845702ba0e1a064d25f0efe47cc938884d05ae0fd464440638ae62ee404c805500c6579440640ad889e06f204fc0ad003a081c895801d0c92097404f80df21ce175c2c382b924661c94673886906361ebc1fd8066813f027c22d8207003a192412e80ad0192037c4ef912a81bf027c00e8449221d032604f801d019211247cb40c9815a00740648ec1040e3e7c12e86490bae4d7439240c9815a00741038a431f3e027c12e864926ba11247cb923302b621a41e08f48815b)))) (q (q (ReplayFast.packedGroup 6 0x147401382a90eba039c9438aa10c4234049c982ed0e1a15ac9e386d70daa07242a480d70bc20b143f1846b29ee02bc05f83bb0082450c009817f04ba410c17f80828083004c53f80c50556004c0b48cc126be23ec49c4027804e1d74073870f0ad625a4004928701d60104873400980522234855808900120aa402980c30582010c227820301ce117c1b78cb5048a060c01689af0799014e0298029111a116c2698029111a0024453845f093d014e01490ab111a0074154845b00a6000c11c845f0e1e004c74f82b904a1014e014888d08be00a40048695094900260048029055222340fd90aa80330c741909004801f003c00c807305850146121802c809b530402692c70009009609b804e8037006c012404f80362c82025c01b170d011e00d84cc8083006c142403d80360d0a01dc01b1d7100e600d889a806f006c622403580362a72019c01b17bd00c600d8ba88043006c12c401f8036303a00bc01b12b9005600d8960801b530424a8030800b116c22b801f001a0014845806d002a241c006803b2122007400f8f7d2252069c01a4005801a05745208005002e03e45fe401788b6005c002801f001a00ec848801d00da005401080cf16461aecb2291dd0065008600d8017003e00348488e2d007601b400a8d23000a0574520801d23be0b1c44d827f068e08c4049845701d22a0401e81431eee429c886819500fd005e00f803d000a00340ae8a4100764244716801d00da005407f8d45002e008422b844902860502010c45b001a355c13f909108021574166802105460a9416c8186802f424400e82b9020d001600f800d02ba290401d90911c5a3f0400b803705524d74b2a800503c2033a01bc01f001a005c039803b225a05747e0816302a229048488e2d008e21ec88c84010ab6157c08a96cd00360c5c05b92ad2b72028a00bc00d007644b400f815d1f8227943d287b102c60544848806d002a315c493812500b241ec8828539047a0cd419982cf218a0c14b2a887b249a4462006c01f009e003400b84590039005e89685f508b6115c7bc8023224a005c7e0400d803e013c22d8457006e116400e8023001a1aec13380f9002e435a006c01f009e00dc22b845b0bea008c0068f6b1eee06dc7a2400d803e16040f4804f08b6165c2fa8023148208b43d492290f4a201c01b8457057600e486b8ef700961124050910d0906003201cc2bb0dd6218c2ab811c806f007c0f4845b08ae3df48948459089200e400e401f803e404c80190170d7600dc0298051201a0104807405383d204aa020d0030d76116400e86eb0afa00ec22d8b23083a09fc7a6900922720104805405181b2404c01b900f202e29047d1801f2006014422d8f4c80a31aec0cd8123104221f434484290dd63b34848801c806f404c80190170d7615f422d84571e9a4044028900d08b2007437584492016014c5208fa32cfa00dc0348689200221e4a1e880702e5014e053815d2012108476640518036404c22b901108b63d3480190170d7615f402884a10e4d014680b8a411f461a2c977899c809744a47848fbf0ade445a024cf0f0dd63c22020c6690bae13946c8881710ba202441f8685093a1364b0c4039834e444a01ac449222500ce01e912d00ea112422b91132252069c0cd80508063056c3de402f80361732016c01b014500ae14c88c3061e4322011c02b005a008c340802f03a2057c80c402f805e00ac01680230646057cb42402f803600ac01680230646057c01a94d50c4500ae016801d005600bc0188339003600cc01ac25d0b9900ce2cf8031a9aa261c22484572226069c894402f82be530400981e9005a070400e801303d200b463c801d1c721ea491487a5100e161c01790ef0bae0c240d389ad0c06064c87a84e30dd2506a017c01321ee43343d8842121da44e423a83e520e647540298071066a4302015cf7d002653040724023803a165c00094d5023e112422b80230dd653ac7b9910f09da057c86840238b06165c11787a924521e944038f09161244948868f7706121de44ef85d7135a4a5414781f702f206843c9881d08423582000c01d00463bfc019802b21ea1bac00090ef044653aa000c01d004600ac87a86eb1dfe00cc6dd844f1ede412c91a933b0f52155c2ea85d324523ca437c800102be4332015c023003a117c7b7802b089643ba015c5450315008e011888d1a69008e0158d34803b008c786801d02ba405400e80231e1a448401790f9294244ac018912f0d72056c48390da80634484017803121f100be00d803921b600d4897901500463c3401785910082097c1fc907c80834054299831b21d100e60118f0d02b6007201ac0231e1a007401a815b21b500d601a907d1236405201ac01d00463c34022805d084601ec13c912a8063530400e402d911a00ae0048049055207d48554023804643e422d8f7b003a008c87c94c1225e013480a802b224253548958421220e115c22480a7224e444488d802d0386431a016c7a1021225943d24023884a109c890912b202a006c01a8013225e16241ff88050f5e272c86d85cd0122097415488be803b006c7e1802321f200748958495225e405419684450b990076011801d05c9008e7e1901500460c9c87440238036007480a80232d2e3f0c7868031225621143d688210842441c21491211922446c47e8281165d) (ReplayFast.packedGroup 5 0x4c0af801a8003057422794d5003a004c004801702be000486e8f0f015202148894001a9aa00740ae844f002e057c00480010646433486882f92565005e0049007201602e4959401582ba057c00b801329aa39b4052965b0646005200dc01d00122b7402492fb04d6167c3758228802f057c0ae8483005e42dc13e40158026535405280011cd9003e008813f0059002e4538003801e000c005935b17c9003e0018bfd01ce120c01e400b97fa005c00a801b00160f4c150800301ce007c00788e713f5007e1e982a10006009c5f686a514720d8c17d400f8006039c00d8017002a003c1cc82a117de2a5c1db8a38802f0054150801b00160f4c001802715fa2fcc352895103e6003c60240158906000a007c373041e137c90a8e9519f6361c00782dd00ee0d044d8400b9f020a8412e81fd17fa00bc01b8e8b0fe61edc03781d904e5000e1508015000628ac3158bf903fe248a001c003003e005c0058501003e2fe454a85050a122fdc5ff86d90265000e00f801500222fe4b1c80030fee213c73284dd17f9000e0108003002a2f945fc875501a500860188a950066135400f8021035e005a019c031002200545f28021003a005c2808bf909d258f41ac86f101962a7a018cbf917ca4d345ff4021802a2f945fc8bfd15e616ec96a8f811c6a300a00bc011003e2fe400b8be524720084b1c8ad2802f240400b402180422bcc9cc8be51f022c92010c051002f008400b8bd3273200845fc801524f6214c3fc801717a6000c546801f00222f9499a9639178d005e0108bf9002a49ec42987f9003e005c546800b0065005e5fc801524f60084018934d002d00ce5f2801f0182071c2fd8bc68063005457588530ff221344358847106e007c5fc8bfd20b24b545e58be52506094c005842d08762a3499e8bce80432fe40108be505a22272010d39100424e645fc801524f621344358afd006200cc5f94031802a007c9cb8be117f249ec423883709ea10b416a843b1811008600f939100164e5c5fc801524f6211c41b884d00422a3c0188a9309ea10b421d82d5153100c6535886b006500869c8801f272e2fe400a927b109a21ac4238837059e0084576803117ae00ce82c8bfc806313d4216843b267a2f6a010d27b1092217c93688470fbe07fc3aa81a3291e23949168fdf013604043df828c803f00245a74017a7222f9200ac04117ca4e445fc8bfd009e0084004804b00822f9400a8031018e0aba00ac00b006a005c00a8021272e4e64019818d003d01065fe8bf90eb20f4c01081ff0012012c0088041109a214c8f987f925aa0f74027804700a200c41fb925e80832ff426e83f4804f)) (q (ReplayFast.packedGroup 4 0x1c048401b800e012a00cc0070689005e00394fc802b001c01c4013800e0b2a008c0071ec9002e0008012800f002c000801d002a102c00f8425082e005c0038010802b002c01482cd0042000400e842308b6007a005c015092a002a00ac029002a008c22d82cc802b002ca5180150042007c211816700390056001801b00320052009c0131481001600289c6804700141284021800a404a00fc005200d0076002900e803700147d14017800a3b3200ac005200500460029008801b4014002c005001a0134008400f809616e45ba8291147258f45be848300750036001800f00220034015401180060234007c00509de000c00281d1114d0016001800f092a229c00080051bae0ca406d400f800a003c00082b2801f000c0028e9f064e02d2002c00f092a004400794c1001e00440068001000a000c15389bf061e42f2002c00500230044a51800e802300440078495002a000a008c167002100561538015064e3f0200ac003054e0c9c7dc84231f79004600184db1381003e005800302b644ea002c045038500060ae800102be07a4143802502ba0004004901302be07a400294c1117e43da002d0d9000a44b403c90f680035354000815d0a8a0044016845f08960074236802307d9000601494d5002a057400b8001001e008c7364017a9aa) (q (ReplayFast.packedGroup 2 0x5434a8017225900060138009000e0024001800d0002007c0054001800a00040a2400da7220012005c01500410016002802701ce0032002c0050015003600180130019002e004800780220072002c009000a0d6426a801b004600fc00c40058012000c005800109aa00840028007001d008e00380ee803f) (ReplayFast.packedGroup 0 0x340008009005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33246 : (runProg 6 (evenMask 217) (s33246,get4 s33246 0) p33246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h76 h82 h88 h90 h94 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R (R Z4761 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5573 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2777 u38 38),Z6439,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,(R Z7321 u94 94),(R u1 Z201 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5081 u42 42) u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2029,(R Z5826 u124 124),Z2029,Z2029⟩,⟨Z2965,Z6628,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R (R Z7534 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),Z5241,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨Z3215,(R (R Z6797 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R Z7702 u94 94),(R u79 Z646 79)⟩,⟨Z1469,(R (R Z5397 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u49 Z2545 49),(R Z6216 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,Z6977,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7222 u82 82),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4794,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),(R Z5648 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2799 102),(R Z6500 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3885,(R (R Z7402 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1071,Z5116,Z1071,Z1071⟩,⟨(R Z2107 u42 42),(R (R Z5847 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),Z6688,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4290,(R (R Z7559 u24 24) u88 88),(R (R Z481 u12 12) u42 42)⟩,⟨Z1302,(R (R Z5295 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2390,Z6091,Z2390,Z2390⟩,⟨(R u63 Z3242 63),Z6826,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z694,Z4512,Z7767,Z694⟩,⟨Z1505,(R Z5419 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2610 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7035,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R Z7254 u82 82),(R u1 Z45 1)⟩,⟨Z943,Z4855,Z943,Z943⟩,⟨(R u102 Z1905 102),Z5704,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),Z6539,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4134 u90 90),(R (R Z7491 u24 24) u88 88),(R u102 Z293 102)⟩,⟨Z1112,(R (R Z5175 u42 42) u106 106),Z1112,Z1112⟩,⟨Z2218,(R Z5910 u94 94),Z2218,Z2218⟩,⟨Z3092,Z6728,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z551 79),(R Z4364 u124 124),Z7602,(R u79 Z551 79)⟩,⟨Z1364,Z5323,Z1364,Z1364⟩,⟨(R Z2478 u40 40),Z6132,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z6882,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4652 u42 42) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1525,(R (R (R Z5492 u42 42) u106 106) u124 124),Z1525,Z1525⟩,⟨Z2680,(R (R Z6364 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3525,(R (R Z7092 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7290 u82 82),(R u65 Z126 65)⟩,⟨Z973,Z4900,Z973,Z973⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5745 u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 Z2899 104),Z6578,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),Z5207,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z5984,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3164 127),(R Z6763 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4411 u90 90),Z7664,(R u76 Z608 76)⟩,⟨Z1399,(R Z5350 u124 124),Z1399,Z1399⟩,⟨(R u113 Z2528 113),(R Z6172 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z6920,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4712,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5531 u90 90),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2724,(R (R Z6390 u24 24) u88 88),Z2724,Z2724⟩,⟨Z3591,Z7163,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R Z4770 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,(R Z5580 u90 90),Z1791,Z1791⟩,⟨(R u102 Z2782 102),Z6463,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7343 u94 94),(R u65 Z226 65)⟩,⟨Z1023,(R Z5088 u90 90),Z1023,Z1023⟩,⟨(R u104 Z2064 104),Z5834,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2988 u42 42),Z6663,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z4252,(R (R Z7538 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1290,Z5246,Z1290,Z1290⟩,⟨Z2364,Z6042,Z2364,Z2364⟩,⟨(R Z3225 u94 94),(R (R Z6802 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4484,(R Z7726 u94 94),(R u79 Z657 79)⟩,⟨Z1491,(R (R (R Z5401 u42 42) u106 106) u124 124),Z1491,Z1491⟩,⟨(R u49 Z2549 49),(R Z6223 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R Z6987 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R (R Z7227 u82 82) u94 94),(R u65 Z32 65)⟩,⟨Z886,Z4798,Z886,Z886⟩,⟨(R u36 Z1838 36),(R (R Z5656 u42 42) u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2814 63),(R Z6512 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3982,(R (R Z7408 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1076,Z5134,Z1076,Z1076⟩,⟨Z2122,(R (R Z5851 u42 42) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6706,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4298,(R (R Z7563 u24 24) u88 88),(R (R Z485 u12 12) u42 42)⟩,⟨Z1306,(R Z5301 u124 124),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6835 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R Z4546 u124 124),Z7790,Z702⟩,⟨Z1509,(R Z5428 u90 90),Z1509,Z1509⟩,⟨(R u113 Z2624 113),Z6335,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,(R Z7044 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7262 u82 82),(R u65 Z66 65)⟩,⟨Z951,(R (R Z4876 u42 42) u106 106),Z951,Z951⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5727,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z4142,(R (R Z7500 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5189,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2230,Z5960,Z2230,Z2230⟩,⟨Z3096,Z6747,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z593 76),(R Z4376 u90 90),Z7629,(R u76 Z593 76)⟩,⟨Z1375,(R Z5328 u90 90),Z1375,Z1375⟩,⟨(R u104 Z2498 104),Z6140,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3266 63),Z6898,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4664 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2696 u100 100),(R (R Z6370 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3538,Z7097,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R Z7296 u94 94),(R u65 Z130 65)⟩,⟨Z980,Z5057,Z980,Z980⟩,⟨(R u102 Z1970 102),Z5749,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2920 49),Z6591,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4202,(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z375 u40 40)⟩,⟨Z1181,Z5218,Z1181,Z1181⟩,⟨Z2303,Z5991,Z2303,Z2303⟩,⟨Z3177,Z6775,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z612 76),Z4422,Z7679,(R u76 Z612 76)⟩,⟨Z1407,Z5365,Z1407,Z1407⟩,⟨(R u113 Z2532 113),(R Z6184 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z6941,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1657 u88 88),(R Z5539 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,(R Z7173 u82 82),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4780,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R (R Z5601 u42 42) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,Z6475,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),Z3873,Z7360,(R u65 Z237 65)⟩,⟨Z1051,(R Z5104 u90 90),Z1051,Z1051⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5838 u42 42) u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6672,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4264,(R (R Z7544 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1294,Z5264,Z1294,Z1294⟩,⟨(R u102 Z2376 102),Z6050,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3229 u94 94),Z6809,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z669,Z4494,(R Z7731 u94 94),Z669⟩,⟨(R Z1495 u94 94),Z5408,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2569 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z6998,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7237 u82 82),(R u1 Z37 1)⟩,⟨Z917,(R Z4818 u90 90),Z917,Z917⟩,⟨(R Z1892 u38 38),Z5662,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6520 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z285,Z4006,(R Z7423 u94 94),Z285⟩,⟨Z1084,Z5144,Z1084,Z1084⟩,⟨(R Z2131 u106 106),Z5863,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),Z6716,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4306 u124 124),(R Z7567 u94 94),Z512⟩,⟨Z1311,Z5307,Z1311,Z1311⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6115 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6847,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4628,Z7812,Z710⟩,⟨Z1513,Z5456,Z1513,Z1513⟩,⟨(R u113 Z2635 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R (R Z7054 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7278 u82 82),Z88⟩,⟨Z963,(R (R Z4885 u42 42) u106 106),Z963,Z963⟩,⟨(R u102 Z1957 102),(R (R Z5733 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6556,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z4168,(R (R Z7504 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1141,Z5195,Z1141,Z1141⟩,⟨Z2240,Z5967,Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z6752 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z600 76),(R (R (R Z4394 u42 42) u90 90) u106 106),(R Z7640 u94 94),(R u76 Z600 76)⟩,⟨Z1389,(R Z5334 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z6155,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4680,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5518 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R (R Z6380 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3564,Z7106,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3829,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u76 Z172 76)⟩,⟨Z990,(R (R Z5066 u42 42) u106 106),Z990,Z990⟩,⟨(R Z2001 u40 40),(R (R Z5817 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4210,(R (R Z7525 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1248,(R Z5227 u90 90),Z1248,Z1248⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨Z3197,(R Z6782 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4444 u42 42) u106 106),Z7684,(R u76 Z616 76)⟩,⟨(R u76 Z1426 76),Z5369,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2536 113),(R Z6195 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R (R Z6950 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R Z4730 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6402,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R (R Z7177 u82 82) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7215 u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4786,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1821 36),Z5607,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2795 102),Z6487,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z247,Z3878,Z7395,Z247⟩,⟨Z1058,(R Z5110 u90 90),Z1058,Z1058⟩,⟨Z2096,(R (R Z5843 u42 42) u106 106),Z2096,Z2096⟩,⟨(R (R Z3016 u90 90) u106 106),Z6679,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4282,(R (R Z7554 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1298,(R (R Z5285 u42 42) u106 106),Z1298,Z1298⟩,⟨(R u102 Z2383 102),Z6068,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3237 63),(R Z6818 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4504,Z7760,Z688⟩,⟨Z1501,(R Z5415 u124 124),Z1501,Z1501⟩,⟨(R u113 Z2575 113),Z6271,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z7027,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R Z7247 u82 82) u94 94),(R u1 Z41 1)⟩,⟨Z935,(R Z4825 u90 90),Z935,Z935⟩,⟨Z1897,(R (R (R Z5691 u42 42) u106 106) u124 124),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6534,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4122,Z7450,(R u102 Z289 102)⟩,⟨Z1094,Z5167,Z1094,Z1094⟩,⟨Z2189,(R Z5869 u124 124),Z2189,Z2189⟩,⟨Z3085,Z6721,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4342 u42 42) u106 106),(R Z7587 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1356,(R Z5312 u124 124),Z1356,Z1356⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6875,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,(R Z4644 u124 124),Z7847,Z719⟩,⟨Z1517,Z5484,Z1517,Z1517⟩,⟨(R u36 Z2664 36),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3514,(R (R Z7085 u24 24) u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R Z7285 u82 82),(R u65 Z115 65)⟩,⟨Z967,Z4894,Z967,Z967⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5737 u42 42) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 Z2888 104),Z6566,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4180,(R (R Z7509 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1167,Z5202,Z1167,Z1167⟩,⟨Z2248,Z5979,Z2248,Z2248⟩,⟨(R u127 Z3153 127),(R Z6756 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4406 u90 90),Z7649,(R u76 Z604 76)⟩,⟨Z1394,Z5341,Z1394,Z1394⟩,⟨(R u49 Z2524 49),Z6163,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R Z6914 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4703 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z7127 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3842,(R (R Z7316 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1006,Z5072,Z1006,Z1006⟩,⟨(R u104 Z2007 104),(R (R (R Z5821 u42 42) u106 106) u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z6616,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4234,(R (R Z7529 u24 24) u88 88),(R u104 Z394 104)⟩,⟨Z1277,(R Z5231 u90 90),Z1277,Z1277⟩,⟨Z2343,Z6015,Z2343,Z2343⟩,⟨Z3203,(R (R Z6793 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),Z4456,(R Z7693 u94 94),(R u15 Z622 15)⟩,⟨Z1447,Z5391,Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6203 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,(R (R Z6956 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z761 15),(R Z4754 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,Z6411,Z2768,Z2768⟩,⟨Z3619,(R Z7187 u82 82),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4765,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1765,(R Z5574 u90 90),Z1765,Z1765⟩,⟨(R Z2778 u38 38),(R Z6452 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,Z7331,(R u1 Z213 1)⟩,⟨(R Z1020 u82 82),Z5084,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5828,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2978,Z6656,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4246 u124 124),(R (R Z7535 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),Z5243,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,Z6030,Z2351,Z2351⟩,⟨Z3217,(R (R Z6798 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R Z7704 u94 94),(R u79 Z647 79)⟩,⟨Z1470,(R (R Z5398 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z6219 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z6979,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R Z7223 u82 82),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4795,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1832 36),(R Z5650 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2801,(R Z6503 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R Z272 u38 38),Z3886,(R (R Z7403 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1072,(R (R Z5120 u42 42) u106 106),Z1072,Z1072⟩,⟨(R Z2108 u42 42),(R (R (R Z5848 u42 42) u106 106) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3031 63),Z6691,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4292,(R (R Z7560 u24 24) u88 88),(R (R Z482 u12 12) u42 42)⟩,⟨Z1303,(R (R (R Z5296 u42 42) u106 106) u124 124),Z1303,Z1303⟩,⟨(R u102 Z2394 102),Z6094,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3244 63),(R Z6829 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R (R Z4528 u42 42) u106 106),Z7768,Z695⟩,⟨Z1506,(R Z5420 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2621 113),Z6310,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R Z7255 u82 82),(R u65 Z62 65)⟩,⟨Z948,Z4856,Z948,Z948⟩,⟨(R u102 Z1906 102),Z5706,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),Z6540,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z294,(R Z4136 u90 90),(R (R Z7496 u24 24) u88 88),Z294⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z5176 u42 42) u106 106) u124 124),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2219,Z5954,Z2219,Z2219⟩,⟨Z3093,(R Z6731 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4370 u90 90),Z7604,(R u79 Z555 79)⟩,⟨Z1366,(R Z5325 u124 124),Z1366,Z1366⟩,⟨(R Z2479 u40 40),Z6135,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),(R Z6884 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4656 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5504 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2686,(R (R Z6366 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3527,(R (R Z7093 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7291 u82 82),(R u65 Z127 65)⟩,⟨Z974,(R Z4901 u124 124),Z974,Z974⟩,⟨(R u102 Z1967 102),Z5746,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u104 Z2902 104),Z6579,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z349,Z4190,(R (R (R Z7517 u24 24) u88 88) u94 94),Z349⟩,⟨(R Z1177 u88 88),(R Z5208 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R Z5987 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4412 u90 90),Z7665,(R u76 Z609 76)⟩,⟨Z1401,Z5352,Z1401,Z1401⟩,⟨(R u113 Z2529 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z6929,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4714 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5534 u90 90),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2727 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,Z7164,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4771,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1809,(R Z5581 u90 90),Z1809,Z1809⟩,⟨(R u102 Z2787 102),Z6464,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R Z7350 u94 94),(R u65 Z227 65)⟩,⟨Z1025,(R (R Z5095 u42 42) u106 106),Z1025,Z1025⟩,⟨(R u104 Z2065 104),(R Z5835 u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2989 u42 42),Z6666,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4258 u90 90),(R (R Z7541 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1291,Z5247,Z1291,Z1291⟩,⟨(R (R Z2369 u38 38) u42 42),Z6043,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3226 u94 94),(R (R Z6803 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4488 u42 42) u106 106),(R Z7727 u94 94),(R u79 Z658 79)⟩,⟨Z1492,(R (R Z5402 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2550 49),(R Z6227 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3415,(R Z6988 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R Z7233 u82 82),(R u65 Z34 65)⟩,⟨Z887,(R (R Z4806 u42 42) u106 106),Z887,Z887⟩,⟨(R (R u36 Z1843 36) u40 40),Z5659,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u63 Z2815 63),(R Z6515 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z281,Z3986,(R (R Z7409 u24 24) u88 88),Z281⟩,⟨Z1081,Z5137,Z1081,Z1081⟩,⟨Z2125,(R (R (R Z5852 u42 42) u106 106) u124 124),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6713,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4300,(R (R Z7564 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1307,Z5303,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6107,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6836 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,Z4550,Z7795,Z704⟩,⟨Z1510,(R Z5430 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7048 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7263 u82 82),(R u65 Z68 65)⟩,⟨Z952,Z4879,Z952,Z952⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5730 u124 124),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2860,Z6551,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z315 15),Z4146,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u15 Z315 15)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5190 u124 124),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2236,(R Z5962 u82 82),Z2236,Z2236⟩,⟨Z3097,(R Z6748 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z594 76),(R Z4378 u90 90),Z7631,(R u76 Z594 76)⟩,⟨Z1376,(R Z5329 u90 90),Z1376,Z1376⟩,⟨(R u104 Z2500 104),Z6147,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3267 63),(R Z6901 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5513 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6371 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3553,Z7098,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z7305,Z139⟩,⟨Z984,(R Z5059 u90 90),Z984,Z984⟩,⟨(R u102 Z1975 102),(R Z5750 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2921 49),Z6595,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4204,(R (R (R Z7521 u24 24) u88 88) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1235,(R Z5222 u90 90),Z1235,Z1235⟩,⟨Z2318,Z5992,Z2318,Z2318⟩,⟨Z3194,Z6776,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z613 76),Z4424,Z7681,(R u76 Z613 76)⟩,⟨Z1409,(R (R Z5366 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2533 113),(R Z6186 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z6947 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1659,(R Z5541 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),(R Z4782 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),Z5604,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),Z6480,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,Z7375,(R u65 Z238 65)⟩,⟨Z1052,(R Z5107 u90 90),Z1052,Z1052⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5839 u42 42) u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6675,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4266,(R (R Z7545 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1295,Z5265,Z1295,Z1295⟩,⟨Z2377,(R Z6059 u94 94),Z2377,Z2377⟩,⟨(R u63 Z3233 63),Z6813,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4496,Z7736,Z671⟩,⟨(R Z1496 u94 94),Z5412,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2570 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R Z7243 u82 82) u94 94),(R u1 Z38 1)⟩,⟨Z922,(R (R (R Z4819 u42 42) u90 90) u106 106),Z922,Z922⟩,⟨(R Z1893 u38 38),(R (R Z5680 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6527 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4024 u42 42) u106 106),(R Z7439 u94 94),(R u102 Z286 102)⟩,⟨Z1085,(R Z5146 u124 124),Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R Z5864 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3068 u124 124),(R (R Z6717 u24 24) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4308 u124 124),Z7575,(R u15 Z524 15)⟩,⟨Z1341,(R Z5308 u124 124),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6116 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6851,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,Z4632,Z7834,Z712⟩,⟨Z1514,(R (R Z5457 u42 42) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2636 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R (R Z7082 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7281 u82 82),(R u1 Z91 1)⟩,⟨Z964,(R (R Z4886 u42 42) u106 106),Z964,Z964⟩,⟨(R u102 Z1959 102),(R (R Z5734 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6559,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z4172,(R (R Z7506 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1142,Z5196,Z1142,Z1142⟩,⟨Z2241,(R (R Z5974 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4396 u42 42) u90 90) u106 106),(R Z7642 u94 94),(R u76 Z601 76)⟩,⟨Z1390,(R Z5336 u90 90),Z1390,Z1390⟩,⟨(R u49 Z2511 49),Z6156,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z6908 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4684,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1606,(R Z5520 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2701 49),(R (R Z6382 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3566,(R Z7107 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3830,(R (R Z7310 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R Z995 u24 24),Z5069,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z5818 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),Z6611,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4224,(R (R Z7526 u24 24) u88 88),(R u104 Z383 104)⟩,⟨Z1259,(R (R (R Z5228 u42 42) u90 90) u106 106),Z1259,Z1259⟩,⟨Z2339,Z6006,Z2339,Z2339⟩,⟨Z3199,Z6783,Z3199,Z3199⟩⟩,⟨⟨(R u76 Z617 76),Z4450,Z7686,(R u76 Z617 76)⟩,⟨(R u76 Z1428 76),Z5370,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2537 113),(R Z6196 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R (R Z6951 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R Z4732 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5565 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z6404,Z2750,Z2750⟩,⟨Z3616,(R Z7184 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R (R Z7216 u82 82) u94 94),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4788,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1822 36),(R (R Z5625 u42 42) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2796 102),Z6490,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z258,Z3879,(R (R Z7399 u24 24) u88 88),Z258⟩,⟨Z1059,(R Z5111 u90 90),Z1059,Z1059⟩,⟨Z2102,(R (R Z5844 u42 42) u106 106),Z2102,Z2102⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6683,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4284,(R (R Z7555 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1299,(R (R Z5292 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2384,Z6071,Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6819,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R Z4506 u124 124),Z7762,Z689⟩,⟨Z1502,Z5416,Z1502,Z1502⟩,⟨Z2594,Z6275,Z2594,Z2594⟩,⟨Z3460,Z7028,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R Z7248 u82 82),(R u1 Z42 1)⟩,⟨Z938,Z4827,Z938,Z938⟩,⟨(R u102 Z1899 102),(R (R Z5692 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z6535,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z290,Z4124,Z7458,Z290⟩,⟨Z1095,Z5168,Z1095,Z1095⟩,⟨Z2191,Z5870,Z2191,Z2191⟩,⟨Z3086,Z6722,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4344 u42 42) u106 106),Z7593,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1357,(R Z5313 u90 90),Z1357,Z1357⟩,⟨(R Z2475 u40 40),(R Z6128 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3258 127),Z6877,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4646,Z7850,(R Z720 u94 94)⟩,⟨Z1518,(R (R Z5488 u42 42) u106 106),Z1518,Z1518⟩,⟨Z2665,(R (R Z6361 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3517,(R (R Z7086 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R Z7286 u82 82),(R u65 Z116 65)⟩,⟨Z969,(R Z4896 u124 124),Z969,Z969⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5741 u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 Z2891 104),Z6568,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4182 u124 124),(R (R Z7510 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1168,Z5204,Z1168,Z1168⟩,⟨(R u36 Z2250 36),Z5980,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3154 127),(R Z6759 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4408 u90 90),Z7655,(R u76 Z605 76)⟩,⟨Z1395,Z5344,Z1395,Z1395⟩,⟨(R u113 Z2525 113),Z6164,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z6915 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4706,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),(R Z5527 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2712 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3578,Z7136,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3847,(R (R Z7317 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1016,(R Z5074 u90 90),Z1016,Z1016⟩,⟨(R u104 Z2009 104),(R (R Z5822 u42 42) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),Z6619,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4238,(R (R Z7530 u24 24) u88 88),(R u104 Z397 104)⟩,⟨Z1280,(R Z5232 u90 90),Z1280,Z1280⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨Z3208,(R (R Z6794 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z630 15),Z4460,(R Z7694 u94 94),(R u15 Z630 15)⟩,⟨Z1452,Z5393,Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z6204 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R (R Z6957 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z762 15),Z4755,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5569 u42 42) u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),Z6420,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4766 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1770 36),(R Z5576 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2779 u38 38),Z6455,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7332 u94 94),(R u65 Z221 65)⟩,⟨(R Z1021 u88 88),(R Z5086 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5829,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2986 u42 42),Z6659,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4248 u124 124),(R (R Z7536 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1287,Z5244,Z1287,Z1287⟩,⟨Z2352,(R Z6035 u82 82),Z2352,Z2352⟩,⟨Z3220,(R (R Z6800 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R Z7723 u94 94),(R u79 Z648 79)⟩,⟨Z1471,(R (R Z5399 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z6220 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z6980,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R Z7224 u82 82),(R u65 Z30 65)⟩,⟨Z875,Z4796,Z875,Z875⟩,⟨(R u36 Z1833 36),(R Z5652 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2806,(R Z6504 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z273 u38 38),Z3907,(R (R Z7406 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1074,Z5126,Z1074,Z1074⟩,⟨Z2109,(R (R Z5849 u42 42) u106 106),Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z6695,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4294,(R (R Z7561 u24 24) u88 88),(R (R Z483 u12 12) u42 42)⟩,⟨Z1304,(R (R Z5297 u42 42) u106 106),Z1304,Z1304⟩,⟨(R Z2397 u106 106),Z6095,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R Z6830 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,Z4534,Z7771,Z696⟩,⟨Z1507,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2622 113),Z6311,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z7040 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7256 u82 82),(R u65 Z63 65)⟩,⟨Z949,(R Z4857 u124 124),Z949,Z949⟩,⟨(R u102 Z1907 102),(R Z5707 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2852 127),Z6546,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z4138,(R (R Z7498 u24 24) u88 88),Z300⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5177 u42 42) u106 106),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2223,Z5956,Z2223,Z2223⟩,⟨Z3094,(R (R Z6734 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),(R Z4372 u90 90),Z7624,(R u79 Z556 79)⟩,⟨Z1369,Z5326,Z1369,Z1369⟩,⟨(R u104 Z2491 104),Z6136,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3264,(R (R Z6887 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4657 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5508 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6367 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3531,(R (R Z7094 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,(R Z7292 u82 82),(R u65 Z128 65)⟩,⟨Z978,Z4902,Z978,Z978⟩,⟨(R u102 Z1968 102),Z5747,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2907 u88 88),Z6581,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z353,Z4192,(R (R (R Z7518 u24 24) u88 88) u94 94),Z353⟩,⟨(R Z1179 u88 88),Z5211,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,(R Z5988 u94 94),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6767,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4418 u90 90),Z7666,(R u76 Z610 76)⟩,⟨Z1403,(R (R Z5356 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2530 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4716 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z5535 u42 42) u90 90) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,Z7166,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4773,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1812 u100 100),(R Z5583 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2788,Z6471,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R Z7351 u94 94),(R u65 Z232 65)⟩,⟨Z1046,(R Z5102 u90 90),Z1046,Z1046⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5836,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2990 u42 42),Z6667,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4260 u90 90),(R (R Z7542 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1292,Z5254,Z1292,Z1292⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6046 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3227 u94 94),(R (R Z6804 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4490,(R Z7728 u94 94),(R u79 Z659 79)⟩,⟨Z1493,Z5404,Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R Z6228 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,Z6992,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3704,(R Z7235 u82 82),Z35⟩,⟨Z888,(R Z4813 u90 90),Z888,Z888⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6516 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3994 u90 90),(R (R Z7410 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1082,(R (R Z5141 u42 42) u106 106),Z1082,Z1082⟩,⟨Z2128,Z5853,Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R Z6714 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4302,(R (R Z7565 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1308,Z5304,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6110,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6838 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R (R Z4622 u42 42) u106 106),Z7808,Z706⟩,⟨Z1511,Z5432,Z1511,Z1511⟩,⟨(R u113 Z2633 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R Z7050 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7264 u82 82),(R u65 Z70 65)⟩,⟨Z960,(R (R Z4883 u42 42) u106 106),Z960,Z960⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5731,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2880 u40 40),Z6552,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z4160,(R (R Z7502 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5192 u124 124),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2237,(R Z5963 u82 82),Z2237,Z2237⟩,⟨Z3124,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z595 76),(R Z4390 u90 90),(R Z7638 u94 94),(R u76 Z595 76)⟩,⟨Z1382,(R Z5332 u90 90),Z1382,Z1382⟩,⟨Z2503,Z6148,Z2503,Z2503⟩,⟨(R u63 Z3268 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4672 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6372 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3555,Z7102,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R (R Z7307 u24 24) u88 88),Z141⟩,⟨Z985,Z5060,Z985,Z985⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6596,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4206,(R (R Z7522 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1236,(R Z5223 u90 90),Z1236,Z1236⟩,⟨Z2319,Z5996,Z2319,Z2319⟩,⟨Z3195,Z6777,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z614 76),Z4426,Z7682,(R u76 Z614 76)⟩,⟨Z1412,Z5367,Z1412,Z1412⟩,⟨(R u113 Z2534 113),(R Z6188 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),Z4726,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7175 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z22 65)⟩,⟨Z811,Z4783,Z811,Z811⟩,⟨Z1817,Z5605,Z1817,Z1817⟩,⟨(R u102 Z2793 102),Z6482,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7392,(R u65 Z239 65)⟩,⟨Z1053,(R (R (R Z5108 u42 42) u90 90) u106 106),Z1053,Z1053⟩,⟨Z2083,(R (R Z5840 u42 42) u106 106),Z2083,Z2083⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6676,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4268,(R (R Z7552 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1296,(R Z5266 u124 124),Z1296,Z1296⟩,⟨Z2378,Z6062,Z2378,Z2378⟩,⟨(R u63 Z3234 63),Z6815,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z682,Z4498,Z7740,Z682⟩,⟨(R Z1497 u94 94),(R Z5413 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2572 113),Z6255,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,Z7006,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R (R Z7244 u82 82) u94 94),(R u1 Z39 1)⟩,⟨Z924,(R Z4822 u90 90),Z924,Z924⟩,⟨(R Z1894 u38 38),Z5686,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6528 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z287,Z4032,(R Z7443 u94 94),Z287⟩,⟨Z1086,Z5147,Z1086,Z1086⟩,⟨(R Z2134 u106 106),Z5865,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3075,Z6719,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z531 15),Z4310,Z7577,(R u15 Z531 15)⟩,⟨Z1343,Z5309,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6118,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6855,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,Z4636,Z7843,Z715⟩,⟨Z1515,(R Z5462 u124 124),Z1515,Z1515⟩,⟨Z2645,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2645,Z2645⟩,⟨Z3501,(R (R Z7083 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R Z7283 u82 82),(R u1 Z92 1)⟩,⟨Z965,(R (R (R Z4887 u42 42) u106 106) u124 124),Z965,Z965⟩,⟨(R u102 Z1960 102),(R (R Z5735 u42 42) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6562,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z4174,(R (R Z7507 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R Z1153 u24 24),Z5197,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,(R (R Z5975 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z6754 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4400 u90 90),Z7643,(R u76 Z602 76)⟩,⟨Z1392,(R Z5337 u90 90),Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z6159,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z6912 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1627 u24 24),(R Z5521 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2705 49),(R (R Z6383 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,Z7115,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3831,(R (R Z7314 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1004,Z5070,Z1004,Z1004⟩,⟨(R u104 Z2004 104),(R (R Z5819 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),Z6612,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4226 u42 42) u106 106),(R (R Z7527 u24 24) u88 88),(R u104 Z386 104)⟩,⟨Z1273,(R Z5229 u90 90),Z1273,Z1273⟩,⟨Z2340,Z6007,Z2340,Z2340⟩,⟨Z3200,Z6784,Z3200,Z3200⟩⟩,⟨⟨Z618,Z4452,(R Z7688 u94 94),Z618⟩,⟨(R u76 Z1437 76),(R Z5371 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2538 113),(R Z6199 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R (R Z6954 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),Z4751,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z6408 u94 94),Z2753,Z2753⟩,⟨Z3617,(R Z7185 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R Z7217 u82 82),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4791,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1826 36),(R (R Z5635 u42 42) u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2797,(R Z6495 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z261,Z3880,(R (R (R Z7400 u24 24) u88 88) u94 94),Z261⟩,⟨Z1063,(R Z5112 u90 90),Z1063,Z1063⟩,⟨(R Z2104 u42 42),(R (R (R Z5845 u42 42) u106 106) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,Z6684,Z3018,Z3018⟩⟩,⟨⟨Z455,(R (R Z4286 u42 42) u106 106),(R (R Z7557 u24 24) u88 88),Z455⟩,⟨Z1300,(R (R Z5293 u42 42) u106 106),Z1300,Z1300⟩,⟨(R u102 Z2388 102),Z6084,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),Z6820,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,(R Z4508 u124 124),Z7765,Z690⟩,⟨Z1503,(R Z5417 u124 124),Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6283,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z7030,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,(R Z7252 u82 82),(R u1 Z43 1)⟩,⟨Z940,(R Z4836 u124 124),Z940,Z940⟩,⟨(R u102 Z1900 102),Z5697,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4126,(R (R Z7489 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1096,(R (R Z5173 u42 42) u106 106),Z1096,Z1096⟩,⟨Z2214,(R Z5871 u124 124),Z2214,Z2214⟩,⟨Z3087,Z6726,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4352,Z7596,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1362,Z5316,Z1362,Z1362⟩,⟨(R Z2476 u40 40),Z6130,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3259 127),Z6878,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4648,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1519,(R (R Z5490 u42 42) u106 106),Z1519,Z1519⟩,⟨(R u36 Z2666 36),(R (R Z6362 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3521,(R (R Z7090 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7287 u82 82),(R u65 Z117 65)⟩,⟨Z970,Z4898,Z970,Z970⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5742,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2896,Z6571,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z343 79),(R Z4184 u124 124),(R (R Z7511 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1171,Z5205,Z1171,Z1171⟩,⟨(R u36 Z2259 36),Z5982,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3162 127),(R Z6760 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4409 u90 90),Z7657,(R u76 Z606 76)⟩,⟨Z1396,(R (R Z5345 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u113 Z2526 113),Z6166,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z6917,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),(R Z5528 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2717 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3579,Z7140,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3848,(R (R Z7318 u24 24) u88 88),Z194⟩,⟨(R (R Z1017 u82 82) u88 88),Z5076,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2010 104),Z5823,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),Z6623,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4240,(R (R Z7531 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R Z1282 u90 90),(R Z5234 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,Z6019,Z2345,Z2345⟩,⟨Z3209,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),(R Z4462 u124 124),(R Z7696 u94 94),(R u15 Z634 15)⟩,⟨Z1464,(R Z5395 u124 124),Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z6212 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R (R Z6958 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z766 15),Z4756,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,(R (R (R (R Z5570 u42 42) u90 90) u106 106) u124 124),Z1712,Z1712⟩,⟨Z2775,Z6432,Z2775,Z2775⟩,⟨Z3632,(R (R Z7191 u82 82) u94 94),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z4767,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1783,(R Z5577 u90 90),Z1783,Z1783⟩,⟨Z2781,Z6459,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3862,Z7340,(R u65 Z225 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5087,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5833 u124 124),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2987,Z6660,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z424 1),Z4250,(R (R Z7537 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1289,(R Z5245 u124 124),Z1289,Z1289⟩,⟨Z2358,(R Z6036 u82 82),Z2358,Z2358⟩,⟨Z3224,(R (R Z6801 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),Z4482,(R Z7724 u94 94),(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5400 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2548 49),(R Z6222 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,Z6981,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,(R Z7226 u82 82),(R u65 Z31 65)⟩,⟨Z885,(R Z4797 u124 124),Z885,Z885⟩,⟨(R u36 Z1834 36),Z5655,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2811 63),(R Z6510 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z276,Z3978,(R (R Z7407 u24 24) u88 88),Z276⟩,⟨Z1075,Z5127,Z1075,Z1075⟩,⟨Z2121,(R (R (R Z5850 u42 42) u106 106) u124 124),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6703,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4296,(R (R Z7562 u24 24) u88 88),(R Z484 u42 42)⟩,⟨Z1305,Z5299,Z1305,Z1305⟩,⟨Z2401,(R Z6103 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6834 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4542,Z7788,Z697⟩,⟨Z1508,(R Z5427 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2623 113),Z6319,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z7043 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7260 u82 82),(R u65 Z65 65)⟩,⟨Z950,Z4858,Z950,Z950⟩,⟨Z1923,(R (R Z5725 u42 42) u106 106),Z1923,Z1923⟩,⟨Z2855,Z6547,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z4140,(R (R Z7499 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5178,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2224,Z5959,Z2224,Z2224⟩,⟨Z3095,Z6735,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z557 79),(R Z4374 u90 90),Z7626,(R u79 Z557 79)⟩,⟨Z1371,(R Z5327 u90 90),Z1371,Z1371⟩,⟨(R u104 Z2497 104),Z6139,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3265 63),Z6896,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4660 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5509 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2695 u124 124),(R (R Z6368 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3536,(R Z7096 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R (R Z7293 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z979,(R Z4903 u124 124),Z979,Z979⟩,⟨(R u102 Z1969 102),(R Z5748 u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2912,Z6588,Z2912,Z2912⟩⟩,⟨⟨Z364,(R Z4198 u90 90),(R (R (R Z7519 u24 24) u88 88) u94 94),Z364⟩,⟨(R Z1180 u88 88),(R (R Z5215 u42 42) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2301,Z5990,Z2301,Z2301⟩,⟨Z3175,(R Z6768 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z611 76),(R Z4420 u90 90),Z7678,(R u76 Z611 76)⟩,⟨Z1405,Z5362,Z1405,Z1405⟩,⟨(R u113 Z2531 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3316 u124 124),(R Z6935 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4718,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5538 u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2733 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3596,Z7171,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4777 u42 42) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1813 u100 100),(R Z5585 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2789 102),Z6474,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R Z7352 u94 94),(R u65 Z233 65)⟩,⟨Z1048,(R Z5103 u90 90),Z1048,Z1048⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5837 u124 124),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2991 u42 42),Z6668,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4262,(R (R Z7543 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1293,(R (R Z5261 u42 42) u106 106),Z1293,Z1293⟩,⟨(R Z2372 u38 38),(R (R Z6047 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3228 u94 94),(R (R Z6805 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,(R Z7729 u94 94),(R u79 Z660 79)⟩,⟨(R Z1494 u94 94),(R Z5406 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2568 113),(R Z6232 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,Z6996,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R Z7236 u82 82),(R u1 Z36 1)⟩,⟨Z889,(R Z4815 u90 90),Z889,Z889⟩,⟨Z1885,(R Z5661 u124 124),Z1885,Z1885⟩,⟨(R u63 Z2823 63),(R Z6519 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z283 102),Z4002,(R Z7412 u94 94),(R u102 Z283 102)⟩,⟨Z1083,Z5143,Z1083,Z1083⟩,⟨(R Z2130 u106 106),(R Z5860 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),Z6715,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4304,(R (R Z7566 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1310,(R Z5305 u124 124),Z1310,Z1310⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6114 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6843,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R (R Z4624 u42 42) u106 106),Z7809,Z708⟩,⟨Z1512,(R Z5441 u124 124),Z1512,Z1512⟩,⟨(R u113 Z2634 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7052 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,(R Z7267 u82 82),(R Z87 u82 82)⟩,⟨Z961,(R (R Z4884 u42 42) u106 106),Z961,Z961⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5732 u42 42) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6555,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4164 u42 42) u106 106),(R (R Z7503 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1129,(R Z5194 u90 90),Z1129,Z1129⟩,⟨Z2238,(R Z5964 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z6751 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4392 u90 90),(R Z7639 u94 94),(R u76 Z599 76)⟩,⟨Z1388,(R (R (R Z5333 u42 42) u90 90) u106 106),Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z6151,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z6904 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4676,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5516 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6378 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3828,(R (R Z7308 u24 24) u88 88),(R u36 Z160 36)⟩,⟨Z986,Z5062,Z986,Z986⟩,⟨(R Z1999 u40 40),(R Z5752 u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2940 113),Z6607,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4208,(R (R Z7523 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1242,(R Z5224 u90 90),Z1242,Z1242⟩,⟨Z2327,Z5999,Z2327,Z2327⟩,⟨Z3196,(R (R Z6779 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4442 u42 42) u106 106),Z7683,(R u76 Z615 76)⟩,⟨Z1425,Z5368,Z1425,Z1425⟩,⟨(R u113 Z2535 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3322,(R (R Z6949 u24 24) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z753 79),Z4728,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7176 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4785 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1820 36),(R Z5606 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2794,Z6483,Z2794,Z2794⟩⟩,⟨⟨Z244,Z3876,Z7393,Z244⟩,⟨Z1057,(R Z5109 u90 90),Z1057,Z1057⟩,⟨Z2095,(R (R (R Z5841 u42 42) u106 106) u124 124),Z2095,Z2095⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6678,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4270,(R (R Z7553 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1297,Z5267,Z1297,Z1297⟩,⟨(R u102 Z2382 102),Z6063,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),Z6817,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z686,Z4502,Z7759,Z686⟩,⟨Z1499,Z5414,Z1499,Z1499⟩,⟨(R u113 Z2573 113),Z6264,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,Z7013,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R (R Z7245 u82 82) u94 94),(R u1 Z40 1)⟩,⟨Z934,(R Z4823 u90 90),Z934,Z934⟩,⟨(R Z1896 u38 38),(R (R Z5690 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6532 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4046,Z7444,(R u102 Z288 102)⟩,⟨Z1093,(R (R Z5165 u42 42) u106 106),Z1093,Z1093⟩,⟨Z2135,(R Z5866 u124 124),Z2135,Z2135⟩,⟨Z3084,(R Z6720 u94 94),Z3084,Z3084⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4312,(R Z7583 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1355,(R Z5310 u124 124),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6123,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6859,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4640,Z7845,(R Z718 u94 94)⟩,⟨Z1516,(R (R Z5481 u42 42) u106 106),Z1516,Z1516⟩,⟨Z2647,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2647,Z2647⟩,⟨Z3510,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R Z7284 u82 82),(R u1 Z104 1)⟩,⟨Z966,(R (R Z4888 u42 42) u106 106),Z966,Z966⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5736 u42 42) u106 106) u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2886,Z6563,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z335 79),Z4176,(R (R Z7508 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),(R (R Z5201 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z2247 36),(R (R Z5976 u24 24) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3152 127),(R Z6755 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4402 u90 90),Z7647,(R u76 Z603 76)⟩,⟨Z1393,(R Z5339 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z6162,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z6913 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),(R Z5524 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3574,(R Z7123 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3832,(R (R Z7315 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1005,(R Z5071 u124 124),Z1005,Z1005⟩,⟨(R u104 Z2006 104),(R (R Z5820 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),Z6615,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4228 u42 42) u106 106),(R (R Z7528 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1274,(R Z5230 u90 90),Z1274,Z1274⟩,⟨Z2342,Z6011,Z2342,Z2342⟩,⟨Z3201,Z6790,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4454,(R Z7692 u94 94),(R u15 Z621 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5372,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2539 113),(R Z6200 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3372,(R (R Z6955 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z4753,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,Z6410,Z2764,Z2764⟩,⟨Z3618,(R Z7186 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R Z7218 u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4793,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1827 36),(R (R (R Z5636 u42 42) u106 106) u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u102 Z2798 102),(R Z6496 u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R (R Z7401 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1070,(R Z5114 u90 90),Z1070,Z1070⟩,⟨(R Z2105 u42 42),(R (R Z5846 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),Z6686,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R (R Z4288 u42 42) u106 106),(R (R Z7558 u24 24) u88 88),Z459⟩,⟨Z1301,(R (R Z5294 u42 42) u106 106),Z1301,Z1301⟩,⟨(R u102 Z2389 102),Z6087,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3241 63),Z6824,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z4510,Z7766,Z691⟩,⟨Z1504,(R Z5418 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6287,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,Z7034,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R Z7253 u82 82),(R u1 Z44 1)⟩,⟨Z941,(R (R Z4852 u42 42) u106 106),Z941,Z941⟩,⟨(R u102 Z1901 102),(R Z5700 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),Z6538,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4128,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u102 Z292 102)⟩,⟨(R Z1100 u24 24),(R (R Z5174 u42 42) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2217,(R Z5872 u124 124),Z2217,Z2217⟩,⟨Z3091,Z6727,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z550 79),Z4360,Z7600,(R u79 Z550 79)⟩,⟨Z1363,(R (R Z5320 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2477,Z6131,Z2477,Z2477⟩,⟨(R u127 Z3260 127),Z6881,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4650 u42 42) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1520,(R (R Z5491 u42 42) u106 106),Z1520,Z1520⟩,⟨(R u36 Z2667 36),(R (R Z6363 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3524,(R (R Z7091 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3808,(R Z7289 u82 82),(R u65 Z118 65)⟩,⟨Z972,(R Z4899 u124 124),Z972,Z972⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5744,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 Z2897 104),Z6572,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u79 Z344 79)⟩,⟨Z1174,(R Z5206 u124 124),Z1174,Z1174⟩,⟨(R u76 Z2275 76),Z5983,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3163 127),(R Z6761 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4410 u90 90),Z7662,(R u76 Z607 76)⟩,⟨Z1398,Z5348,Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4710,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1651,(R Z5529 u90 90),Z1651,Z1651⟩,⟨(R u49 Z2719 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7144,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R (R Z7319 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5077,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2022,Z5824,Z2022,Z2022⟩,⟨(R u113 Z2958 113),Z6624,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4242,(R (R Z7533 u24 24) u88 88),Z406⟩,⟨(R Z1283 u90 90),Z5236,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6023,Z2347,Z2347⟩,⟨Z3214,(R (R Z6796 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),(R Z4464 u124 124),(R Z7700 u94 94),(R u79 Z645 79)⟩,⟨Z1465,Z5396,Z1465,Z1465⟩,⟨(R u49 Z2544 49),(R Z6215 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z6971 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z767 15),Z4757,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5571 u42 42) u90 90) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2776 u38 38),Z6436,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3635,(R Z7197 u82 82),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33246 ok33246)
