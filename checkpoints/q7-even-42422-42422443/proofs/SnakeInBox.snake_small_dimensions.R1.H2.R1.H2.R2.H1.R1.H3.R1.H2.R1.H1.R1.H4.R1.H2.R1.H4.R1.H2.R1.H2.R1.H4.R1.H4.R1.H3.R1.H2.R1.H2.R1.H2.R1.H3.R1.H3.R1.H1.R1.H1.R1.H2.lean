import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34114 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 7748434233061047418900) (lf 90117)) (node (lf 1826971) (lf 1135024766928781398) (lf 118760812396604) (lf 1826971)) (node (lf 8781650092016033906830) (lf 963886880033259604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 1062957271447494724) (lf 16175194287) (lf 16175194287))) (node (node (lf 92918464454791) (lf 3187075) (lf 108856349163556) (lf 92918464454791)) (node (lf 31339370061833) (lf 783705508053106704) (lf 9003056058540317540434) (lf 31339370061833)) (node (lf 119311441748167) (lf 9298167936022699835476) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 8559919828922833928200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 119859854393368) (lf 1044926379995136038) (lf 1187857)) (node (lf 12416606357) (lf 116556286296088) (lf 12416606357) (lf 12416606357)) (node (lf 17248821465) (lf 1098955282677751820) (lf 17248821465) (lf 17248821465)) (node (lf 1007735) (lf 909801896486076424) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 131954482970736) (lf 111056849027120) (lf 14429905047)) (node (lf 614467) (lf 954857690277511208) (lf 614467) (lf 614467)) (node (lf 7047258153) (lf 1044957720237375526) (lf 7047258153) (lf 7047258153)) (node (lf 3440925) (lf 1062926485121531916) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3408215) (lf 118757188403220) (lf 1597575)) (node (lf 1843361) (lf 756683904919994384) (lf 7453376426261984362564) (lf 1843361)) (node (lf 63228026183699) (lf 1135039059036438640) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323209264) (lf 945866978798223434) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10403029131) (lf 107212852977692) (lf 1062950674377408548) (lf 10403029131)) (node (lf 32438747488267) (lf 963856087935844376) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034163412) (lf 666607518017028104) (lf 15034163412) (lf 15034163412)) (node (lf 13872528070710259515496) (lf 882780298319003656) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720655664502898824) (lf 878304192388087836) (lf 7305793452179133595690) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 8264898035527627112476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 1004413777510744084) (lf 1990887) (lf 1990887)) (node (lf 1153058960071049438) (lf 891787499184635912) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 3959644179) (lf 1008901984982138926) (lf 1099005860212703280) (lf 3959644179)) (node (lf 127008023109831) (lf 7822239234749645635624) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 122608834625584) (lf 8255283307) (lf 8255283307)) (node (lf 3211559) (lf 972886380558991372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 9002902902068126203924) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 8043483056850111528976) (lf 1098986069003305028) (lf 88859811084653856798556166)) (node (lf 8929206034056095482002) (lf 8855392014166615818286) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1062964968028889170) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720907) (lf 94567663951888) (lf 14496268324) (lf 86321394720907)) (node (lf 15839109290) (lf 102266124582936) (lf 15839109290) (lf 15839109290)) (node (lf 999919527894007962) (lf 122604674056200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846315739) (lf 7305676339897124077576) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 837761900606865448) (lf 97862709297200) (lf 14161436819)) (node (lf 1515703) (lf 8264925057125391384604) (lf 1515703) (lf 1515703)) (node (lf 7315693605) (lf 14965669924) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 8707908112678497615880) (lf 3227907) (lf 3227907))) (node (node (lf 33537050976269) (lf 1008913531129298998) (lf 8560172056890246201400) (lf 33537050976269)) (node (lf 58829979639883) (lf 9298113868637915480104) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 97862910967858) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277107) (lf 81367081975828) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 91262686642212) (lf 11208302727)) (node (lf 26940786663461) (lf 783720902826508304) (lf 1098987168514932806) (lf 26940786663461)) (node (lf 117112149942421) (lf 1008908579166224442) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681444) (lf 134148203970623) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 1135014318145765392) (lf 7453313359374526644262) (lf 5301739535)) (node (lf 1071952929991475342) (lf 954863182198259736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12839492374438441861148) (lf 76972189777932) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 1098953083654111240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14295474325) (lf 95669054717987) (lf 134148203708464) (lf 14295474325)) (node (lf 137451504287898) (lf 963856090218020892) (lf 137451504287898) (lf 137451504287898)) (node (lf 6912794663) (lf 129757338239012) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 76971988254732) (lf 3440913) (lf 3440913))) (node (node (lf 87971467526284) (lf 1008919579315667022) (lf 1062968271664152632) (lf 87971467526284)) (node (lf 15906463885) (lf 954858790057574446) (lf 15906463885) (lf 15906463885)) (node (lf 16175177901) (lf 122609640030268) (lf 16175177901) (lf 16175177901)) (node (lf 3195205) (lf 8707610881700160389140) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 7305739396888977145876) (lf 155655)) (node (lf 999887088542466190) (lf 119859854639194) (lf 118761349333052) (lf 999887088542466190)) (node (lf 16175079631) (lf 116559776251988) (lf 16175079631) (lf 16175079631)) (node (lf 16040911023) (lf 909835982755938374) (lf 16040911023) (lf 16040911023))) (node (node (lf 756683911430455428) (lf 3416479) (lf 6174408740) (lf 756683911430455428)) (node (lf 89464347826477860678582280) (lf 8855274904083629555728) (lf 1099005866923688040) (lf 89464347826477860678582280)) (node (lf 119311441649815) (lf 8855446081551400173658) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 7231790284410349322248) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175837705) (lf 10939727896) (lf 882798990016774186) (lf 26939175837705)) (node (lf 12349489300) (lf 1135026961187029016) (lf 12349489300) (lf 12349489300)) (node (lf 843877) (lf 747678908379611156) (lf 843877) (lf 843877)) (node (lf 909407) (lf 1044909887320457224) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 138551552737404) (lf 115454895603760) (lf 31337759285257)) (node (lf 1663171) (lf 1080958479844114472) (lf 1663171) (lf 1663171)) (node (lf 8121032745) (lf 1099000915765919782) (lf 8121032745) (lf 8121032745)) (node (lf 3359007) (lf 7453313345080875483148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1098959680723976212) (lf 1335443)) (node (lf 352291) (lf 837748699420622864) (lf 9002902928456405270596) (lf 352291)) (node (lf 102158438020455122562727954) (lf 8264961095818015064110) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194345) (lf 111057050501194) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 107214597963811) (lf 127550328635428) (lf 11476885643)) (node (lf 96218878664843) (lf 1134992876326060056) (lf 96218878664843) (lf 96218878664843)) (node (lf 67626206978123) (lf 747672311309844488) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259417144) (lf 1044909887320260616) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 9002893906963499352106) (lf 3422724115)) (node (lf 135802102669479) (lf 783720903631814684) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925315) (lf 122610043224084) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 909801897694150664) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 1080959575597277230) (lf 9002893911361545863218) (lf 12550643867)) (node (lf 1035945575865442498) (lf 819747499211669544) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 109412288176133265261412394) (lf 6376095792) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424553) (lf 9002902897670079692812) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 9002920916466635718676) (lf 13221568645)) (node (lf 127005338443943) (lf 774711504548462608) (lf 972888583474593862) (lf 127005338443943)) (node (lf 51132995624981) (lf 9298167915131978907694) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 14496292956) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 783715955024183312) (lf 127550328897572) (lf 9731940485)) (node (lf 1433647) (lf 119858310889496) (lf 1433647) (lf 1433647)) (node (lf 53332555817045) (lf 666609717040283660) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 8560054936911655288840) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496389) (lf 981891932425502760) (lf 891813885987192880) (lf 15944596496389)) (node (lf 1531963) (lf 8264961085922410414108) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 108858027065380) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 666609714691473420) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 927848738104918074) (lf 891813887463702584) (lf 85835946946058649289785356)) (node (lf 12175328519691862294538) (lf 8265123222106065813544) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441600868458) (lf 1099000916571226162) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424567) (lf 909808493555646484) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 909818389160312868) (lf 11208417415)) (node (lf 31339370061863) (lf 954857688666898448) (lf 118760812544074) (lf 31339370061863)) (node (lf 134704738771093) (lf 8043744299713359953998) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936103172250566740) (lf 1099005860212703295) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301723143) (lf 13087637528) (lf 118758396362790) (lf 5301723143)) (node (lf 62125695639569) (lf 1135007169977434136) (lf 62125695639569) (lf 62125695639569)) (node (lf 778327) (lf 1004411577950584844) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 828737102253850632) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677910035) (lf 100067102187574) (lf 118760409694256) (lf 1677910035)) (node (lf 1423205656064114716) (lf 981870488727535644) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638257831) (lf 882796792805621798) (lf 15638257831) (lf 15638257831)) (node (lf 3391763) (lf 747674510131773452) (lf 3391763) (lf 3391763))) (node (node (lf 221199) (lf 963886881576763476) (lf 1098979471933538360) (lf 221199)) (node (lf 15906414733) (lf 1135002775152721966) (lf 15906414733) (lf 15906414733)) (node (lf 9298240007368016167084) (lf 129757338239036) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342661) (lf 7453250299084138692628) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 828743701471100948) (lf 1106053)) (node (lf 6509830173) (lf 123156242038880) (lf 14496268348) (lf 6509830173)) (node (lf 1843345) (lf 1135024765385277526) (lf 1843345) (lf 1843345)) (node (lf 62129856946281) (lf 122610043633734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3359103) (lf 118759201587236) (lf 1138699)) (node (lf 128105521160329) (lf 9298167898639304491024) (lf 128105521160329) (lf 128105521160329)) (node (lf 9076798002144061571222) (lf 1135026961187274842) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 666607517815701512) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872716) (lf 878294296783290396) (lf 7231925411090868355114) (lf 10035244966473436872716)) (node (lf 16376021140) (lf 131949449314328) (lf 16376021140) (lf 16376021140)) (node (lf 942187) (lf 81368088805396) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 7748515291257270468616) (lf 2105591) (lf 2105591))) (node (node (lf 10330428896601853558792) (lf 878304193596047406) (lf 14496268336) (lf 10330428896601853558792)) (node (lf 15369674949) (lf 6862972514117985091624) (lf 15369674949) (lf 15369674949)) (node (lf 131957033582820) (lf 93464864456746) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522847) (lf 8707691942095406694412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3244381) (lf 882786896999645204) (lf 872488965)) (node (lf 1466531) (lf 981863889643962384) (lf 945863680062013508) (lf 1466531)) (node (lf 118211795902611) (lf 8264979110216524578862) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 1062972121162809418) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 13087211555) (lf 1044942872669356068) (lf 1155085)) (node (lf 129205167055019) (lf 837761893560287256) (lf 129205167055019) (lf 129205167055019)) (node (lf 104576584825608357357961242) (lf 882780300131205128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 6789149491433807593480) (lf 8389615723) (lf 8389615723))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 972888581595545642) (lf 10134659219)) (node (lf 1107986675685277846) (lf 954857689472204828) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8929278100447367282850) (lf 1062930883168165908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 8560235080896750436360) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 1135002774548742190) (lf 101161244262456) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 7822347321140702724136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 134148203995184) (lf 15906726059) (lf 15906726059)) (node (lf 3260715) (lf 972892977628856332) (lf 3260715) (lf 3260715)))) (node (node (node (lf 882786900221427845) (lf 3211625) (lf 118757188665364) (lf 882786900221427845)) (node (lf 127005875364007) (lf 7600815242275805528080) (lf 945864779573641286) (lf 127005875364007)) (node (lf 64327672045637) (lf 8264979114614571089974) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 129756868476991) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 927848735286345744) (lf 7453250308979743342630) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 138550008840216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398294557) (lf 747674510333100044) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084829) (lf 882780298319101960) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182981044251920580612) (lf 1080956280485314600) (lf 1044936275599491120) (lf 10182981044251920580612)) (node (lf 67623924949019) (lf 8043708243428550230044) (lf 67623924949019) (lf 67623924949019)) (node (lf 15906676933) (lf 115455096930340) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 8707529812508821061644) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 1008913531397734458) (lf 8707773031077955321912) (lf 85837127663781805736230924)) (node (lf 15772377291) (lf 1008898683561574440) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 122610043519032) (lf 16175177963) (lf 16175177963)) (node (lf 3440955) (lf 1044916484390027284) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1062940778772611108) (lf 1122313)) (node (lf 57728185999399) (lf 94567664648208) (lf 1098989367538188362) (lf 57728185999399)) (node (lf 1098997070630109332) (lf 1008919574282502222) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664461525) (lf 5460866824533992112136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745239183) (lf 107214597963800) (lf 7748515307749944885286) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 102262634922008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827031) (lf 118756651819020) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 7748461248061741924360) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3691175955) (lf 117659288232022) (lf 1098986069003108400) (lf 3691175955)) (node (lf 1507488) (lf 9298167905236374257692) (lf 1507488) (lf 1507488)) (node (lf 16577781927) (lf 1004413778718703654) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 828739301008605196) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 1080980471888609364) (lf 107758314094652) (lf 778255)) (node (lf 43435743043599) (lf 1135007173199233078) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1004413780731969604) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 882786895388868628) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 882786895388966932) (lf 1597573)) (node (lf 10805813393) (lf 131954482544752) (lf 127550328897596) (lf 10805813393)) (node (lf 1728595) (lf 1080987067414872160) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 1062958370959122502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5033287691) (lf 3506559) (lf 945857082320945188) (lf 5033287691)) (node (lf 1044936279962468488) (lf 94568469200920) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 123159866687700) (lf 1135039055815180400) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528440393785) (lf 765686706262540296) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731956873) (lf 783715955829489692) (lf 7453313361573549899818) (lf 9731956873)) (node (lf 31339772698647) (lf 6420223628153316507676) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990885) (lf 1004410478975811604) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 9002893888271801679880) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 954870335063883822) (lf 127550328897584) (lf 1946378259)) (node (lf 6912860231) (lf 8264925063722461151272) (lf 6912860231) (lf 6912860231)) (node (lf 131957033582760) (lf 122607492284464) (lf 131957033582760) (lf 131957033582760)) (node (lf 3260709) (lf 1062926485121630220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 972886381095862292) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 1134986279256260624) (lf 1062968272469459012) (lf 10773348921001831055364)) (node (lf 8929206034056162730178) (lf 8265069182209072152622) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896979) (lf 122610043732050) (lf 7986896979) (lf 7986896979))) (node (node (lf 1206973497100812292) (lf 756683904920084496) (lf 1044943972181000228) (lf 1206973497100812292)) (node (lf 8633913990596238000266) (lf 92367030124568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410684874907) (lf 945830694914506760) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 8560036922513145774088) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 107213927809064) (lf 9002956957358282653738) (lf 12013723795)) (node (lf 31339772715033) (lf 1080958479038808092) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 91265840758820) (lf 7047258181) (lf 7047258181)) (node (lf 2105569) (lf 1062968268442927112) (lf 2105569) (lf 2105569))) (node (node (lf 1286173) (lf 954870335600754742) (lf 7305793459875714990136) (lf 1286173)) (node (lf 7046995977) (lf 8043735271623384268840) (lf 7046995977) (lf 7046995977)) (node (lf 15772246187) (lf 891810589130145842) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 1062968268711362572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 1062930883168403476) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 8264898028930557345808) (lf 1044953874094161990) (lf 8486285992611741450374)) (node (lf 119311307530437) (lf 8855446061760190873654) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867109) (lf 134155385634932) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 1008895936393117712) (lf 118758396264486) (lf 1171471)) (node (lf 96218677297294) (lf 1008901980485435416) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725987057693) (lf 122604942131212) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 118756382998536) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670547) (lf 92367030345768) (lf 14496006192) (lf 117108525670547)) (node (lf 102816351084699) (lf 8043735265026314502172) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 6376095780) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 828739301008506892) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 954876383787122766) (lf 8707809059874974351416) (lf 720662262378037388)) (node (lf 1941707) (lf 1134999473396580392) (lf 1941707) (lf 1941707)) (node (lf 16175177957) (lf 1062950674377728056) (lf 16175177957) (lf 16175177957)) (node (lf 3277117) (lf 747678906030800916) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 97859890708516) (lf 1677860873)) (node (lf 57727649128485) (lf 7822203192758487072784) (lf 1062968273408983122) (lf 57727649128485)) (node (lf 65426781003847) (lf 8265123246295321624660) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980628) (lf 7231754255613330292744) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222791) (lf 116553870237720) (lf 972886382303821862) (lf 11745222791)) (node (lf 16308953267) (lf 963886874261880856) (lf 16308953267) (lf 16308953267)) (node (lf 1585320401457348640) (lf 1044912086343999500) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 140754468897004) (lf 8707691939896383438856) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 12282159251) (lf 123158389948512) (lf 1062958370958917680) (lf 12282159251)) (node (lf 17181376672) (lf 783720904437121064) (lf 17181376672) (lf 17181376672)) (node (lf 66528037642343) (lf 122610043371558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 909804095509233676) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 108857825738812) (lf 1319055)) (node (lf 16040714443) (lf 102266125090874) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 122610043617348) (lf 7449731119) (lf 7449731119)) (node (lf 3424585) (lf 81370034864148) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 9002812830075578630164) (lf 155653)) (node (lf 1237135) (lf 1008926176385433690) (lf 111056849027132) (lf 1237135)) (node (lf 1843407) (lf 981901278542774356) (lf 1843407) (lf 1843407)) (node (lf 16040943823) (lf 1062972120760156228) (lf 16040943823) (lf 16040943823))) (node (node (lf 92918464454789) (lf 3219847) (lf 111055640854564) (lf 92918464454789)) (node (lf 57728186064937) (lf 9297942718657935556624) (lf 127557845188700) (lf 57728186064937)) (node (lf 135804250415315) (lf 8265123247394833252438) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 666607514862911496) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 123156241842200) (lf 1098969576328888358) (lf 9346855575561)) (node (lf 16443187379) (lf 1135023662652096536) (lf 16443187379) (lf 16443187379)) (node (lf 15101272225) (lf 1099000914021089292) (lf 15101272225) (lf 15101272225)) (node (lf 1007727) (lf 945830694041911304) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 11544060024) (lf 1062960569982206000) (lf 963870385950048390)) (node (lf 680003) (lf 963864889532268584) (lf 680003) (lf 680003)) (node (lf 8121098345) (lf 1062940778773078054) (lf 8121098345) (lf 8121098345)) (node (lf 3473693) (lf 1098955282677366796) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3424599) (lf 81370034962452) (lf 1204363)) (node (lf 1335331) (lf 94567663861776) (lf 972886384317087812) (lf 1335331)) (node (lf 102158438020456222141603906) (lf 138550008840312) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132188991536) (lf 1004418179181199434) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11476770955) (lf 107213658325027) (lf 1098979471933243428) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 981870486713761816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 891787497707962376) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 927848736091652124) (lf 7453367404769078444074) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 8855193845887406506012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892547) (lf 945837291984273428) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 8560181037701221892104) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1008913530592428078) (lf 1099008059235991600) (lf 6107389979)) (node (lf 118211393151111) (lf 7896026211044618059816) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 122609640030256) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 891789698207891468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 972888580119150612) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 8264843985735028801552) (lf 8707908145663846449220) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 954858786567913518) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1062972121699680338) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 94568939913232) (lf 127557845188644) (lf 10537246859)) (node (lf 129753983303820) (lf 113261241024536) (lf 129753983303820) (lf 129753983303820)) (node (lf 1126021967331868826) (lf 1044909887320743944) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846315707) (lf 7453250292487068925960) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 878304193193394216) (lf 1044932977064558640) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 8855220867485170778140) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 122607492284452) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 9003056017858387312648) (lf 3252619) (lf 3252619))) (node (node (lf 51129237020685) (lf 1080971125167358006) (lf 9002893914660080746552) (lf 51129237020685)) (node (lf 12175328519692063694914) (lf 8043744278822639026216) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 122607492628530) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 828743699055018004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3441009) (lf 828753594659684388) (lf 13355786375)) (node (lf 31338833174565) (lf 819749699845537808) (lf 9003056051943247773766) (lf 31338833174565)) (node (lf 134704470319253) (lf 8043735292514105196622) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250681428) (lf 134148203995228) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3154239499) (lf 107212852920344) (lf 972878685722312742) (lf 3154239499)) (node (lf 26941189333009) (lf 981884780365135896) (lf 26941189333009) (lf 26941189333009)) (node (lf 1826911) (lf 882782499154460684) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 972875385174114312) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14295408773) (lf 95669055676462) (lf 891820483057057840) (lf 14295408773)) (node (lf 137451504222362) (lf 9298122869240100470812) (lf 137451504222362) (lf 137451504222362)) (node (lf 16040927463) (lf 134148203995172) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1044912086343516172) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 1080977173353726030) (lf 1098997068683182136) (lf 270359)) (node (lf 1941701) (lf 1008901985586118702) (lf 1941701) (lf 1941701)) (node (lf 16980484325) (lf 14967046204) (lf 16980484325) (lf 16980484325)) (node (lf 3227973) (lf 9002758786880050085908) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 7453313349478921994260) (lf 155659)) (node (lf 1318945) (lf 1135026965952036954) (lf 115454895603772) (lf 1318945)) (node (lf 15101190289) (lf 1135023665873649748) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 1004413780866187334) (lf 16040714415) (lf 16040714415))) (node (node (lf 92368171745412) (lf 3441021) (lf 127550328537124) (lf 92368171745412)) (node (lf 101716168335497) (lf 8265123208911926280208) (lf 1099008065946943596) (lf 101716168335497)) (node (lf 135804116164807) (lf 1008926171352268890) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 7305577260705321746440) (lf 16577880279) (lf 16577880279))) (node (node (lf 26940249612301) (lf 13087211544) (lf 909820588183650346) (lf 26940249612301)) (node (lf 16376070322) (lf 1080987063388209176) (lf 16376070322) (lf 16376070322)) (node (lf 876645) (lf 1004393986301149204) (lf 876645) (lf 876645)) (node (lf 909375) (lf 1062924286098374664) (lf 909375) (lf 909375))) (node (node (lf 84626873552489231146975240) (lf 819750800632234030) (lf 1044950569250865200) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 94569275260968) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 882798991828877354) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408159) (lf 7748461250260765179916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3440987) (lf 7305793440084505690132) (lf 1597587)) (node (lf 417827) (lf 927820693310210064) (lf 972888583340376132) (lf 417827)) (node (lf 102158438020456222074355730) (lf 8855256906177794457646) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175177961) (lf 122609103241290) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624369291) (lf 117660831105059) (lf 129749620326436) (lf 13624369291)) (node (lf 129204361732267) (lf 94569274605592) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133398212635) (lf 1004393985495842824) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710125199416) (lf 1062924286098178056) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 7453376411968333201450) (lf 5570207763)) (node (lf 135801968418983) (lf 819749700650844188) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 81370236551188) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 8560199052099731406856) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 1080971124630487086) (lf 9002956961756329164850) (lf 14698127515)) (node (lf 963883583311200390) (lf 8264979106917989695528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 14966030384) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 7748542315054057996300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 972892978165727252) (lf 10000375941)) (node (lf 100616656707719) (lf 6420223621556246741008) (lf 909835982554611782) (lf 100616656707719)) (node (lf 64327135158341) (lf 1080959576134516782) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 14967046236) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293082253) (lf 878297594512916496) (lf 1062977062656868388) (lf 95118293082253)) (node (lf 26941189349415) (lf 123156845821976) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057755) (lf 1004384090159480844) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 801715503818473480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46731190542357) (lf 1008898686447255592) (lf 909828284765110320) (lf 46731190542357)) (node (lf 33539064487979) (lf 819740902141902876) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 122608834625572) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 954870335869190202) (lf 8560181064089500958776) (lf 85837127537679366701088780)) (node (lf 99740291233317385788735498) (lf 981877085797302312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441399517284) (lf 882806688410271800) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506487) (lf 945837291111481364) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 118758396182564) (lf 13355901063)) (node (lf 26940786663433) (lf 981879286431170576) (lf 1062968272872112202) (lf 26940786663433)) (node (lf 134704470204565) (lf 8265105228598277226574) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1099005860212703327) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 95668450738200) (lf 91265639612454) (lf 5301985295)) (node (lf 1369121227842846736) (lf 954865381221548056) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 778319) (lf 909804096918732812) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 7231952413996934955016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910023) (lf 107214598930486) (lf 107758314094640) (lf 1677910023)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 1004410480183771174) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 8560036924712169029644) (lf 3178773) (lf 3178773))) (node (node (lf 778267) (lf 981901280086278228) (lf 9003074058645175894072) (lf 778267)) (node (lf 129755929673868) (lf 1008906383632629814) (lf 129755929673868) (lf 129755929673868)) (node (lf 1957999) (lf 891820484734795844) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 9002776801278559600660) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 8560117993903508357140) (lf 1138821)) (node (lf 2214797329) (lf 123158389522528) (lf 127557845188668) (lf 2214797329)) (node (lf 1974417) (lf 1008926174841929818) (lf 1974417) (lf 1974417)) (node (lf 62129856946225) (lf 108858027245638) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2885787659) (lf 3383707) (lf 101159096746020) (lf 2885787659)) (node (lf 101166412513416) (lf 1080943083460100112) (lf 101166412513416) (lf 101166412513416)) (node (lf 9076798002144061472918) (lf 1080987063925211232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8559955857719852957704) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436872712) (lf 94568940011548) (lf 7453286339975785627690) (lf 10035244966473436872712)) (node (lf 16376070292) (lf 1135039055815114776) (lf 16376070292) (lf 16376070292)) (node (lf 106994141370981130044981282) (lf 81370236289044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 972885280778911752) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598984) (lf 927837191689322542) (lf 127557845188656) (lf 10330428900450345598984)) (node (lf 1026937276495052932) (lf 7822203205952626606120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992019110461608) (lf 122606955757610) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178789) (lf 9002839847275296391180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 1315073083908046852) (lf 1008885487810838544) (lf 9002956971651933814852) (lf 1315073083908046852)) (node (lf 133605361361107) (lf 8855274920576303972398) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 1098989367538212938) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 89619861536784) (lf 1062957271447273508) (lf 15944059559947)) (node (lf 6862972516324592599178) (lf 954855485616750616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 104576584825608357357895706) (lf 891787499385962504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 747672308961034248) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 94569274605603) (lf 8560199070791429079082) (lf 10403094675)) (node (lf 1107986675685179542) (lf 963864888726962204) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1876069) (lf 1062930883168428052) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 9002956938666584981512) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 1135014320159031342) (lf 1044936275599523896) (lf 14698111115)) (node (lf 7047012421) (lf 8043708250025619996712) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 134155384815664) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 945832893736435724) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1062968269248233492) (lf 1105927)) (node (lf 127005875298439) (lf 7822176171160722800656) (lf 8560235114981610897478) (lf 127005875298439)) (node (lf 51132995510293) (lf 837769594302578742) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867123) (lf 129756868477023) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11610988677) (lf 954870333050617872) (lf 828753594659766310) (lf 11610988677)) (node (lf 91277957943850287122137102) (lf 819750793317302296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725718605853) (lf 1004393985764278284) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 891787497708060680) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182981046450943836164) (lf 1080956277062393896) (lf 1062950674377408560) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 122609640030244) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 9002677717688710758412) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1080971125435793466) (lf 9002920936257845018680) (lf 86322065875085)) (node (lf 14698504331) (lf 9298167911833444024360) (lf 14698504331) (lf 14698504331)) (node (lf 132507057873069) (lf 101161244287032) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506491) (lf 1062930883167944724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 93461709930532) (lf 13745036271623)) (node (lf 57727112241161) (lf 1135001673762045968) (lf 9003056054142271029322) (lf 57727112241161)) (node (lf 1098995421161226388) (lf 9298167932724164952142) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 630578717843881992) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892722831) (lf 107214866432024) (lf 882796792604295206) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 954876376337989656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827023) (lf 122610043158540) (lf 1827023) (lf 1827023)) (node (lf 140754468946164) (lf 972878683709046792) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838659603) (lf 117660831809622) (lf 118760543928368) (lf 5838659603)) (node (lf 2097336) (lf 1080949680529866780) (lf 2097336) (lf 2097336)) (node (lf 15503777959) (lf 945847187588923430) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 76969840869388) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 116561319755860) (lf 1044942872669356092) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 981886984891613242) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 891794094777827348) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 891794094777925652) (lf 1138823)) (node (lf 1319069) (lf 1135039060579942512) (lf 129749620588604) (lf 1319069)) (node (lf 50033618231379) (lf 123156846018656) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 1062972120894373958) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 3539327) (lf 118759604289572) (lf 2885902347)) (node (lf 1044936279962468488) (lf 783712100156669976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 123159866687700) (lf 14967046207) (lf 123159866687700) (lf 123159866687700)) (node (lf 70926621122665) (lf 74770012209160) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731940489) (lf 783712101566103580) (lf 972878685990748202) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 6715371533333206204444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 891794096455729172) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 7453376393276635529224) (lf 2056415) (lf 2056415))) (node (node (lf 1946378251) (lf 963865988708352046) (lf 129749620588592) (lf 1946378251)) (node (lf 47834057990151) (lf 8855220874082240544808) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033566376) (lf 107758515421232) (lf 131957033566376) (lf 131957033566376)) (node (lf 3309861) (lf 7305793435686459179020) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 891794096254402580) (lf 2483134469)) (node (lf 1315106069256880132) (lf 6198808649475800924176) (lf 1098997069488488516) (lf 1315106069256880132)) (node (lf 8043744303020015894674) (lf 927837188803641390) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332435) (lf 115455097012306) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206980094371930122) (lf 756694357259911184) (lf 118760812396580) (lf 1206980094371930122)) (node (lf 8633913991695749628042) (lf 1134999473395925016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407855771) (lf 118756383383560) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 8707610875103090622472) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 1044953872215113770) (lf 14161207443)) (node (lf 66524279136297) (lf 94568469954588) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 122606686879780) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 1098997065461956616) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025429) (lf 963877534855512118) (lf 7748515317645549535288) (lf 33537051025429)) (node (lf 180326886850568) (lf 8265096200508301541416) (lf 180326886850568) (lf 180326886850568)) (node (lf 9224444023324234301610) (lf 1004411580500721714) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244337) (lf 1098997065730392076) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 1098959680724238356) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 8855193839290336739344) (lf 1062968272603676742) (lf 8486322021408760414342)) (node (lf 134704738771155) (lf 9298167919530025418806) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 127550328922204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973579) (lf 1008913528579162128) (lf 91265639514150) (lf 1140973579)) (node (lf 130853629149350) (lf 1080959575597105176) (lf 130853629149350) (lf 130853629149350)) (node (lf 68725718556701) (lf 801717705861644300) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 74772965097480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295408787) (lf 107213658980392) (lf 6174507056) (lf 14295408787)) (node (lf 138001260109995) (lf 8265096193911231774748) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 14966030372) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 891789696731217932) (lf 3293453) (lf 3293453))) (node (node (lf 87971467575444) (lf 963883583041880142) (lf 9002956965054864048184) (lf 87971467575444)) (node (lf 1663117) (lf 819750801236213806) (lf 1663117) (lf 1663117)) (node (lf 132507057823917) (lf 107758515421244) (lf 132507057823917) (lf 132507057823917)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751602697) (lf 3424633) (lf 101158828245028) (lf 2751602697)) (node (lf 31338833158153) (lf 7895990169053459496976) (lf 1098997070428012626) (lf 31338833158153)) (node (lf 47834326425623) (lf 981901275053113428) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 116561319460888) (lf 8560199068592405823526) (lf 13892706439)) (node (lf 12550824083) (lf 981901273039798296) (lf 12550824083) (lf 12550824083)) (node (lf 12987084341976450695200) (lf 1044957718492545036) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 9002839845076273135624) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 131952938975267) (lf 1098987168514752560) (lf 14429642899)) (node (lf 1597507) (lf 819749701456150568) (lf 1597507) (lf 1597507)) (node (lf 7584161895) (lf 91265841201190) (lf 7584161895) (lf 7584161895)) (node (lf 3522841) (lf 118756651433996) (lf 3522841) (lf 3522841))) (node (node (lf 1826977) (lf 1008923977362178134) (lf 1044943972181000252) (lf 1826977)) (node (lf 16040714439) (lf 1008919577772163150) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 107758515617860) (lf 16175194347) (lf 16175194347)) (node (lf 3457353) (lf 1044916484390125588) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 828743699323617300) (lf 286725)) (node (lf 1826967) (lf 1080983770423492698) (lf 1044946171204288572) (lf 1826967)) (node (lf 1974479) (lf 1008922876307046484) (lf 1974479) (lf 1974479)) (node (lf 16040943791) (lf 1098986069003329604) (lf 16040943791) (lf 16040943791))) (node (node (lf 756683911430455428) (lf 3375485) (lf 115454224236580) (lf 756683911430455428)) (node (lf 57727649128457) (lf 8264961079325340647440) (lf 129756868477020) (lf 57727649128457)) (node (lf 119311441748119) (lf 9298140915524447191126) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 6789068426640514777096) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175854093) (lf 123158389325848) (lf 8707908129171172032550) (lf 26939175854093)) (node (lf 16443138197) (lf 1008926169741606936) (lf 16443138197) (lf 16443138197)) (node (lf 141302345441441) (lf 81370236092436) (lf 141302345441441) (lf 141302345441441)) (node (lf 1007711) (lf 118756383096840) (lf 1007711) (lf 1007711))) (node (node (lf 13745439023113) (lf 13087637624) (lf 1098989367538040880) (lf 13745439023113)) (node (lf 1614019) (lf 981879288041783336) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 1062972118746890278) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 828739301277106188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1044916484390223892) (lf 1335435)) (node (lf 303139) (lf 783705503086870544) (lf 891820484533469252) (lf 303139)) (node (lf 102157552558725185994768402) (lf 7600878309163263246382) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107241) (lf 118760812568650) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 92369916026920) (lf 14496006180) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 1008892084880637976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278219) (lf 74773166325768) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 118756382900232) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1543675923) (lf 954870333855924252) (lf 972885283060613162) (lf 1543675923)) (node (lf 101717107957927) (lf 756690507358601244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 9002902895471056437256) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1080959575597105187) (lf 972878686527619122) (lf 10537361555)) (node (lf 127007486173319) (lf 8264961092519480180776) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 14967046192) (lf 7315742763) (lf 7315742763)) (node (lf 3260711) (lf 8560181039900245147660) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 909808494763917332) (lf 9463472261)) (node (lf 100617059377319) (lf 8855139796094808195088) (lf 9003056050843736145988) (lf 100617059377319)) (node (lf 51132995625029) (lf 8855446057362144362542) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 1098993765584724050) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988683) (lf 94567664214032) (lf 129756868476964) (lf 11610988683)) (node (lf 129753983303820) (lf 116559775957016) (lf 129753983303820) (lf 129753983303820)) (node (lf 1126021967331803290) (lf 1062924286098661384) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846250203) (lf 972870987127537672) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 963877533915988008) (lf 1062947375842476080) (lf 1220629)) (node (lf 12416639145) (lf 783712105122873372) (lf 12416639145) (lf 12416639145)) (node (lf 7852564517) (lf 107758515421220) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 666609713886167052) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 107214598504502) (lf 7453376419664914595896) (lf 51131384569877)) (node (lf 12175256455500754599946) (lf 8855401018067335692328) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 1044932977064927282) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326259) (lf 81367887282196) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 91263491948580) (lf 11208351879)) (node (lf 22542605918217) (lf 837764098355052560) (lf 972892981789605962) (lf 22542605918217)) (node (lf 134704738771141) (lf 8265096221399022469198) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724918087124272316500) (lf 134155384815708) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301723147) (lf 107213658325016) (lf 828753597075750950) (lf 5301723147)) (node (lf 62125695688745) (lf 1080963973643681816) (lf 62125695688745) (lf 62125695688745)) (node (lf 794719) (lf 1004410478438940684) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 801715506637062152) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848892909928580) (lf 95669054890030) (lf 909834881834975280) (lf 954848892909928580)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 134155384815652) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 1062926485121433612) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 113262784872526) (lf 1044936275599786040) (lf 778273)) (node (lf 1613965) (lf 1080959579624177710) (lf 1613965) (lf 1613965)) (node (lf 15906676909) (lf 6376095804) (lf 15906676909) (lf 15906676909)) (node (lf 3260741) (lf 6789167512429386874900) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 7748461254658811691028) (lf 286739)) (node (lf 2214830105) (lf 1080987066810892384) (lf 1044950569250865212) (lf 2214830105)) (node (lf 16174932113) (lf 1008923975818674262) (lf 16174932113) (lf 16174932113)) (node (lf 8855513644349823500462) (lf 945864779774967878) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92368641532038) (lf 3506557) (lf 129749620228132) (lf 92368641532038)) (node (lf 128105521160359) (lf 9298140877041540218896) (lf 1062977062656868444) (lf 128105521160359)) (node (lf 9076798002144061571270) (lf 9298167939321234718810) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 7748299118475156291592) (lf 16577880247) (lf 16577880247))) (node (node (lf 82208726765350394861289480) (lf 138551552344088) (lf 118758664699946) (lf 82208726765350394861289480)) (node (lf 134152768077972) (lf 123153356161048) (lf 134152768077972) (lf 134152768077972)) (node (lf 942181) (lf 1004396185324437524) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 1098953083654209544) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330320810210796666888) (lf 878301994572759086) (lf 1062964968028782640) (lf 10330320810210796666888)) (node (lf 1613893) (lf 1135001675372658728) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1004410480452206634) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440927) (lf 972878683977482252) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7748515297854340235284) (lf 7158066364012550996100)) (node (lf 1368227) (lf 954842291477086224) (lf 909834883042984004) (lf 1368227)) (node (lf 120410953392339) (lf 819750797746552878) (lf 120410953392339) (lf 120410953392339)) (node (lf 17248952557) (lf 1044946171204460618) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 119859854393379) (lf 891820483057057828) (lf 13624500363)) (node (lf 102815948431499) (lf 783718697226534936) (lf 102815948431499) (lf 102815948431499)) (node (lf 67626072694859) (lf 828737104602660872) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 1098953083654012936) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 8560181056392919564330) (lf 5570453523)) (node (lf 828762948696850582) (lf 837764099160358940) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990819) (lf 122605479362580) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 972892977360420872) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 95668451344430) (lf 1098976173398655026) (lf 12550627475)) (node (lf 1035941177349128326) (lf 8855274917277769089064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 129749620613168) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 909804096717406220) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 945837291782946836) (lf 13221601413)) (node (lf 127005875314855) (lf 6715371526736136437776) (lf 8560199086184591867974) (lf 127005875314855)) (node (lf 46734814781461) (lf 9298239972726016966702) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 127557845188703) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 878301992559493136) (lf 1099005860212703268) (lf 10537279629)) (node (lf 61026049810447) (lf 131952938975256) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332555816989) (lf 76972189581324) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 828737101985349640) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 1008913530189774888) (lf 118759604289584) (lf 10182728842672787832836)) (node (lf 67624059232307) (lf 7822347314543632957468) (lf 67624059232307) (lf 67624059232307)) (node (lf 15638241477) (lf 111057050353700) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 972858892767887372) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 963877535123947578) (lf 972888582535069752) (lf 85837127663781805736280084)) (node (lf 14698537163) (lf 9298140890235679752232) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868452) (lf 891813887665029176) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522871) (lf 118757188206612) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 91265639432228) (lf 13356032135)) (node (lf 57727649128487) (lf 1008900884195442704) (lf 1098997069891141706) (lf 57727649128487)) (node (lf 1098997070630109380) (lf 8265123242996786741326) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980549875) (lf 1099008059235991647) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 95662008287256) (lf 1044926379994873894) (lf 9731956875)) (node (lf 11216124826914795094032) (lf 1008908577555300376) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1843423) (lf 945832893937762316) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 7305739390291907379208) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691192343) (lf 102266125443130) (lf 1044942872669356080) (lf 3691192343)) (node (lf 516151) (lf 8855446047466539712540) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 891803992060379174) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 765688905688498188) (lf 3227925) (lf 3227925))) (node (node (lf 188431) (lf 1008922871206674467) (lf 891820483057057852) (lf 188431)) (node (lf 1695823) (lf 1080963977670688822) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 1004411581708681284) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 828743699055116308) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 8707691946493453205524) (lf 1204357)) (node (lf 6509830169) (lf 1135030262339436640) (lf 129756868476988) (lf 6509830169)) (node (lf 16175079569) (lf 1080983768879988826) (lf 16175079569) (lf 16175079569)) (node (lf 62129856913457) (lf 122608834805830) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5033271307) (lf 3441023) (lf 891813885987192868) (lf 5033271307)) (node (lf 127555698237606) (lf 9298239956233342550032) (lf 127555698237606) (lf 127555698237606)) (node (lf 9076798001593970114710) (lf 9298240000213807661152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 9002677715489687502856) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10035244966473436856328) (lf 107213927710748) (lf 7748434245155675324458) (lf 10035244966473436856328)) (node (lf 1499191) (lf 138546787581976) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 122605479100436) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 882780299929878536) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345582600) (lf 927848737299611694) (lf 129756868476976) (lf 10330428900450345582600)) (node (lf 1630279) (lf 7895990182247599030312) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1098971775352168490) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195173) (lf 118756651532300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3342685) (lf 9002893894868871446548) (lf 2483101701)) (node (lf 1315106069458231330) (lf 1080943082922508304) (lf 118760409890884) (lf 1315106069458231330)) (node (lf 120410819158163) (lf 837765196256067630) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 1099000918181838922) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559941) (lf 107212047581200) (lf 1098986069003108388) (lf 15944059559941)) (node (lf 8633913991695816810658) (lf 1008898681950502936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 104576584825607806998102042) (lf 909801897895477256) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615675) (lf 972868788104249352) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 94569275613224) (lf 8707773023381373927466) (lf 12013707411)) (node (lf 1107986125593821334) (lf 981879287236476956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315726437) (lf 1062972117538930708) (lf 7315726437) (lf 7315726437)) (node (lf 2105597) (lf 118756383358984) (lf 2105597) (lf 2105597))) (node (node (lf 14698373275) (lf 878304194132918326) (lf 1062950674377441336) (lf 14698373275)) (node (lf 4765294601) (lf 8265069178910537269288) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 882803389875388466) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 118756651794444) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3506539) (lf 1098997066267262996) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 7895963147455695224848) (lf 9002956972751445442630) (lf 6715398561535624495238)) (node (lf 64327672045589) (lf 8265069186607118663734) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159701) (lf 129757339123820) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11611119757) (lf 963877532305375248) (lf 91263492030502) (lf 11611119757)) (node (lf 96218744414351) (lf 837765192095219736) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057749) (lf 765688908842614796) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019261) (lf 909801896485978120) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182981046451145187332) (lf 1080971124227833896) (lf 1098979471933243440) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 927827293198991388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1099008067021611204) (lf 14496292900) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 747674506507878412) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 107214866939962) (lf 972892980581646392) (lf 88521223348365)) (node (lf 8634058124478159274122) (lf 1080956277599633448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 101161445851192) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 1098959680723779604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271621) (lf 3342709) (lf 909820588183601188) (lf 13745036271621)) (node (lf 31339370061861) (lf 6715398548333900709904) (lf 118761349414994) (lf 31339370061861)) (node (lf 1098997070629994644) (lf 9298239990318203011150) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980549845) (lf 6789032397843495747592) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745222795) (lf 113262784528408) (lf 8560172046994641551398) (lf 11745222795)) (node (lf 12550856883) (lf 1008919572671741976) (lf 12550856883) (lf 12550856883)) (node (lf 1843297) (lf 76972190040076) (lf 1843297) (lf 1843297)) (node (lf 140754468946156) (lf 828737104401334280) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 5838659591) (lf 119859855065178) (lf 108857825738800) (lf 5838659591)) (node (lf 17181376672) (lf 9298239962830412316700) (lf 17181376672) (lf 17181376672)) (node (lf 9076870068535266164902) (lf 1004418176765280294) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 882782497342357516) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 1135023667417153620) (lf 1098986069003108412) (lf 1319067)) (node (lf 12322920488879339913230) (lf 1008908582655885370) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 1004418178778546244) (lf 7449960527) (lf 7449960527)) (node (lf 3342663) (lf 909808493555744788) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 909808493555843092) (lf 1204359)) (node (lf 15100813469) (lf 138551552344184) (lf 1062977062656868412) (lf 15100813469)) (node (lf 63228026216531) (lf 1135030262943416416) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577312605488510992432) (lf 1098987168514957382) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033517067) (lf 107212047671312) (lf 101161244229668) (lf 5033517067)) (node (lf 127555698237576) (lf 819740897712504856) (lf 127555698237576) (lf 127555698237576)) (node (lf 14564376788) (lf 630578720997998600) (lf 14564376788) (lf 14564376788)) (node (lf 70926621122617) (lf 828737101985251336) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10805715085) (lf 878297595318222876) (lf 909820588183748650) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 7822176177757792567324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 1004411578487455764) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 7748524298456525225992) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 134148203970608) (lf 3959660571)) (node (lf 56630687883271) (lf 783718702192640040) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 122608700391472) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 972885281047347212) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 8560181044298291658772) (lf 4630618117)) (node (lf 1368103) (lf 774704907478597648) (lf 1044942872669552708) (lf 1368103)) (node (lf 8929188018558074372242) (lf 7896161322331974303790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 122609640112210) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094170578948) (lf 756683906732064784) (lf 1044946171204288548) (lf 1206980094170578948)) (node (lf 130303739125901) (lf 95669054717976) (lf 130303739125901) (lf 130303739125901)) (node (lf 138003407790235) (lf 122610043125768) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 765686706665242632) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 878297596123529256) (lf 1098971775352143914) (lf 12013756563)) (node (lf 66524279136281) (lf 1135001674567352348) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 122606955348004) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1044909887320719368) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069837) (lf 981891933365026870) (lf 972885284000137272) (lf 51129237069837)) (node (lf 180326886834184) (lf 8855392010868080934952) (lf 180326886834184) (lf 180326886834184)) (node (lf 1941613) (lf 1004413779524010034) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 1062926485121892364) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9003056024455457079316) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 756683910288834576) (lf 1098997069622706246) (lf 8486322024707295297670)) (node (lf 119311307530389) (lf 1135007169977974838) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306045013) (lf 129749620613212) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1140973575) (lf 1080971122617221136) (lf 1044926379994775590) (lf 1140973575)) (node (lf 130853629149326) (lf 95665565057048) (lf 130853629149326) (lf 130853629149326)) (node (lf 12839492374438441861204) (lf 1004400582834143244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 1044909887320358920) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312389) (lf 1134999476013858856) (lf 127550328635440) (lf 10537312389)) (node (lf 102816283967642) (lf 9298113862040845713436) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047274567) (lf 127550328922148) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 945832893064970252) (lf 3326221) (lf 3326221))) (node (node (lf 87971467575436) (lf 981897981551394894) (lf 118759604584504) (lf 87971467575436)) (node (lf 15906463941) (lf 837765199745728558) (lf 15906463941) (lf 15906463941)) (node (lf 16980517101) (lf 122608700391484) (lf 16980517101) (lf 16980517101)) (node (lf 3547567) (lf 7748380189865518874644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751668233) (lf 3449251) (lf 4026925092) (lf 2751668233)) (node (lf 57728185999397) (lf 8264925050528321617936) (lf 1044950569250947154) (lf 57728185999397)) (node (lf 12618104422856248672278) (lf 9298140914424935563348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147507) (lf 972854494452875272) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892968591) (lf 117658683621400) (lf 9002956955159259398182) (lf 13892968591)) (node (lf 16308986035) (lf 1008922871206674456) (lf 16308986035) (lf 16308986035)) (node (lf 12987084341976450695200) (lf 1062926485121916940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 882780298319200264) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 131952939393136) (lf 945866977925742640) (lf 12282159239)) (node (lf 565315) (lf 837764099965665320) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 122606687322150) (lf 8121032807) (lf 8121032807)) (node (lf 3375389) (lf 76971988353036) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 1080981571400237142) (lf 1062958370958917692) (lf 1269911)) (node (lf 13893165199) (lf 1080977171810222158) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 122608700588100) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 1062930883168043028) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 7231952420594004721684) (lf 90119)) (node (lf 1826959) (lf 119854821228579) (lf 1062960569982206012) (lf 1826959)) (node (lf 1695889) (lf 1080980470345105492) (lf 1695889) (lf 1695889)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174032212100) (lf 3391869) (lf 14495907876) (lf 79174032212100)) (node (lf 57728185999369) (lf 8855256889685120040976) (lf 134154915053660) (lf 57728185999369)) (node (lf 135804250415303) (lf 9298239994716249522262) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 666607515668217864) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175854089) (lf 131954482479128) (lf 93462515286058) (lf 26939175854089)) (node (lf 16443187349) (lf 119854821228568) (lf 16443187349) (lf 16443187349)) (node (lf 1153045214564909216) (lf 122605478903828) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 974959) (lf 74772965195784) (lf 974959) (lf 974959))) (node (node (lf 31337759301653) (lf 138550009159804) (lf 118761349333040) (lf 31337759301653)) (node (lf 1630403) (lf 1008900885806055464) (lf 1630403) (lf 1630403)) (node (lf 7584161833) (lf 1098969576328912934) (lf 7584161833) (lf 7584161833)) (node (lf 3522845) (lf 7305739392490930634764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1062930883168141332) (lf 1597579)) (node (lf 319523) (lf 819734300642705424) (lf 8560181070686570725444) (lf 319523)) (node (lf 102158438002440724053245970) (lf 7822239238048180518958) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 122610043666506) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 107214061027363) (lf 6174507044) (lf 11476787339)) (node (lf 102816082665643) (lf 85769960259608) (lf 102816082665643) (lf 102816082665643)) (node (lf 67626206978131) (lf 122604673597448) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872496543863466164280) (lf 74772964999176) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 8560172049193664806954) (lf 1812111379)) (node (lf 101717107859607) (lf 9297915703657241051164) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 118757188689940) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 972888579313844232) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 1080959579020197934) (lf 972885283597484082) (lf 10537361547)) (node (lf 127008023044231) (lf 8855256902879259574312) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 6174531632) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 8707754992490189996044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 8707773011286746021908) (lf 10000343173)) (node (lf 96218610196615) (lf 9297861653864642740240) (lf 9003074065242245660740) (lf 96218610196615)) (node (lf 64327672045651) (lf 1008901982096457774) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 1099000918718709842) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720901) (lf 107213927612432) (lf 134154915053604) (lf 86321394720901)) (node (lf 15839109260) (lf 117659287601176) (lf 15839109260) (lf 15839109260)) (node (lf 9224371956382669815962) (lf 1098953083654496264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 765686709618032648) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 981877088682983464) (lf 882806686598234160) (lf 15944596496403)) (node (lf 1515689) (lf 7896026204447548293148) (lf 1515689) (lf 1515689)) (node (lf 6778560549) (lf 122608700391460) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 6789068428839538032652) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 1135014320695902262) (lf 972886383511781432) (lf 51131384569869)) (node (lf 12175328513094792527882) (lf 963862687287787560) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639371844329750628) (lf 1062972119552196658) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 891794094777729044) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 882796790993436708) (lf 13355835527)) (node (lf 57727112241189) (lf 927836090902626320) (lf 945866978596896842) (lf 57727112241189)) (node (lf 119311307415701) (lf 8855392031758801862734) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936101522781798484) (lf 1062977062656868447) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154239495) (lf 11544059928) (lf 8560118003799113007142) (lf 3154239495)) (node (lf 62125695688721) (lf 100063611633688) (lf 62125695688721) (lf 62125695688721)) (node (lf 778331) (lf 891789698409218060) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 8560090965708674318344) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 107214062059566) (lf 945863679390810160) (lf 1237015)) (node (lf 1423205656064114716) (lf 8855419025868775440412) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638257863) (lf 1004400584578973734) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 6789149493632830849036) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 1135020368882270286) (lf 1062950674377703480) (lf 221207)) (node (lf 1941645) (lf 95669055324206) (lf 1941645) (lf 1941645)) (node (lf 16980484269) (lf 129749620613180) (lf 16980484269) (lf 16980484269)) (node (lf 3293509) (lf 765693304540315668) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 972878684514353172) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1080987068958376032) (lf 1098993765584617532) (lf 2214830097)) (node (lf 1974497) (lf 1080981569856733270) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 118760544133190) (lf 1974385) (lf 1974385))) (node (node (lf 92368641532036) (lf 3539325) (lf 134148203610148) (lf 92368641532036)) (node (lf 128104447402121) (lf 8855446040869469945872) (lf 1099005860212703324) (lf 128104447402121)) (node (lf 8191327264458147414166) (lf 9298239996915272777818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 972858892499451912) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 756694358065217564) (lf 93464662769706) (lf 10035172900632860393480)) (node (lf 134152768077972) (lf 1135030259721961496) (lf 134152768077972) (lf 134152768077972)) (node (lf 876647) (lf 122605479002132) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 7453367386077380771848) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598996) (lf 837765199141748782) (lf 1098993765584617520) (lf 10330428900450345598996)) (node (lf 11953940565910645915652) (lf 6715398561528040243240) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 122610043404330) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 828739303424589836) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3178845) (lf 972885281584218132) (lf 1089541)) (node (lf 1400995) (lf 963849490866044944) (lf 972892981386952772) (lf 1400995)) (node (lf 133605092925651) (lf 9297978763947629002798) (lf 133605092925651) (lf 133605092925651)) (node (lf 17248952553) (lf 1062960569982378058) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 131954482479139) (lf 118760409694244) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 819747494782369816) (lf 102816082649227) (lf 102816082649227)) (node (lf 67626072629275) (lf 74773166522376) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615731) (lf 747672308155727880) (lf 8389615731) (lf 8389615731))) (node (node (lf 82814444134824463330082835) (lf 107212853674012) (lf 7748542331546732412970) (lf 82814444134824463330082835)) (node (lf 1107986675685277862) (lf 927836091707932700) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1597603) (lf 1044916484390510612) (lf 1597603) (lf 1597603)) (node (lf 8657969249) (lf 945830694713180168) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 107214061633582) (lf 118759604322360) (lf 14698111123)) (node (lf 1035945575395639430) (lf 837761897721184296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 129757338239024) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 8707773006888699510796) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 9002956945263654748180) (lf 13221666949)) (node (lf 100617059360903) (lf 6862945479326081286160) (lf 972892981521170502) (lf 100617059360903)) (node (lf 64327135158293) (lf 1135002771931463726) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 127558315868264) (lf 16309182643) (lf 16309182643))) (node (node (lf 11611021453) (lf 878304191582781456) (lf 1099008059235991588) (lf 11611021453)) (node (lf 91277957943850287122169894) (lf 11543707672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725718605909) (lf 122604942032908) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 74770817613832) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981046451145187346) (lf 1080956277062172707) (lf 101161244229680) (lf 10182981046451145187346)) (node (lf 67624059232299) (lf 7896134290838605381660) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443613413) (lf 122609103093796) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 666609716838957068) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 981891933633462330) (lf 909828285973217336) (lf 85837127663781805736280076)) (node (lf 13893197963) (lf 8855446054063609479208) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 909828286174543928) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 81370034765844) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 1044926379994693668) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 1080958478233501712) (lf 1044946171204436042) (lf 31338833174537)) (node (lf 972894631594852500) (lf 9298140911126400680014) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662549) (lf 1099008066416705644) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956871) (lf 107214061027352) (lf 1062940778772791334) (lf 9731956871)) (node (lf 1466419) (lf 1080966172666970136) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 1004418175020449804) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975724) (lf 7453313342881852227592) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838675991) (lf 116561320181844) (lf 1062957271447273520) (lf 5838675991)) (node (lf 516143) (lf 1008892086491807772) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 909818390569893926) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 7453250294686092181516) (lf 3277077) (lf 3277077))) (node (node (lf 778263) (lf 1008922877850550356) (lf 118760409694268) (lf 778263)) (node (lf 61028197556295) (lf 100067101835318) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 909834883244310596) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 81367887380500) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 9002839851673342902292) (lf 1335429)) (node (lf 6509830161) (lf 1135030264486920288) (lf 134154915053628) (lf 6509830161)) (node (lf 131956429406352) (lf 1135026964408533082) (lf 131956429406352) (lf 131956429406352)) (node (lf 70926084186217) (lf 1044943972181205062) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885804043) (lf 3473791) (lf 909828284765110308) (lf 2885804043)) (node (lf 127554691580040) (lf 756690501989793816) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709622509781) (lf 1135030259722158176) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528440393833) (lf 747672307484622856) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956877) (lf 783712100156727324) (lf 9002812842170206535722) (lf 9731956877)) (node (lf 31339772796967) (lf 774711505353768988) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 882786897200971796) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 8560172030501967134728) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 954858789453594670) (lf 134154915053616) (lf 1269787)) (node (lf 5839118407) (lf 8043564134837543878696) (lf 5839118407) (lf 5839118407)) (node (lf 128108541542568) (lf 1099000916034355242) (lf 128108541542568) (lf 128108541542568)) (node (lf 3227941) (lf 1044912086343712780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 7748524305053594992660) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 79172890460176) (lf 1044953873959944260) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 7822347324439237607470) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 118761349439570) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 878287698908119056) (lf 118760543928356) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 1080956277062172696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 747672311108517896) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 94569274826792) (lf 9002920928561263624234) (lf 14161191059)) (node (lf 1515577) (lf 1008900885000749084) (lf 1515577) (lf 1515577)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349)) (node (lf 2105585) (lf 1044953869933412360) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 1098979471933276216) (lf 8043618171440365453450)) (node (lf 7047012361) (lf 927833890268758056) (lf 7047012361) (lf 7047012361)) (node (lf 16846250155) (lf 1004410480989077554) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 1044953870201847820) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 1044916484390486036) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 8043537100045640073232) (lf 118760544108614) (lf 8486322024707362447522)) (node (lf 64327135043605) (lf 8265123229802647207990) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 134154915053663) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6346382602072256233604) (lf 981891930814890000) (lf 882796790993518630) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 954858784151683096) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555767837) (lf 76972189679628) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558109) (lf 945830694041813000) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537312403) (lf 92367030124579) (lf 107756703416368) (lf 10537312403)) (node (lf 94905178124557991190806554) (lf 9298086840443081441308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892455) (lf 14967046180) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 76969035464716) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 1135014320964337722) (lf 945857082992246840) (lf 720662262378037388)) (node (lf 1663173) (lf 9298239969427482083368) (lf 1663173) (lf 1663173)) (node (lf 15906726061) (lf 1044936275599810616) (lf 15906726061) (lf 15906726061)) (node (lf 3244349) (lf 6789149498030877360148) (lf 3244349) (lf 3244349)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 1044928579017981988) (lf 22541666230281)) (node (lf 26940786647049) (lf 6862972500923845558288) (lf 1044953874899468370) (lf 26940786647049)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 630578718649188360) (lf 16443547861) (lf 16443547861))) (node (node (lf 13892706443) (lf 116553869975576) (lf 9002893904764476096550) (lf 13892706443)) (node (lf 12282388627) (lf 113257751363608) (lf 12282388627) (lf 12282388627)) (node (lf 1585337444088922204) (lf 122604942491660) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105000128748) (lf 8560117987306438590472) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5838921751) (lf 123156846370912) (lf 1044943972181000240) (lf 5838921751)) (node (lf 2097312) (lf 1134992876326813724) (lf 2097312) (lf 2097312)) (node (lf 1908841) (lf 118758396649510) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 891789696731316236) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 981902379597906006) (lf 118760543928380) (lf 1319063)) (node (lf 13893198023) (lf 1080966176693944378) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 118760409915460) (lf 7449927727) (lf 7449927727)) (node (lf 3375433) (lf 118757188304916) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 945837291111677972) (lf 1335431)) (node (lf 1319057) (lf 702640708586242064) (lf 1099005860212703292) (lf 1319057)) (node (lf 50033618214931) (lf 131952939040880) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242032) (lf 1099000917913403462) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9597722763) (lf 13086515224) (lf 1044936275599491108) (lf 9597722763)) (node (lf 1400875) (lf 954848888546885656) (lf 1400875) (lf 1400875)) (node (lf 15034163414) (lf 1004379691844468744) (lf 15034163414) (lf 15034163414)) (node (lf 66528306077753) (lf 74770817515528) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715081) (lf 878301993364799516) (lf 118758664798250) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 8043537106642709839900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 909808494965243924) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 972886380290555912) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 981891932828155950) (lf 1062977062656868400) (lf 6107144219)) (node (lf 98531217821735768159698950) (lf 9297942731852075089960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 108858027065392) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 8560172032700990390284) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 8707754996888236507156) (lf 2483200005)) (node (lf 30239724216359) (lf 6420169578360718196752) (lf 1062957271447470148) (lf 30239724216359)) (node (lf 8929206032956583854226) (lf 8265096203806836424750) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 1044950569250971730) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094371930116) (lf 878294295977984016) (lf 118761349333028) (lf 1206980094371930116)) (node (lf 11611226252) (lf 100067101294616) (lf 11611226252) (lf 11611226252)) (node (lf 1126021967331868874) (lf 74773166784520) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980598971) (lf 7231889363602151653384) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 878301994170105896) (lf 882803388063301680) (lf 14161240211)) (node (lf 66524279021593) (lf 6715398554930970476572) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 6375735332) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 1098953083654471688) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521677) (lf 1008906383028650038) (lf 882806688208945208) (lf 51129505521677)) (node (lf 1663051) (lf 954855488033030184) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 118759201955890) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227955) (lf 747678904554389524) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 9003074038853966594068) (lf 10134560903)) (node (lf 1384489) (lf 9297915697060171284496) (lf 1044943972181180486) (lf 1384489)) (node (lf 134704470319301) (lf 8265069188806141919290) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582389332) (lf 129757338239068) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154255887) (lf 107212048367632) (lf 828753594928267302) (lf 3154255887)) (node (lf 130853629116558) (lf 1135002771930857496) (lf 130853629116558) (lf 130853629116558)) (node (lf 12839366271999406669852) (lf 828739303625916428) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 1062924286098276360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 117108525670533) (lf 1135014319756378152) (lf 129749620326448) (lf 117108525670533)) (node (lf 137451504287914) (lf 8043744272225569259548) (lf 137451504287914) (lf 137451504287914)) (node (lf 7047274535) (lf 129749620613156) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 118756651335692) (lf 3375377) (lf 3375377))) (node (node (lf 86321998758028) (lf 1008919577168183374) (lf 1044953873154637880) (lf 86321998758028)) (node (lf 13624713357) (lf 927837192293302318) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091565) (lf 111057050353724) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 747678908178284564) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79790579942186610048679940) (lf 3506553) (lf 107756703318052) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 8855220860888101011472) (lf 1098993765584699474) (lf 57727112224777)) (node (lf 12618104422856248573974) (lf 1008922872817385556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 630578720796672008) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842263877932630150) (lf 117660831105048) (lf 1044953871946678310) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 1080980466318344216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585337444088922144) (lf 1062972117002059788) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056863) (lf 891787497708158984) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 131952938975299) (lf 118760812396592) (lf 14429642887)) (node (lf 581699) (lf 927836092513239080) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 1044926379995160614) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 1044912086343614476) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 117660831383638) (lf 1098987168514752572) (lf 1269903)) (node (lf 131405532717255) (lf 113261241368654) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 1044942872669577284) (lf 16175194319) (lf 16175194319)) (node (lf 3195211) (lf 1098959680723877908) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p34114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c25952f78be60b9431044338d8210cc26148419086210297ac36d047e17cc16981ed06411b1e36385fb0e41141e2768506910708841bc485981e2078610f812083bf077c0fa81e08f3f144c3cf85ca8faf115c0948152847314ec11c474f81521494291851f057606b4016474b8f2a1d0e441874e8477046c04440058a6600148ef854d213646f4112804304761e6c3a587e7000a477c2a691bd06fa426c021854b2606478a002c0051de6426c13f931725ea4734299931b0aa247842d192970f2e1d0c42c87d725ee17123ebd31b0aa2478498387d723c54c6e00291d51de54c6635f8720a62f00d484d53158e621bba97ad2f526130f5c8de52fd8b924be69878796a5eb00141dc8ef2a57b207c4498774a3ab0ee48de40a58db2172a002c0a5000a478211bc279252d00160028551046d0296052909aa34b146c28a83ac814b16f400293070aee155497a80a48f3f215c4408846814b00148e680a51f1a02b488d85a5044a14cc97e92f90f2d1d1e30c85c6800b4c1c8f180050a3a146c84d879f237a012401691a526121d1a8d2c6350c6e47540a091a48e8f426c95e900f007e4c1c8f182250a6608e43cc874710e21e7c8de855123c24774986c6d908aa199a95ed09b260e478c002851d0a361e7c8de8049005a04d48d286370a6615448f0930d046a04dc8ea92bd088e477211ac22504694c36984909aa5f7089497d52bd8f321d1c43886670faf1b648ee47ab8b46171a3cfd09b00860df4112930723c614cc3cf8047201e1eac974479fa136010c1128005260e478c299851d0a3600b43cf87ab8fce1d2c3cd930c8f3f0df4974838f201e112c09b91d48e7b16942e343698db61722002c7d706d2478400291ae86d3154484d80432379001603090e3000a09b48a640058a664c1c8f1805300c2438c03191c70aba00743eb83692236169436d80050e7a4af2002c5a50002089c28e85190f3e1eac3de8243054a001418a834905fe46921b4c7d700c2438c11385332136099c02191bd0aa247841b48234a617035c0e981d504111f5e03090e30fae4c2a989c3b323794c463f1930f90ee2162985c2270a66426c13382388faf426c0298063238e1e4c39e879f00c2438c113855d04ce09043eb911b059645323ebc063238e157403090e30f261cf43cf8053044e099c12082c90a3a145c15b83690bca47821b4c5170a3a018c8e3855d00c2438c3c9873d0f3e014c113826704820b2415d87970e861f5c423837f260e15dc29985bd0aaa0da428985a307ae47321b4c349003a00448f1863523aa46bc18986db06d211840dc8164a60f4c2c84d8553237a010c1128533260e4c369848238a617154c11bc23723794c2613c914ca60f4c1c8078553237a152c8ef851d0a3614546e883b30772471c7798063075a011c1fe802d2596047c04353078f361d2c3f38553237a4c1c22991dca60f426c2a991bd00860df4299838ea6031d1c43886668ffb1a4c0c08330846f1ff48e693010fce1d2c3cd87e30e861d5c0528f8d261214cc048823701711ff698485330ffa1f9c3a5879b260d4c2601e803726111ff61be85330a2a0244013801b2616478c2a7854b23c2477c84d85a30766471c1d683ed078e1ff439e879310ae4a5c2c385c6a6170df4981c53326060e3a984cef325da3e32983d09b260b089411d530186fa14cc0528f8d007a0e3c98091c70766477c2a591e3260711448ee53018a2a009c00d9300a5ff1ff444087dea5f31d0c42c92f8846f02947c6803d015a446c11492ff046e426a980c3f707594bfe080801b0026097c03d80891de54bf684d92fb807608ea97ac55123c2168c1c0909b0aa6478c29985190122009c01192f5201e4bec8ee86d9259a215c39e87fd0792128c252843f23a94bee2a891e10b460e042a991e30a6611848ee91d50db2129496692b907914bd697a83e51f194be62e392f78c32453297ac03f0aa6478c048822525ca1e5c3a191dd0eae4bce0e180bca5e3006c0098086a5df1ff44408792a5db006c00992eb8236021a974c5430082115c1c752e7889e04ac0a952e58a8a08ea971c69303021242970c21103e613ec3c4889310714b7e1c18635025610a296ec1530edf1e6442f876ea5b71ff44408754a5b3070c05f52d782de1a040c992d58d524b4e3bc884310fd4b460fc81f705be1c7419952cf8c020b7a2e6c36d02da1a0c19086a9011f1f1c4498878811b023c008808c864f15a4146832700d2096a2e4c5cd0a161722966c5a30b954b2e099813104111be6279860b08011bde37b870f0df11fce41b87f2a5931c343108891258f224c43052c391021ff23f5c73d0fd50016002800325854b1644087aa90a31b6c2e548198e8e206239fc73f10a14b0e1a5863705e51f063a387c08fdb1cfc3f652c18806128295fc80110ee205a95ec8570b954aee2e592b98ffa220442b48058e4e18823d6c74b10091e863d088830f594ade39586a4a56b119c95852b391021e7a958c38507251efe3df88770f5d4abe08a92ad907e4aae433876282f705ec0bf802ca55305f40bc802ca54f01b412d52a584360dda951c7cf11262212950c081010600b294fd1bd088a475294ec7150e260e1c1c48400a53707e40ff81dca5330ecc1dc8f1ea52f089411b52958e1e06a41b052938e2a01940348208a5231c5438781b50985) (ReplayFast.packedGroup 6 0x13649c948998c020b6a3eac7d51089225e372853d0dcd225611893589127012c985489184524d8a444c4e525c120863408820910f084498e488385ca4bd227dc72d09f5220601c92d890fb14f498640a58a7a02922e6c33d0b9921de1b7934290e30df479f48678082220a421c5a7264520de2739302905b00fc97247dd8a8a4c1211cc22504711f5e02087d68477011411d42378a7608da119c22504650b461b782d0854b08a415242a384520a8a1e5c38107950c861b683208487089c1214241844e0902169c36f05a50f1e1c083c686470db4191431d86da0c7218dc36d06350b3e1b782ce85e708ac179438f86fa0e3a213c383084d0e7e1bf839e88470e0c211442b870610aa212c383084912ce27384b287e713ac1f947898fba1e223eac7dd0fa91f363ee87cc8ef71f743bd47678fba1d9a0f9c84303e51e164218784901f210c40747db908620b23b2c8430ec91de64218778801f1f6c007479d8fb61e723aec7db0eb91f163ed87c48e9320dc3a4475b906e1d6a40dc837103521964338864901b219c40647fb90ce1fea411c87d10451fe643e87f8825f2224097485f9112221a424c89310911d36449874c904f224c413481f9126207a404c89310111f3e44987ce8f8f224c3e3485590be21c2419c85f10651f6642f87d8906321dc418480190ee20023ddc8770f751d5e43b87568f2322043c8473b91021cea409c88110251c3644b870c909f226c386484d91321c32425c8950e192126448870c8b5321542d445139096144a423c8490a251e4642385128f1f213c289478d909a144a0f9c78f03e51e263c881f28ed31e340f9474d8f1207ca097c769025d003e3a6800e8e931d2400747458e8a003a3a0c741001d1cee39d800e86af0dac1ab435386d60d4a1aac36b06a912d627384b48963139c258447d89d211f223fc4e908fd0fd627583f4878b0e041e243c987020f221e1c381078510a61c18428a727139427d44f789ca13da27cc4e509f10e4e1c28392a6af08b49ab5367845e4d9a9a0c0cd26814d861c59360a64315cc99044fd842e13f2953c5a7254d1f8632787e0a5d30df497453918a824bea9c7c21d0a0d469603191a4886713bc219538d8a9a4ad2200c4f308010ace11782b2856f08bc15b42b5845e0ad225fc4ef097d0f561c483d488730e2c21c425b845a096a12bc22d04ad0976116825c857308bc15c44418716110221dc38b087509561168254875f0e1c1d7449589e21252249c4f109251246278849085ff08c417f42bb845e0aea1d6c38707590ea61c383a887570e1c1d5443f871610fa246c4f10919123e278848e898f13bc26344c389de130a260c4ef0981131627784c487630e1c1d8535587164d5299ec22f26794d962979364a717086c99452e389e24b8a193c22d064d4e260c79387907a1dde43e8776a70b423c36c90888f171e2c0f947a990fa1ea2412c84310491f2643e87c8a1ef18043184fdb9fb643da439c77110e50ec6036857307614e0e11886bf0d720bfa9c0c0f901ea00b29bfc52300420962878cff922b607047be4fdd9fba113c225902e9fbb412c22b922e887b0e2c21e4fdb9fb63f7422b90f09fb7113c2258fdaa6ef06740e64829889e48c2410c72d09d24ddc20d88271052224c4448839104213ec0f1847ca6fb15242cb537b8e5a135c73f9379842221140e687878fba1e1a9bbc1a30d6e106c25853758d7e0d7a27fc4e509fd0e4e0248392a6e715a42cb53718bfa17ec298536f89ca1cb427d936d8d4249fe41e887b90fa21ea73fc4e50422135c27d4e71a4fe39fc0e281c71ce139fe74881c11cfd4dae2b48592a4ff3a1c73b81c31e0d483e82d9241089a49fa21ec64f087943f639885df0de143de7f190fd089a43da8fad029241e11348fa443d828210f29b4c95b121601dc46f5367871216e429853658a46008412d53638b4a024c28982a3109e1ed63ed87b4a6c304dc21f535f80320084042535da17e1114857535b89e213b424d535985fe00b415781b106c54d5e030825aa6ab13bc2788438a6a715c42b6872085e308ac1785351889a3c4a9a7c38b026e10f29a6c6bf06c10dd639a8374a6970e2c21e4753906e1d4a9a4c04701154d1e1c3856707594d16116856904ad4d0e06f82d2a683086499fc1a903b94cf62dc80ad05714cee10d8370a6730b6c99bc6090c0a14c299ac22901260a92999d333246e0edc911533387720ed492c53318e4e1b92997c03d1e7d4a9e114809d05493cfe29f838e8fcf20dc3f34771906e1dc2441c37d03864ba43eb87e90ee71f6c3b947b79e5e3cfc2258f148f5f15cc95347638e72220a342c7350de905c610b872f09ca17cc1b780df069220e441f889310ce1e243db88910ec6219499582d30222044c30f8621053e157c02a80930062169429a82a50f661ebc41b88770e9221243d1800f0a26090c0b8868503e61c340cb86ad06c54cb639c822106ed4cae2f9836f05ce037c16853298e6a0dda27ec4e50e5e13f2993c21f06ed4c9629e80352609214629e8850a647027415147bd91021ef2923d3230a8a15049235323a16614f485a47e18282110218fc36d063d1d0e3a187e0a6430c94953531f91261eda98ec4e509fa072c98dc83b0eff22243bf52c78c424b1c40453178d761ae42984259845a0962953c22d254d4c1e2a58592a607)) (q (ReplayFast.packedGroup 6 0x2b945738c61192e2dbc35a8365033a0d5495186e295cf2b9c2c48583179d2b9e2e686ab1692316c6288879033a0d9435a947e95cb2a945868b0f156a2bb41b2858924323e5c0e19024953b306c5658a9d179e3164571c5890b992a865658c19153b2fac2c185cc8637216499387370b3203c438982df00c208f439c87150e1e1c44391821f291601c4994840715ce52641b883370682525404593570f5e004c023949f0a2a147c2908aa127a617a418d8441030650b218dc337153a124c0fe836105de059c9f0831a953b1284216947c8637106454c8ad1153a084426c8f3f085a0c6a54ecabf159e2b3454c8ad1158a1a0c2c1821109ae196c9b7431b907a20e43e4882706362b8c54e8ae90d66513a550c41905720bfc16383110b7a194433c845b1542124c2168ae4954352ac5508b55a4ae48d41d9928295432a845a3c1c5038e3d32550cb5515422d1ca508b6096ab52b45928b7316aa161c92c54ad8d02528c43f8841104a13fc0f1847ca95747dc8f783b324252b9e2038859264e03c410f932915cd5296a528c17099a2cf2a52c4cb09b22cd29cbc58317b12b9e5738370a627477c98991c6a523060424a4ae7a9161c4c16f80610116527c02380150026525439b823d0e2a1c3c3918071066e0d049ab85150a3e148494885bd07b217a49fd84bf05fe06dc18882090ca22b960b393e115ca20f427f84f704222a8c554c4cb15512b963e4887b15ca0c843808683160e2bc45538b1504220d949cb4ae595ce2b94a528aaea5230b1c15c83eb25220f52a54c6b3272d529e10a8192a94b161c35554a38d021a9292cc39724b152860b6948ca93f011c0ef549d8a3e0ae2a4dc1a503ad526609f813b0411525e2c383baa92b01240455493885a1232a48c1dd267e069c15c548f8026006c045548d8e5a4f8610a93e0a9170b7416c87130c120de41a3834126ad522676f83b522f1521e26983c8a90b0a342cb542980f250a2583cb1509962c1aa41c0a3290316c415b547f8f9e0d523c2c21d267d166e3c281ce8b33166428a859aa8fb0f541f5547ba55a0442a3cc0f9049e0b7a9eec21727ba044aa3bc04501ad51d62168490839306741b5820f28ea072408281090ed21ddc0c554758f021df43bb874d020e062aa39c055048510d621a846ea8bb182ca2e547180f2064aa37c7790f9551b63c281cca8d7011c043417982f20cb2a34c3f328cf203441f54658302124aa31c2e917154d8e9c993630dc951863e6884e9877038406f8c3aa72f1ca49cb545f87160e24260545d81fa0b7a1e9c3d303661312a2dc78910211f4e1a283790e221c4ca2647858f0a1f4a447c19d0d6a223c0e754598eee1da2a2bc7870dc9515602580d6a8a70dac3e7874d06a6059ca28c2ef0661513e0cf84b0a897091416d82d90e3a512aa26c24505be512e1018332a89315cc03683aea73f03f49cf54478eba1fa2a22c2a500aa1ece3a487b2a887182c20b544180e208f4a1fc57705354c2e023930b005950f69b19392a78f1af49e354238422052ca118e7ea87711ac9585439827200b2a1bc0d90e9950d6411883ca867052c0e553ff81c204429fdd3ff054e0ddc0fa81f927f550c639b9326a85f06940d392a0a85b06d4104474582d605a417887c10e894fd60ce93f4a85706940d3802ca7eb0d949fa542982da064a994c21f2651509e0d581dca73b161c03d939ca84b13fca11d3870329508638887170de921763ae885ca83f177437a541d8d161c82a0dc5f907e519263248720a833086ca0bc73706ed50562fc82d0a8271c4c16f541181aa0b12a07c063010d50362db82baa8171cec3c99304a8131fe41dd5407841e3cfca02c3650bed500e2c78630a8031ca49c953ff854e1c3c389836303fe4f4a9fec83f10ca4aac41c931f05d2037c2f992f710ee09cc089417185ce05c29fdd3d327f31c641b153f7833a4fd635a8354a7e716c415a53f18aa64ac23fdc7fb107d4fbe122833304064b3a9f6c84b104611fa9f5c0790225188e06c81e90c454fa60a2818ca7cf4eac30f53e58b7a0faa9f1c21700f24f8627f938703254e56397939509f9181616c82df0c0a0ae29efc79d0fd1045603c811527bb4ab427f53dba5520cca9ecc0eb07e94f5e36484c6a7ab052c0c745db8bb614c2343c17708fd17de35a819d06d61364394821109ca20e441d87cf0efe217c1aa8353039a073c37386e5112e024c2d286370252171c42b92c50f7a1e4415182f10d0e17dc42453d3854e0b72447c6e70f0f1e1c44753d1853e0b0a9e7c16f03254f360d584c4a79717c41f953c98d6612ca9e3c3cd09894f162a0939127874be42e553b784224eda9e0c3cd277f06d436484c4a77b052c0e646fd8e3a124a311c355053e0b7230ec6230dfa18729ddc0f105b94ee61df83eaa76f13f49dad31b039d4ece2a58596a7631af426253af8be20e5c1fa53ad83da06329d5d3a309fd4ea619b8192a74f0e5c1dd53a5a7264e8e420886890d721ac08953a18c020b729cfc60b05b94e76089886b0c414e6e40c87e4a7331acc2585397a7264e56373936390be20ea9acd2ad02254d0e139908aa6471f9c3c647b58f6a1e3a98ec74d10714c3610d8378a617017402f8208a60715242c952afa55e13f297ac1f3109921ae3b3886aa5cb1acc41b52e181c2044a96cd07f0a86423a79fc7291137) (q (ReplayFast.packedGroup 6 0x13bc3f055a389e213bc27983a90756147c00d83d4ab4321cc3334b0986620ccc17c824d0a612a8e55195a1160a136458455a1899a134c587559f95f62bf42668a9eaad355a43f4541581d65052aced5992725566e39784fd2b334e8c31047578eae1d02acbc101082d5656030808aab270b2c1205591826e110267dc4f109de563264fcc9f19f5563e3219354ab1b04dc21d47e187161f82ac5c0630755327e27884f3076633a41dc83ab00c6327a374c7290dd15626399938eab0f132c5ac55858d9206d41b155838b46552629f9548ab0308b414a4aa989ca135432d84fb24fe1a92551caa315522a9298cc731263155fea4c845b269555f602d824090371444214463b8c7618f41a947c390361f0aabdc79d272155e635e84beaaef0adc28f8258aaeb0a148475573812a02e2ab8c1ab098d55be04a85a3078d55b6192825a8de31afc37854738abe51caab5c81d2ad31dcc0a855678ce61bc2ab2c69325214aee04a85a325760f1aab1c03b006a39e29cdd39b071d55861309296aabf010c2a3838eaabb151431b929705e21ef43c9555ba7864a5aaaac12d2aa955662a3955780864c12aaac63d08515406a80884ca9eb010ca7a52eb808a4baa3c7c2f30f8a1e3a04bc5bd05810166113809700b2003aaa9c13702c9554628b954f8a4e19e2aa6c5a50b95552e9598240a9d3010ca745549871e4c442e3554788960e3aaa2c0870525547e2a4951eaa8701540c4807ea9d353a494b554180c6545aa9fc69f0cc954f608d808caa7718cc33254e9a9d21e6aa9cc5a5014954de04a84a5079154d63ce8234aa6708d4a97d2f90b8d216ea97885aaa630184a35552f8eb6542aa96c643269554ae2a58465256154762d1951caa531b6496655278db253eaa92c5270575548e2a48590aa430b1c15f85b10575547e3158590aa3b183c2e3551b8f921da2a8cc13505fd545e08d946aaa2b4b4c0c7551384ba018414e55118c8604dc231934aaa1f0aec160550d81460aeaa85c093017154263f4879d0471541e2dc80ad0575541601a8238aa0721b443e550189d603ac0f954ff90361e6aa7ec57300da0972a7dc541260a53e697c92cca9ef010c2a394f5871e1fa4a79c79d260953c604a94e6a9df120403183aea9db02742d383c8a9d7025405e54e98fce0e3a975c06325d51f2e3e58779031d539e3cd875b017919863cc88550cc153963218678a9c7050432782fea9c302c49e8538d809e4e32a6fd43b017153761f38630a9b705444398664a9b314d43a354d7814a217405e54d5812602f299ac5a5266950ee3ab87968f2b013ca1d473f8f2a1cfc3cb930f0a7618642e3850f0b15534e01f81510ede4a5aa68c481269d533e2b383aea99b18f40968426a997154c2328392a877154ca1d54c990aa1e62a63c46b298b013c95854c38aa60e4aa60c54d072552fe3219360a97b018412a54bb86d61ad4424464d845e08b416d46498c9a1922a5cc6b50dcd52de01f8232a96b1a0435054b38be60b9c310541b81d6506aa34c7110e3a18c2a1cc21701c251a427f53ff819a4f4e10c81dc8e971d2c94b53b5836a1b2426153638e524d8a949c21500f25092946c0ed01de00b28bbc19d0d6a0d4a572c5e70de92a8610b93fe911f085c27f46a385be1c4c95240c9843e03c4064942d05b9166e26c81ce863705bc340847c81930c6c067821f01e250c40648411287208f41bb837118361c8c1a08aa081930c6c92c92930192033c55540c9a966087c078831b28724964a578341066e4a4c994888f0b364ed4568872f0422028c05884d9157e2b3c341858501922b9436d86a310fe210479f4b13a2ee0ed48b64aef85de1944188459ba96608449499431053e0c6c05893291626136494693fb0b362bba946d43125262b32447d4b30422087c949943101e20c6ca1c82d701624ca49468b1116261cb426c888f15de4f4c566528d8636033ca59831b24b24a4ca1893290b320f9c9468585159d4a3656884d9251952ce949831b019a033c54c54b1a33e3d0413b90ca978313645e054af843e0dc2a56c27b21154a4e18d80cf2525166e0ce83650b35223e1b2888e95cb087c1bb80f115ca065c628536f8efe20ec9c95293a95a4a4c9b7821f24b20dc41a0872917162fbc9fbc16d00fa4f822cdc59b27ed52b610f833706e14a4e10f929306e1527ea4f94ad213e09dc8a854ad850a09fc83d549f9d9a3bdc13c8e9ca5270c6c0679292a93b0854a45547d907a20fc43d886528fa1aa2949c21f282e4964078943906820cdc9b78729042a08f427f8599107a20fc3e4887b10ca2a745f685830d561aa4949947d8e0e186a949c6db0db24862572d3650e2a1c3c949820904b62b94a4e536fa8fa4dbaa45c4ff28ff2a743e6c7cd108951f610f872306ed4dbe10f80f1287208f49b7944f86820dc2954d2a9005a0bdc198543985be50b63898376a76b033c18d536f86364ca40678c23042a13fc41e87c9153a2fc23c1c8650f054d5e341833d0d45496610f8b6098c308440cf84cd18a34ed49c9431b843e0c6c5b0c34706e12ba619e94a095cf101c1d64a9d867a05b434183208637087c1b8831b10b24c9c39b80f10e260b7c39c8723043e522c9948a9c95cb08bc157943906c12a761a093570a420cdc2cc8061047a0a7c0458015008e2a749fd82c705fe16f4188949f0ca2) (ReplayFast.packedGroup 6 0x191433c4173aade168c1f681730b8d38d605182b89c471c4c38c86ee9c17067c6b84d97842207326b8c211039d326e39694a296a338d4ad48d96893331f40fd82010aee126464d95b51ae233cc71c80e5028a07642bb80e51c96070c27884ef09e60f5c5a88e269ae30f9464dc499193631f22acc2e90225138e01f92dd252d12669f28e231a8e14ec2ac84e3093200fc94b879b0ee200fc9578df5025637740a981c51bf9138e2bb8ccb09c515669f28e230ab2351a669cc7d26aa15dc6b880e507ca334a6b8cc7d1ae24d5240dc4a5103654da6b8d3ed1aea12646bc8e0b288e11946c48d7d0a6e18d41f28cd307ae0f8c6b88d850b460032a23d35b1af14fb66bc8c7d07364d561d98d6a893331f41d9844326aa12629f2c3b318f94d569f684430a324d542a993e4a7db110c1c98c7d08860edc9ad8cbca7cb4f94732844f1c794f9622a84491c8d1fce3f9879aa55f116cac74e31889e1992711c46526b5382e2ae855f18fb56fc63e4dbda9924a5a6d0c4ed09de2e145c384cd162d345613f95049957099c13f8caa9a0f028c15b4ccb88d24d6a64fcc9f19c932de030949489c7393c0728ccb09c60f9468c4ca38aba1e7a64dc3b31bf1323e10b92ae98ef38c42528e428e8f323c5ba40e581ca0f64727874701ca138c1eb8d188e8f31dc3a380e52b52393c69e8d5b19360f5c6a34c9b8b4a024c29a837d007a326c6b28d572b8e354c222932f0fbe1fa43f188130eba4c3c18280bd0b96350c269955499370df4228953926224cba63bce4f01ca34d4ad18e1b0766395463b8e0289c7138c1d98d1c8e8f03943a38e4f1936568c6d04c9b87ae0ecc6ce4c8f991e133464a474781ca0f6407295a901620b0c38f87150c62393c11b8797261e14ec65187471935328e11b8797261e1e6c3f3803b0a76110cad4838f07ae328a3a3c4ed09de18643a385c9183230542d284cb1b25328e7018d8d0b4a1d1a64dd35b1ca908de01d823698ff04b41794a07a88e02f22bec6350f2112ae2af805504e6090221dc5b10571108639d84210f2105ce307841681cb393c07281731a5a348421d8d1909563474271d5b10772328a255c3b31a3110ee69b8e4f1a5214dc1cd8d250c6a111c2558d1d0aba10ea255c4f109e60ea42ab843b801a0f8c2d18d34873713c42778459087505ce072839b095631fc2be8c772b5a393c27184ef1936396471c84a5140e341c0b9457d873603942558c7f2b5a393c63b8cb71cb214dc71c86350886393c2be800d1a0f168c1f18e54996f396438d871509de38e422384a507c61bbcadc8e5498ff389c63bc46726b527b63ba81928f5b516c1f9465fa8b20632255d5bf0955156e07093dc801b12941c0953710061eb440c878d001a10a22acc2791b3905ce22384a50c6a14dc1c0953710061eb442a88190f1a197c21184290ab2156c2ae86d10dae05cc9f644ab93da37e2254c4ab09524bd24f6c0e50736393c29c803d18ee0e3c3f4879d1cb227b434f8dd118fe355c133823898ff393c63e8d7918f60edc65e4c7d89e213cc6bc83b11c2131ee023828b2b2931de2288e5893db27b472c4b5d89e213bcac849ed807a14e427684ef08a20e3c3f2885513da11b463d8c7f099619a24f6c4510a7213c427781372a7611021cdc39b1c7a571c725439b81ca0e6c4f6841916b356fc23649ed88ce392a42bc04f0beb154495845a99afa0ec470a40e59c9e341c42b8d0f01ca0e6e9ad8e4a81cb03941cd844509334d6c6fc439bab1e13b427884991c71039607280952b1e0e6c2528df50a7200f41c787e90eba02f40e38de0894f16c42f4439b89de02c40fd8201073607745ac439b816231f41f540e5ab1e388c7158df10a7200f4222838f0fbe204c68a80e52aaa36f2072ce2b2b1e388c2228e31007a14e41c787df070613b427884f3094e2d7463b8c6513da107420f80e5196e382c2ae839b0f221cec2fa809307e6203c2d44cb789e213cc1d58063077232da5aece2b016207ec10084cb099a4f940ee8b5ca7cb02c40fd82010bce07745984d1581624f92687c553298931f627684ef1a1e31e460184d90bce31f2687c4ed09de135c26d8c130bce323242bd58f016207ec1008d2d1a42076469284a509da13bc42b8c03166a135c6094857894a345469a85350b4654dc96188571a1d345668a84ed09de2d645b284d50bce2daa683ce4f2aae34b469080951a0e00ec97d879b0eb602f468ac1c71a294bee29d92faaba31294aaa4d0f8e8e343a6dec3051b79555e231846b0886393caab8d471ab6354c6a78539007a0e3c25287df102655541828d42aaaf393c221846b08d237e401d853b071e14ec3f4879d2aad573ea6a944710e1393eadf8e4e96bf1a8443d884a96a312945a8839716bd573610a95cb8e5a4e4cae4d27f0d51571e22e8cfaab8b18dc33355c382de085439493892725570619f92d6ab7f13b4278849eab7b4bfc43855bb8b46205c40c88010fca0f240008870ab731b6463e55b78b4612941e1443b88764d5400a8519256156d622f958eab67154c23294c4ab6313c4279958aab5f4c043f255ad88c233eaad5c5270881320627684ef16ba31f42668c80ab5313bc2799569815a16e41ea447b808255a4974447988f611e41f883ef25e903a600d80d681cb0394074873aab4f21ec354559f89da13bcacf55a589e2)))) (q (q (ReplayFast.packedGroup 6 0x1b943c381ccae3b08f414a543da87a52e2b84c49f2e121282b8dc16d06822fbab8cc2b7014e0482b8bc16d2e215c5613c82611d715c4e0b797118e524f82b87c12b09c55c3622c8494abfb0d045bd43918722104cafe570b8b120ef2b84c42d2ac95c1e142826b04ee41bab81c34317bd1d5e3ab80bcaa2b54543524391add60e42b26c72d09fd591e9c484f8aacf0424a114bdf85ea1ff219ac18106690e46afe86012dfa506404685d92ace5934b7f96fb2df20cfc1c896472e0e1364574970314c50e4619f95fd0c021764ab396f928325bec2ff82e300ee2f7c1c89707881e5c021c8c5eb01c21c94b49943901620efca118be107220faab26c08d15562e34b23840f28322c5c3898b870e521364b269705866e0dcab26d64d2e070d0477a570194da0b8c5f146e9841a1c9426c943d0dd15bfe51182e315795bf65c58a7105c62f9ab7dca3d05c62ca2b7cca7305c62fa2b7bc16d0eee21ec0c98285017d5bd603b8ae8ade7306c19e8beaa6f34de49c956f1848a0a52b77c21504262962b76c72d17a957f699695fd2dd71c4cb74c34706e558362c1960cadcf0d043b155fdabfa510cb2456e594da0b9c5f156e38e5213549c956e185ea0c42b6fc1f509855b7620d847ca57b05bcb6592bd03255b6e2088c18adb30854b0456d7848a0d0c14a56cb82de5b2ab6ac1e7110d5b4e85882771e2d5b460fe8334ad9f05b418f56cd8e5a5272b65c3972d931a0423f56c78e5e13fab62c16d031d5b0e39784f6ad83160cb0456bfad1a1dd2b5ec14505de0c42999c1ed07e94a669999298a15b0ee41db90acad770d1cb1356b980860e3a0c1d2cb03055ade341833d0d515826397960909fd5ad633b8554ad673cdc30c8f38ad6351640c7566b8cee59aab57c6df0db647a2367c6cf10915ab6250842d093d5aae2b0839ead530b2c42156a78e5a5a960c992d30d495a8e0c08332ad43168ca99569fa65a105ab4ec34705395a6e0219296aa97552c3c95699803a021ab4bc72d2d255a561a38762ad27085c27f9691a55a043aabec5612af95a3e2a58312ad1b1f1c19046578cae1e42b45c03b2876542ab44c03b000250eea1d9296abfb145c28a80c92bf95a1e79c9239076a496ab42c7190e261bd2b41d2ef07915a063899326acff102c5c3567d872a124a9c7d32d1831065624b938e832306540f18190acf7125c96e56798f920c7a0e8c4d91e7e4c6c0e8567788ae53dab0ed61d162d5926b248b8914de0b8c5f25675875a03e416c55ffacca01b4aff5673835a4a82b38c28304d241bab37c28104d23a5ab36c5891ded59ae1c88554acd3017c24a56678e5a5882b32c06d04b1598e74b826d1d515986752826b20d5597e861861921894b5634192d5285159761a38598acb71a0c55452999e6e4a647894f259e4a3d0c1d98f188f6f01e43db5659a91e0adab2bc68302da4bd2b2ad0c304da41aab29c72d2ca3085427f40e9802203a2b24d64905ca0ba4530564f957a0b94555564d96f62e1cb25c16d27c11e863d08240ac9329241738b78ac8f01e403e8a48ac8b288cb21c2e7157959065ed82e714c558fe524807d144558f6a04880aac773a9485783b5216d1fde1cb93a708fe207c3fb563988ce58de20884a08ff71fec27f560d8e565832b1ac33d067e2deab19c2112c4158c69c484feac5f0e5c23f5463a8c629c2b16cb7b17160cf4555562b8b122e22b14c2030241589e10f8378ac4b29c4b11c2e717cd5886ae484feac3f1d6cab9561d85d228f2b0dc4430941569e42084f6817f1a0c35440bb907a1a0cad34001817e000405d56198602075a991d32325d1585e0319346ac2b49fc27f561384320334090561190e24c44af2560f812202e2b06c6830c361aa443d8862ac1703c416c5609907e219430d560783ea07fc09056058432075ab01c16f27c1580603183acabff182ca5655fd880e1832afdc3fb295957e636c8c20abef2e242c18b8aabeb002c05e55f384320482af8c8790d4957be51e8a6506ca29caab3c7190e26559aabfc5190a2a0c94ab6801d05fd54ce2a09532a55f4abcabf5425842a509208ac213022954fe29b953eaa8709bcaa14aa98e4a2aa239fc2790e7d52a626594a88b3708442cd5429842650a2af6d5dd118523fe10888fea7cb085c9f24e0b899a382aaf5c03b252d57a601f9296abcf00f41c755e58a7e4b3227dc4e509f5578e39685ccabab0a3caea54958e6e0de20bec17d29294a463499290a8e709cca3955638086558aaf0c36522ed577e22e94d0a97f0874a134f3f84223cfa997c37d265d210e1148842905b0894416488386761a0c4415483857a520a6c0c463297d334e6698d80abbb0b8c49a54f58a8e114ca7a55db8c322e22aecd49f04ea0a0c75455d78126169415142b38c0a0acaa32c69328c957562a59372aba7158c2b28720ab8f1cec3c98232a72b13649ca431f8d060c7aadcc2a72b0956569c9946707e956460d584c2a4af495c92784a52491555e0248086aa7701f419c94a6aa73148c28d8590aa0b01ac1d554ad8ad60eb2a51c067041152561258332a8f70a0414394aca8b70c040ed474b8e9601fa079c4f301e60822948d2910302116c24948ff899a4e4a47ec8fd11fe14c2a23c831102d4fb626b90508c07180c29853e585ce037ca3d84fca6ab03842f883f4a5bb088439c85068b8f) (ReplayFast.packedGroup 6 0x3b74be78e9aa1bb43749a19060a1bb09fc13290dcafa33b7413e8e9aaf9f09fc1338eaeaf9b18d433357cbaf963c2474f82671d655f2ebe590a904e64192be5c26504fe43b2be4ced921b2099484357c787ce5a12be2c56326055f0eab2849e9da745b4a7b908a96272c4c76e8ed307663b42589cb13076e0ee48b157c19db2421c13f9192af7f19cc3369370af7b3b648b483b522e5193e2a08535218505063278140af7700fc74457b98a7e491aa44d48922dd5ede3398554af6b1cbcacc570d89425c3424f5443867a510abd9d6c70b065662bd8c5830c414136826844b20615ebe0cf84cd1b2d5eb68c99173076645a2bd5cf7b2326421c886853b2d155b0e7bf869f1f050c76341831ca7475b0c9d1861caf5345348c9869f232d5e9e09a81649f4b0ed47d253e78e5e4f9a9f6c14b27d950ce106943296130d0cbac8b08a8834dd4a20934caf4b1284218849eaf470a9c16047d59e7e1f549fa57a1819e0b1abcfc51905fd5e7632d84d526c55e6e11782beaf33016c1215797830a1d32bcac16103bd4ef626d93bc91371c9444d47f780f2160c340816f0fed5e4e274868125e95e460a2818eaf1f179cb42578d8bce1a12b48d69127255e2e39686812c4105060a0843eae4b0bd4b928360af13051418956ab80b65aaabc3c045010d56563949594af0b085cb335783874601babc0c72d00f24f8c0f69692aed71894bb5577f85820ddc05181f52ef131fe31b8c7eaefb00ecb9456bb8e265aeaa1ec4d9287958660d4961906c159ce0d896728ff71fec1dd56a7842a5a9abbdc6750de55de638c83610b654aa68f0861923bd05f60be92a8801b15840065777a42647bc1dc8f048b6716cc15d57758a9a5912bb9c21901960482bb7c56b075158a60fb9628a4ff1c7424a927f0716180a87ec66d21f91bee96886faaedb0d8415d41d184220742bb5c5492c895d962919764a483490494783b324c15da62c18f3d24be0ed491e406780ce0eb2999c681072e4ccc23f573b8b660adab92c1fd06615c7e1dc8e7c8047008c0b256fb867a5beab23c4d72c8d5c063ba9428a6df13340cf88888b3713649b7859a8bef0d1c2fb4605803603e430256fd87ce2162b7dc725041a052c32d9442a4ff49fc24a537b82964deab7cc33d0bed5a06466833d11695876b0e8b38a8cf0e5ca3384feacf3135c0a5821300f213e4ba0883b03ce5c7aa33d46727b1595600f83ac811f023c05f55dd84ee3ad20bbd32d02ed510e0b686832a2925ce1c583872aca25caa20c1b1056d50fe38c87132ed51da6b3c876882ef5a040bb527facaa124a2fbc2152c9a49fc2fb4a678cda1bca0bbd4430e2605dcb7496fc82ef510c38981772dd25c020bbc71302ee0dca2fbc72d288105de38992a52e4a510c0bb83472df6085419b872d09ca510c1c896490bfe0d04b9d85f714c2298c5328a672ede0dbc0b6819d01d61da22fbc39128865924b9d943f0e321c4caee97690bee4dc4bb696f8ae771c4cb9d977183ea0ddabb7ca492dee298a2fbc72d042a13649c9883d2ede2df41b285f6aedf0b8cb7b8bda8bef24cc5be89370bed5da64b382e312715776aee8962ae7717ec38c836106c608c417e82b7004e4dc20bbc72d09ca50fca2183910e321c4c5668a23157a239c4748a992ed217fc10b80df26e20d145618177085e5cec41c8f3f2eda2b42b9dc36f0bd61c7440493d92e760e543a6816709295db6335976b8bba1bbab92c713254a1c4c1b98347066e510cb7e96fb2e021cb410897692e4a135c73f814b28464e2441d81e702da1dfc0e581090682298ab92d72517c15da6b7f8aaaaecf1a04a5d57658a521832bb1c215155150fe3899327287d5d862d585e8aebf06a4baec2f506c15d6e33a9754aeb308b4118832eaeaf49fc35357558e321c4c37957538ef221fcba8c5830d515d3e2b18592ae9b57841b2819d28d959162b18590ac83160c3535625868a589aa1fd43f2886183cb4a9648a87f510cb1287130c1e5924b2296e5287e59041a28372a87f085439584ff107a21ec3079649067a1a0c5748071291608f41a3943f0d51180e3038602ae970b9c5ee574989424b8aba3c2fd06c15d16392865b0d495d0e19b8762ae83135c0a584f92e7f4e1c0c65039a05e40e41da8e8eae7b06a49a6572bae565b2ab9dc7190bd607a40cb819f07e62b241df8437098d25ae1c5838712e655944b557398eaa02f2a4ec04b02c950e6248848d02fe0eb2968c38b070e1232257c2310716193c298417789ca1c642f58ac3157e288c563836d02ee1a0c10b80e109fe50e441e8839077e208c424874d08fa12bc0cb8419098e2b223e9c3450fa609149685441a93a2ba4a2080beae6f239c4748530ae6b260c4c2853092f325dc4bc8530ae670be419853af901e4ebab98c2152c9a5bdc41e5389842a052c9c48e7eae5f477c13c909aae5b1adc0d184b0a17342e41da90b0a8870324a21572b8d02207c43c86a8ae53150494b5655885e1282a21d32d0c02510ab15c5832c55576613b90c28d571aacb2a46fb82f6124a355c27904c243fa353c6ab0df61a9aa31d463183d4936aec8281293d488678d924d07724882b93c65b0dc95c06b808b86ac671cb4b1956fbadf62c5ab92ca6905c62e02b7cd6f917195c8e05382b6aa7705b4a9d5721842a05b4b23571f8efe365a3c3c6b3033e)) (q (ReplayFast.packedGroup 6 0x114c68958838c82190cac85881836a1b241b0587f866e0de2a2bc51d0a5a19e29dec4db28ae4ef2c3ec5532562005c29854398a9619e20d7c1af00591a2e360868b07a214c2345c4370d1650e21e8c3d1097d4b5619e92d4b0f7080c24a53d7836a4f5a360c6c10d8a14c2c3cc79d2ef9318e27584e709ca31b424b8c628053005c01481648047004c0115877809e11849585865b0ca3512a77d5df0a4253bac3ac4511c9161ce023940eb0e3070c401986b9066137ac31c04d2561169e676986319ce3274290986a879713ac273809d0b4e0f2ac37c8070f3a61b611b8dacb0d753bc67845c38b46616c95c85c2a86b616ca1a985cb0d31e7468a5867803a0592c32c2371b35615627584e730a9618e6768cc919ce577c678585d89ce1394c2e586189ce13a431a8422a88f139c2748635088e6184a238422b0c3139c27286d9088e1372c2fc0a30059617636c84dcb0b713ac27398598b460f0ac2bc27d2bd10a961528d00b0ab02541e2585383865704a2384deafe3070c26f55c189ce13a40958424aac30f14a1ad2c3105d0a9611b8db0834307dc247409ba58a026c15281a10e750bc631e82f0a24f1cd41b951218b460f223dac5472ac11da6049968b0596142c151447fad8e50d423f412784521ed2092c127024a04a43b445db8cf61c74190823d05bd174e2e985daa173084c03b95c0a15b01b4bf84ebfa242449c1db8ebe9f433e747d083b31f6d3a8e75190ad21715fc62b983ac9d473aa475083b31d451aae35597f0b0a31a3c249584f8c024b3cc23d84705b5613628f85170b2d51b60ce946d27e9612e16d82dd01f2096a637c01b01ea096c9674b57872e31ba325c39716ad191e32586470e41612634587210c961252c23c0f5057161169a3856700ce01b496758438ad2096a951c7250d6a4fd495186e4b083190431f8720b07f0a2c046583d851a4dcac1dc6b3099e1b82c1cc15702ba4e02c1bc36102861b2436184389ba3374410457518d025d42c1ac6810d5160ceab992db2add5b260b796c8a7574eac97b5471842651c2c18c72f111d60be395888f107a20fc43d88650d421c1c31047d78a861f5c31b95a0b05b057406881deb0573b648c983b922d160a62b78720b04f574c2c85825b0261662c11c5690525608639c92a4b03f0ed48b8581da29e454c36c9154aedf512416f860b2edd606e84083b71d351936326802d2702018416f50e784c209d487342e1845a0b82947c017003e0222940c389070a0faa939d273251e129494057b18e565ec2c0cc5e907d5203e2f8872b0b06188443188691046203a0a6c03f252e1dbc0a65817904a203e4079332aa9f153caa785e8b02b190c21c5813852660462b48590b01f14842c8580d8ace1642c05c5f310913fde7fb9168acab1494b2a58098a42019a220c47508de19bc220580786260c2432282feb00b145428f85e8b00745ac1dc8edab003462c8b6844d1ff55ffe38c870f0c615ff633a86f6af671cacbd957fb81aa077abfcc0b10589163e2c6858f262d5fde24c8e4e82ab151c226812b29a5053e0aa8003029d5fce2b38594ab8f089413280552b8d5f3e13b977ca9b3168ca6c559d8e5e0844ace57c58386071c7f757b9991232542698b6caf6b2f4c2698b20aeb7161c30e55438066550a410c4c910415d562a397cea1fb16f4bdc46b98d7243f2b9fc7352dd15cce3469732ad9f0cf4b6753d98bf24f62b51c6bd2799599634996a2a2a315ccb3244a989ce12a2210c383084111e627584788f5b13ac3d6478f84561e3a3a2c16d0e8945268a89149228d59a60319668ad775ed4b6355ff8ada57fa8a4c3b3229148de10a973e8727104c1c99684a1df43bc855826724390e4e2f384070725299ea7b923687275d54b5d97c514ce5fd42f1975b07265fcabfac06329595fce0bb97acafe3421c8c9826721b15d56baa84112fc95fbe2c3960887ff15ac1ff9600afdb07f426157e1871e5f1e26e87e390621f8a05bc1c302a6002c05b5715a33245d41d9916a94cf299c3139684a2035f84b8a827f04ca4402b31c56d04ad4e968a691df050a3bca3dac5a70f6a210a30fc72f274a187a86ed66321b9299e53397c7058e179c533ca672d09591e79b8eb504ce3a92882cb7b170e2aac5748b8aa19708440a59646a0e33b7c13f908c9e8341c488290cb04ca3d02838d0711d56099c75d507184fe41c2533d6bb2f8a05dc1f18b130b561c6438983870ad60feca56801f0bc6299c29857ebad822e2abf4d151228e0ee47664e8188a20e3a73dce7b07663a02931c3b9076a498abf3c5890b0e2c42bf2c67509415f8e1a58b2cafc33adc75382671e795f7e7ab8fc103864222beec21f06e95f6e22894f6ae2b4324139906cae0f08bc1605663ae0e5c54b3157d98a864332838d07104e6432abebd007202e112c8064eaf84f63ababeac3132f4e0c2abe9c313064a0c4296cc54523453a5ebe992d91d523a5c1388e9ca5b34b6413e82631d714b6696c8ef6afa75f4c143826f04f641babe9d7d320c609cc84f57d384fe099487357cf8a7e14e486552438a7615042a39242a687468c22b8ffca5b3099c75851db88ba554a8ddd2d90a8a151c8b84f339e66115c22691da9e67470c22791ba9e333c647448e8d08963a5278ccf1908ae11347994f199e32113c7884ff7a32e115c7fb50dda1ba) (q (ReplayFast.packedGroup 6 0x42f62d8951aa0cf42f4833826d216142f613c826121e941a6834827904c243ea834d0bd04da41a27b1c26d1ec5552e0fc82de8b8f171c18455358c6e0bca84fd0e720c609b484f50e784f2439aa8ec2c701460b02a8dc43b056a029c16f4fd19ec6070c7e84689850609d4861468781e20b7a256c3bf0d121a1c23e8395095a10042f588489c6b16c415e8e34a92f5b1c41e87f9292d4eae2c3872f2755507610b964ca80758fc03d807915550cd63498334a79b0fdc8564d718a422c5628c85909623096c9a2806505b92c361fb83ac960f05b4a8d96ce96070cf4b0641cf833a0d940e74affa50618649424afd8596575a57dc0d503b92bdea9a887495e31144af347678822021a1f9c3f316221d9c57d93290ecd2a9e278941c87e72b3c3b387310bbe43dc2e9856907e619cc37b49098682096a2e9c5d3259d0fce3b383f30e62177c35cc59721ed174e0fc94168b1b148428c859687e71d9c485890907e61cc42ef90f70b1a0b0415586b90ba5204606a82c68ecf1d9c0648a368ecf2c549968b0d0e522b3c9fd8af1102220e441d87cf0efe217c3b38aa709b20d940ce93f5297235c414f8aa18b7a5fe2408d32d161a20443b38aa690233cfc58a4767a8324cec588834705d22ae22e9c5310ba6500a1f9c3f3265a2c321f9c60b15ee1c642f58aff16062c5457e84d9160e2a9c0d593cd27fe0efc51b80e107e620443b38aa10162536e10d81dc95fb2bfc3008b110e5e1c4c2f594db0c3e4e4c2de883f159e4aac5818b1515fe182c57b8713254a4c9c5538a3715fa5fe455054db84224a945534b03af1e2b3a580c0b1058d2bfe3008b110e26032451b82e92dd22ae257ec29f054e1f545784afb946e0ba4b9f8ab895f318d409594da95e711145724aeb851e5dac16f4ae58a8e579a570c36d02da1e22562c6590b821b823c2c6bf0e661e1454fc3e70de9025e580809715890eee06f8110817709bc13986a8812f02ec54f8aeb16061cd457d8aff265a2bf4572872d11f20cdca0b81f70bbe025c5598ae1145a083c9c9883d107220fc3fc931f25562bcc56b90f70aee5e2c1dd8af895e702ec54f8ae1145a083c17180df022202c4162829f080a2bca1ddcafd094201ecbc283bb0cf659f257dcaeb16061cd404b8ab301762a7c5708a2d041e1cac2c282e9265a2bf41b9833715ca56749c987072b912b962668afb0d7a2b92575d51d012e2acc5708a2d01762a7c27a84d9011a128403d8f3491f31cdc1b948f78d865d1a04bc34704be2b8451680bb153e1d8c57e872d224e2c0c26c96e90e6e2bfc27e883b10be23dc57583650faa52e414f809691ef2b8451688f911ee4fec0b88ad695c3087c1b8834715c250c457f4ae19566032456b8b010b0a0b94570951da65a2bf2570c0c915ae17cc9948b0315c202ecace8a9ea98f601498154158e6e589a579d41515e52b8605d8a9f09b2104457e40bb96022b14996821b06e20d1c10d941715fe02ec51680c915ae17cc1b893270e1e032c57e84e527162c0c3928ab30b0a0d04b0c8ae115d61a0ca5d886125ed02ee57e821b282e2bfc9c58b0306e20d1ca6383371566161439280bb111d531e1a08ae0a1a70d04b324ecd84c609947664eaf9d5e434a968c2e70be61cbcacc9830a49f1c945714f339e665f5a571c23f15c53dce0a095648513161414442f1825a0bc2732c12d2ab9060e0c182089cbf1c5c24a4e4b8a4a14742c84491a5a212441048137251938f629c97d88b27147c28b85929c57493c9114e158a4a14742c94dfd8a2e1642170c22f05c1370ea328daba2a259926c9d42b03ad35f608480b89ab71504a97977c9a5b5df401d8cf7ac3e1e6a660c3f72c2d078e3968589067608fc05f962110f2078cb464769af8a3d140e28f728b53356c2d4876907ca37f23d0c4f109e6621a2d4c5a91bfa1da63b494f68b5316a466087a104be012467b84131b56022413080611af933de3d098950a9a097c2ca85691b5609846be47a18f4237f467b83d71c5533de3d08dfd19ee15041f18e5e99ef33dc3d08dfd00764a5c3cd87970eb64c3c04a84ed09e602e408083e3082e547472f4cb7851e32da3d0ccf70076151c94b879b0fce0e3c3b4c4ed0886128472545a98b5238ac1eb8dc28b5316a4732854519ee1da413b8daa8ed3025401d92970f361d6c05c81091b5516a667b803b044a36ac13b81090ed238541bf83b71c9e152c3d08e2b012a625c6fe80b90b521d5439d954b298e34b23d0d5a91b265a2c2a385411bfa0f7472f476984ee16a401d84f109e60ec46be87691c5656a46c982cb0f411da63b48dc3b12e37f23b4c095070213cc27883b11afa0e1c08482770b5200ec11295b51c7a02e43aa875b258a1cec3cd87692a9604b4be78d931a5a03946e18e5f0b6211ac2b3864530f916a627884f300aa015c2d4589789e213cc1dc83b51c9e621c70a4dbd8a8a36f4be6554b825604a4aa558959c9e09e46d5554b9b86569471e525d8e3e1c541f18630a49f4974225924ea35704ac22790038c6a10a2800d1ab2006112c80051ab88ae11348d547a18126552c285850905471e84151554ba52e552c3c9850f258a0a8aaa5d54b252d624e39b8630b123454407e90acb11f13641089362b11b08740ed588b80f20632c44c1f706f131461088c50b10f159c1d441af836606bac42cde51bb6) (ReplayFast.packedGroup 6 0x17de3c380270032035ca56932d0bee23a435c8416922b5f1450b46b98a36148c39b85e10d7123a699687d3041e4fec05894ad11d224544e489b501c224e4b9f89d69273139479f88452ed623cc4e7819f15c1245648a8939099a5cfcbb58a0a927306749fd802b0a561f4c17f8939110e05141a3830892731c8cb744915833a0decbaa83651e7e1f549db8229280923a63e9820f27f602c4a5689e113a2270427580e106d60674b9f8a172eaa073c3be874d02da24122fbc8e9265a1f4c48f892b125e238c19e85f691d352b449180e10f0e02c41c3838b12220f9c474840f0e6e43dc4958577042e01ec471810f0ec21ddc3fc953b274e22be48f9565124d1e1e3c39281115e24542f088e9925a2444010851b0a46006485c80890b2a4d9486e48afad3e4a042de8787115e257c49c93fb0bc2250c4aa83650d6a4e54996894c915f5a7c94087870a56008428d85290a460064457840f0bc218ac04490dd04b6501c926898912f225cc4749403066e5c4aa03c385070e2c4a457d69f250216f4a56851b0a5217a49fd820f265a5dac45782e9280e285c4e8974706ca456aa03d7f51392279c4ee8365295122be1bd8a1b115e274ca038a0eaed70e241c5976aafeb17c430f84d92f8b1334505575baeb601ec43550b9870e0e2cab2892711c624bc395858521715a7e94085dd295a5a7a3c3c38507120fac3c397c52fb31cdcb7457c58a3614a4bc747878f0e5f141c2838907d64cb49fd837b0bc2283c457892d13a6286cbebd4051e7d5f162f392808f0f1f4ca56838507121e1cbe293fb07d65f142f389e71262275c4e384eb01c2083c0ce932d121a285c57088452ca62872be2c60f0a3614a4940978fae7e17a2bb8c7352ee24d323c3c60f0a3614a41c283890d9a60641c4838b265a5d543c3976ba8be12fc0fa948b8e1e0dda3c3c7d3005614ac9fd82ff0e4e52b4b7483470e260afc184830b06e20a7c0a28651041607e416f823d0f0e24ac4918921123e238c497892909ca03842f8836b0d6e068cb2b47878f0e1f544ea88f3291626d23c3ca0313a20d943c3575587120e2cb74870f097e5d1eba384d309b2280aba3c92b099624a2b54d6a909b613644f756a9924a13544954f119e222492b46c16108e559fe17a830aace319d4236563fa41a486422291f2a9730d94a5c563d894a3cc2a6dc389071655e2a56c60b070e0e2407e8400a4fb008400c8086a4a307f40fb81daa4630e141c590572462113c8185057870e0e2c82b83b324a2113481d5057a4fa113482b531d870e0e242ff8400a44b49d491a844b250d419e06a83ea9e23238c0108385003222dc04380791d1a3c4478a844d1d213c4622484451d113a361c2838b1d1a3cbc2298f109ed706aca2f496f870a0e1c91e8f15076e489232fc92512de27bc32f88fb04261044469465f92de27bc83381970352272c1b581ab13d6139c7b581df028a100c47d841113b241bc46980e100f2197a4b7d067035627ac27381a913960dac0ff81f5032e25bc469821719264e2c4fa84cb282e23ec4f8906f263a13f2a04c387071217ac2f8840113b125be4b78f6b20ce06a406480272a4141de83788fa99270e1c1c480df01c2324a837c387071605b40b78f628df303f437c5069a52a4a92833d4db1ed703544b74f63937255944f44c9393b21be44cc4c59a03a408c252901e9873086c0ed47cd842a226c3e696ce97570d0447c4b0bb1220b72571c4052159299e5d58bd316424fd4a0487d08fb35174a5682de896f1c8425b83668b03299c861443f8a9e5672206c407215900be01790ad080e0232017c02f00c65174a5682df01e20232017c02f01190d9e323843e847758fc5e7402f880e2c2c57184f500c6022c024802f291e08ec206810122a201c41ca83ad0a3e50c41638c391ec6419c1ec9069012a02e43aa87590eba4b1496187d90fd23164af38f6b0a1616042a382bb079243248548349038e132c1b34c59888612843554c39aa42087c1bb83710e461c3c1a083372c3230e4b258ab7157259c454b4c39974e2ea4b388b1a976b12042394b0b96162b8c5da8177081a01c41ca989317122e2c55582150ff52ed60bb8ae3081a01c41ca8b0b31262ed4b2782e50e5e08548738be6976b0e5460f8acd0e5a08548734b0b976a2c2c28a9076976b147c83b4b0ba652104c2f44ae380e20e545718b0b080e10445f18c1b17f616248374b0b95c659fc5718b8700e20e5420a8b8917162de45858b7e95c730e49968ae3080e2f440388395176a2c2ca188bce9617160c8374ae3a2a24cb49948c3905ca101cac594311616324c64a872515c6434c62c506fac7a4f6261cc063047610348a8932d1732311c56c833f080e311c8378c39068250c41638c29188a16f42f8960c83c71a0c0f1567184221fee39785830ff5439e2c487fa881b16642069616a13f601483bc4072c0141be8739671213d3daeaf385810a8e41dcb54906e9ec73dac1308f629ed73dac13c8f54ac9b17fcbfa563f94b20b9c5cc45ad8b5616b4390562182da0cf4a53561f955a0b9c510554baa960ddaae4c5e50bae14c2aced3370a6216c416e5599979e2ef455b93ed1645490e0fc871305b942ce9219755216614d4858555d973a0b9c52e46f18e6a1bc2a8dc22f00c60e1c022985ea1f74c3c2e450f585be4b3c1c8c3912ec1))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c356865126ba0084291837906820d1c12e9327282e4d7c983910112b6239445f8911127a085444d88a306ca250a451c8a309ea0dec1c4838b27ae05c447446e98bf25402214c38507120e2c9ae86ad0d661abc25f8a0912522404374814723e2480c90595bb08514d8e68881452a2a551c9b155d1835230e2aa3c1452ff54d8e0a287290a56146c29485232e6e08549c98839107e4aac0ef80b1042a139406688c7028a0fc44b38c3906de037c0cb9797021d34462218d1102c24d8aa8acf6b09965fec4ba540b93ee55944de53639ed65fec1c289750996502a688c443011611a4688535db11e4d8c10a88e29a231ca427a838707120e2c9ae901d2036344480f902309b25d1c471945f097e08540cb81fd03fe1c5c3568719092a1004493847912454d7632884f5070a4d7448a940ba06253dc7e7535d8e520e1c1c4838b27ae517c25f81f503fa1c5c387849528160d94471892f26ba249aa05c72913aa23cc4e6935d8d0205bc10a987f2a291efe31e87bea6a31ad435989cea54f0dbc944c3f1134549f650193d713a149de2f885f324932784a5689a2a34f17cc4f150f984021c82825c0430a8e4e6cae84269a09609d4134906aa097421c13190d8a05f151cb4d4f2d9e5a42ba7d8c3f113311efe096834b05e61efc9534f5f83520d72796d0b70766430a78fc385070e0e2c71583b324ee112c944442b89d2139c2154f19844a00ec04a940a9d6b021c04e408b8032008404e808b010d38d62a394e881173c6404e838507120e2c080808b215e42ec85f935d02363d7c01e809501721d543ae92c30fd23ad4af3408b9e320274010838500320e241c5808b04be3c7c915922f094a3cb47d8846d08de0c148d391ef2aaa18f4096881d0f8a1e741798233046a0d241a5803b0a8244947ce8e3524713ec61c4838b13d6536ca2f8f6b097e27d40fa870f0a0e5aa2796c38b070a48bc2238449247640bc18394ae9e3f027400c80210116097c080802b0716151c02192970f361f9c1c78443088a114c82581650372046cb448fb09e3302741c28389218248d493480431e32040408d8fb5012a02e43ad879b2ab13c6693e809c9dc74ff40b84eb58a1654dc86047bd806a3b8a04ec7bd04be0e1404e8f13071248ac28d85231d6a164430790af006a547c91c85a31dc71504a9792969d6b0e141c392988f7b0e141c3851b0a46165c94c459b8e52166a04ec09d070e0e14b30963b2e561ef4aee8ee3076a3ad4ad392b30f261ed2771c7bd070a0e1c87c963a8f7b0e141c392990a3660f41c283872c76151cb9592992cc2146c29183890f7a3c9c7798275252e1e5c98785912a3e183c3d596868f7b0e141c3963b253259841c487bc813b0e1c1c292992cc20e24b1d809d0f7b0ed413b96a1249102761c283872c76151cb958f19062a00842918ee32eaa0e2c796812d0c7a0e2479383871e3e0894b30852906f6577475a929700b61e4c39d92b30f7a027404a957d05e63b1473e82c90692543278cc385070e58ecbb583b507160e149a8830306023c64a7b53518086151c1c5976b076a3cb4b308ef304ea4a5c3cd87e726a20c14aa38f3aa6a3010c2a396612ed60ed47798275252e1e6c3f3838b1e5a0e147479351071d5dae18a8387070a0084291963b21f25d561f8825ca1f359841c38f1f21f209ac1c49249070a4a64b50d5390c1e18acb50925aae5700dc0218ea4acc30e141c397bcabbb598413095dcae2717cc2f889e52d3f52b44d7568187120e2c38787352c1b12fc50555a78ac25e627eec38507163f7491d9055089a49eaa9dd56513fd52a64e39565140151fe1b6836f1319516ec3d8400911b569c4465407819e0afa48ad747122a24c21f8c0c907e115661098558a6cb0ba407085f12739156603b8558858b1f542de883b053e1dfc16280b1039d4a5627588f4a50324049eb88f2a4bf179c1635227870e0e2c0b6816f217327047a0d56513f53c8e42686830d02374e466956511a926260fa8378901f1cb427b45f78436513a1f8c5f7101e1cdc9528989116e0d0446f880f131222d43e988bf067e0e1c1c5956511aa05bc20788db0e5a52b44688389292a07d4a2f88d7099a067c8e491cf1ba60fc44444989919a262446f880f2716536c45b88d7081e236c396941703f222d4967823d28fe23fa4c4c8cd11be203c20788db11c25064a0b88b7041607e445a889b259e20f411e87c91539203ea5688d111ba17c4275802100320e1c46f95390e56160c4eb88d3082e4b7424b88d5116a021c4c4880f072e5cac79187d3050222fa4ebc8dd0b0623442f884eb070e0e2c351839711aa55944c4c8cd0d060db42c1872b00420e1400c838707120e2cb4088b5010e5834b5b816d2ed221e43e38849063e1ab436982ef097e2384bb888d70d6e233a351c385070e0e2c92f9227088a494a2fbc6a30bed25e64bc8a130e5e28624bcc72b0e5a283a4b9ca1b13ce287448687f7140125567a091010dbe5f2a49cc38507160584237490984360dd2474c955140a283c26591008d73286c4eb89e71416287448689c70be21cac1b581a309d6038435b82132cad1a8e3c3821b0042148c351944f04b51a8e10d83710d72009c35181ff043614a4952945b0e264a5415c82da8f0f086c5b046b984360dc41a380d5254a1c4c10d83710042148c94d890905bd) (ReplayFast.packedGroup 6 0x5140a4814709b21acc3948211272620e4413819f09624b9441e882309ca110c1bd810301ce061ca3f818501b207b404c80df01c20374453898d132a003c3e684ad103a53320c3c3410625061610884d90e524e4c42284e515c205240a3883d10f6110c1bd947f115222240b7816b030e061431c8427103a5a5c04a800e81cf0fc426c872904224e4c41e87771082211427281cb01ce232c10f817506e22b841a0898c81cf05240a384d90e5208449c988390f9e20f443d8777108a13941c3838b06de039c4448ae102ce05bc0c38639084e20743e282f12bc2063499387110e1e12544a289ba873b0e1c1c589b72aca276a0c6c3870716374a073c0eb01ce06320e5c3f1118e0e74a188980831b026406c837b070e0e240ba889d11a21d0494e931d08022004b7488dd0bd60f1c45f85bf2fdd05d60f680d9043e033c0f0837100e24ea2081c3f1135e0dbc08180eb01be279420388de820708449c9884509ca0e1c1c5888915c205bca9d89c4816b067c26c872904224e4c41d877f108a13941bd97af07e20d9405a88b1135e27540ba88df01be3b8c5708a191756271205ac4d90e5208449c9883b0efe5ebc1b283f10d6620f43bb83bb016a040c0b6833d031d040e108939306f622a44c689b51dc6270c47c8337252502d639484d9033e08449c9883b0efe0fc4bd786b30776072c05a8839104e4b9404a83650962217c41e88230eee0dec1c3838b062a55945d5847f02de5b2420e841f031a01cc084810311120dbc38588a71356566c30f8749158a15742d1878c88ff0dec45589cd13fa3b8c49f43bb8e524e4c41e8777077605d446e88f917560cdcb6288cc87771ca49c9884109ca0e1c1c5817511960dbc2f98f22873b259c1b785f3109a1a04341896a82eb087c3949393107a1ddc1c3838b264e1c441b883370682063cae1816702da12544dd41518dc2228426c872904224e4c41d877f108204342728443121605d448086b302a222d41f888ef043e50c41b789070be60dc442683410d0623c20bac38507120e2c9eb88f308e60d940ce81450399054626c872904224e4c41d877f1072209c359819f25ca12c41dd80b501660544bd783f111de05d41b288f282eb227c41e887b06f63b8c48388f917560cdc1a388f1017e16244724151913e13643948211272620ec42f81b906f604ac0e0815126ba1b9c44b876b0eda194c2d188130f221cec98784270cfe05d41ce847f0f550eee26c872904224e4c41d877f033e128c0dc8c6103960fc447783bb27ca1cdc48348a1821a0e141c588a12d1a238a450c10d070a0e2c450968d125d22864508777115f20f4b2948a1821a0e141c3838b122a5594450968d09ea249c0b794a700e2127c04e48a18dc20cdc19f83f126762284a5788b691432474457833711421ca4272837b11f224b42f9983102e220e4a5d8920922b245419b833d2676247a48ac215070a0e2c239814502c2063c0b6891e8c7318e432986a491d340b41da90368dc324342148a1d042a043427a8385070e0e2c2368473028a594c41e8777031e0cf4be189c688530e1c1c5816f02da52a2086c651021a243450e86e12ca620f443d842911470cdc99d46e1821a2874486865112621cb410a84e5070e0e2c1f889b306de1b8443f8429067e0cf44af89c72aca28040b796531072228c9b780d901be03ac47089e7253a5892451c36f14165a04a2f9625032e238406f874c8dc32104b2944298e5a0e1c1c586a5193606ee34194a8821b0fc4688936309ea0e241c5810d097e24541c58389097e110c394865109ca10a445187110e6e06ec485890111c623bc48386b311fe0d941b785f3107221243408683128a23c20ddc73707160e2425f83850e521394295851b0a52148c10a9393107220ec42f88e906ca07040dd893d14125cd44d78a190d664f9437088df0b7a033c1f5493d842a4e4c41e887b0e6e1c4449e8c9b0d4e1a94341894512ab160c4e14945870e0e2cab283412e4a273249fc38707162634ab2899c927b1c4419b833d030e24f44c89725131924f6388836f11120364075929d13925c944db48e9925e2474494892d115e0dbc359980a91471944214838b071212fc39483bb042a4e4c41e887b114624bc45796e90d4a0cfc48848a387160e2425f865108520eec39481bb264e5ba49af88a311d222fc49e80df06de2222474d35f114608549c9883d0eee23a44d788cb067e01dc0c948e986de08549c9883d10f619449af88a31112036406f80eb11be234419f86a7263a161446e48a3870a061478a94f71d4d0eee39483ba821b1ca432884f50d5a1c3c451945f122a4d7408683bb9202238c47788ff0422070441f92ab2dd24c9c47288b505c60eea086c6510d5a4d7438787170e52139410a9393107a20e441d883f10f6217c95586e10b7a23a40e0893f135e5ba4993895b26d2237c17180df021924fe3948651042a4e4c41d885f0dc216f441e887b127e5c14352493f8ca21a0434191010d4e15dcb74932726fe4d7c4aa838707162514ab2893ea2030e1c1c58337067e0de40fb84952dd22512474c7190d5a24bc48e836f115e212435085f30aee624c49648af870e0e2c3408683115d228e38c86ad0e2e1ca4272838707120e2c0cb81fd03fe125420088a309b2238c497891d124e248c10a836f02de1a0437448a383ea)) (q (ReplayFast.packedGroup 6 0x21c03c80991e2a3c841d98f3c8133104446f821301c205b41b694db1412139c00789f309a224bc3c289d503461eb43a684a50eea4fa4746400f8132261400781a18bce5ff2081c3930d0d026604c81030342088421384ad0826594c41e887b070e0e2cab2872d070a14bc0b6833d036e051434186a50ca211ca297c079119912b6007809902060e1c1c581a12aca08842138ae908261014466872d070a0e244db85dd07d603840589692884f003c04c8103070e0e2c0d095650442104c45a841d11e20c7cb9f88e4863f162419d9784861b0d1c14d4221870e0e2c0d095650132040c396800f0e6a1cec20b8221061a0c7c41e887b03e61944379838707120e2c38b871928b50c7eb29941d11690c3639a987e844314bc28d8387071207dc0fc927f080107ce35286a70d0625520dbc2152c61068604c800f070a0e2c24f96708133103c29485230132003c28d852b0e66068447e89fd0b0606dc01080190ecd06de0078733034254e4a6d8411071223540f980791e5506861c3838b092e068428341038132003c1c3838b02ea27ecab289c1120a0cf4081943112f2283c256892b2ea624141068387071655944e0816d001e0e140c781450cea11ca081c905070e0e2cab289c1067a05b4a6d8a0311b6084cb8088db0206139c95387c70e9a06dc18f81a305de5cf44e8409988ee003c33a86e708ee0264186800e83071cb447f40998c72003ca6d8385071605bc33a8099125208340c1877508e60514110818e8307207c0c14221867e5cfc4a44183801e026433a84770dce536cb65840313b9026600786390e16060c39d842702de02643ba8193066e449a04cc73507e2109c33a816f09d211dca6d802b0042009c1c2838b0f8e02640dbc92b254e236c0cf81030e99060e3858639001e1db43ba873b084e1f1c33a816f09d211dca6d802b0042009c1c2838b07e21cd43a0809989da08843b184730de60d0435f947f036e02640c181a3286d1db6385800f0cea05bc31c838507161cec21387410ec611cc19b97908e831cd446d80772dd2253239dd329001d1c2e007867508ee13d4373c49f070a0e2c23646e1a70e13ea31cc00f095b0e141c586752d190c36a6d80210032104420780872a720634186447f87663fc2213c20d042622da0ddc38707161a040dd441f87120e2c42494bb0d6649f220ec52b0a3614a4291838707161a0434188fd2aca23c21e3c21726b10a8617a8308839717e4a33410f8b0e4bda086c2e9273902760ba92a724ee160c5af400f801e0274509810d1256043c5078161142e1c941c2838b127211cc3288186832f1cdc9864187942605d44829227070e0e2c20988db093e084c03c95652d4a0cf44e0410f8c1e043a0bac38707161a0434190b8821f003c04e810d125605845079277142e284c39292a7070a0e1c1c5858312723dac239849f14061944ab284e70d662d7c34189c0813b104408680210032021c04e84970396043c47188b7124e061c2018922821f008400c8087013a125c0ba840f032e0e141c58f6b02c20a84239810f061a084c20188d0861b100c47a41cb80420064043809d092e05d4086840f032e0e141c5890b125e237c0b08213021e11ca0cbc7270e4a2862087cf6b05420e1c1c4988d03fe043c2f5840113c617cc1f88994821f3dac1e3841f083a0a84328810f032e072c5af830d0b062372186c0df07e2160c4d5419791be279406f969e821f3dac1e3988d032e107c20e830d03be02c40e5890b13fe237c0b780790e9a1d7c08741cb8042006404395390a56146c294852307121a0447e88d513fa07cc0e5441f86d60dbc1f895d11321107627484e713ed0f1e35686b50d664d44baf80e711ae281450489bd0777160c96a430d9ed60a8410e81db032e4bd420188f502de276a150c0210032021ca9c818d870a0e1c1c5818d03e60e5c150830d078e01e446e83bb11bd0f1e1c283870716242c48383bb8b065da42529252861b0e1c1c58f21094a3c72150c8d7140a24043fb8a0883e714ac28d8529070a148c1c3838b11fa27fc46a89fd13ee01e42c1963d2ed10636295851b0a52148c1c4818d072e23f44ff88d513fa072e03c85831e5506361c28387071248820c3c07904265d0c95e4185881e286a086c00f021a285c0bac41111c2103c201808b092e25ca086c00f265a2414509817511b60fc44d1840713c203ac2fc810c82eb040c0869277141e10144f081518bf24a22086c725041a489c953838707120e2c0868a0328be12fc0cb81fd0e2e1ab424a979313f50436392820d244e4a9c1c3838b09ce1acc0cf81f32cae21344e086811e81040e07080df2491039e1c4838b250102661f8899106820d1c4da8943047e2a72007c1510dc22284086800f07e213643948211272620e43e7883d0eee06e4272837b01322824456899f06de039c0a2814902064d444e783652bc24fd40ce935d0c6e0a844ba87450e9a05d406f88d6820713643948211272620f443d87c90eee5b844de87cd153a5884b5b82ef04e60c341a3894881cf13643948211272620ec3bf883d0eee0e1c1c580b5139e039c0c795c302da502a073c337067a59fc4de40b586ca4dda04cc4d90e5208449c9883b0efe0e141c3838907164f5c239945f097e05140cb81f503fa1c5c38781cd092a0d944e68379066e570a007c3f1016a) (q (ReplayFast.packedGroup 6 0x1a8442697450c220cdc47c89e286f707cc295851b001e19e4013809907120e2c207840313c654e44f389c90b06196c9eb927313b907ce0138099001e0e241c5852f139627d49eb872513d6139c359837b03e62764a568407080a266446989f105ce17cc2c192c883e7026400789f50e4a0e2c1c4802713964f5c4f586b303e6003c1bd838b0712009c4e593d713d6139c2978099081e10444f888d30be2160c96482e71f610fc632c8653264507ce007838b0712009c4e593d713d6139c04c89f50e4a27bc265880f10721acc297837b03e621221bdc36f1f6107ce00785f91f6107be3ef92e883771a0c21441a3870a0e241c5922d24ce112c9384197871249c20c2c7170de5009e013800f070e0e2c1a6840f2aca10440c2870b11f506161bd8027030a10441c3838b069a5594207852b0a520d247b586cb09da02640dd87250d6a0dac32d83f10e72100ca9c89d7083a5d94390867b2e8607cc43f88790ef221240f7947125290616007802b003205940c283f1123a003c492852b0a360dec33c809900420e14291838b11c6065c48f825d067a3f6c799823f068e24420cbc1850a56146c007837b0cf224947ee83870716559424e4027832e061404c81bb001e24941f88027069214a415d865b0a56146c1bd867900560e1400c838b034644e4894844d02ca3faa0d1c185013206ec495800f124a196cb5486b50a56146c1bd8679069200ac1c28019070e0e2c045816509364d74ab2834b05fe40048d441978376003c7b581a313de280c267819683470614007865f013206ec39286b50a56146c007837b0cf20d2401580270a52196c26a840b07e20bfc15d91ad227a0d2c0d14429867a5d8a20ec4ad234e26520d1c88d0dc9065e0dd80990cb61c9435a852b0a36003c1bd8679070a0e1c1c581751406139c0d1841d27920274507840513c2065c1f781871c55065e39286b506d6212c43d9745066e065a04ec65b0e4a027220ec1750e4a1ad41b5882b0fb621ec426974524ee0cdc47c8a0e88170e1c1c59565001e126c04541bb830a0dec04c800f070e0e2c4fa893103765594500834d142e20847b58a0a869b104432e41bb81320dac1bd818512620d344e386a3142e3dac50581bb0692103c20886b911c106ee27381bb295a10244d98a1b083a1cac427877b121a102c214833d28e22382351c37b030a24c41a680990376003c4fa836b09ca1cb43518a0b0992203c37388388d470dec0c28f6b126110762fc85f313ce102450d434d87120e2c35686b72ae2282a0c2c52b0a36003c1bd867906920dac04c802b004e14a40ce841d13ea1a8c0c28a170e5a08449c988390dd20fc415d873b05fe0d349bd890c869b0e141c5834f069a444488b844b22291cee20e837b0132061450b82110e5a0dac00789f50d464e4c41c86e90d5a0e241c586b71416131c0fa944e8dd31cb427281bb06d61b9e42486e707e226ca373c5f90be6279c2028a1a830b02641bd841d0dd21b9c39581848dd30e241c586ad0d6e5832373c37b083a1b9c20189e68dcf0dec20e818506f61074373841111c11b9e275809906f610740dd836b0be2067410780e125ea10a448646a383760e1c1c4838b09a2135c5058a1728be12fc201840f03fa1c5c35689e71436125427585f10e562804c0b884c883b06e41b58099001e0e1c1c4838b0d6a1c9420e96a909a6136c208840f13d614bc46989f128be12fc20181fd03fe1c5c4ec8c9328121254275884d275e27a220ec41d001e23ec20e852f01321c9435a819d06d6003c106906f07e2266431c89d90d46101c06f88d28d47222420189ee8c7313ac374441d86ca02640dc852b0a36003c1bd867900560e1400c838b0cb605948fa437ba9b60dac04c800f044218e427386b703461b9c208841d081e0dec29788d313e2083c070872b0be241dc97a437b844218e4373836b0d6e104420e840f0d9a1344a9c81b9001e00ac1c2801906f605940a590572061107620e865d801e008400c849d1d691076110836b0c721adc373840f2a72068c27386cd0132008400c838707165594043837b0e161a8c32e841d116d1c2e04c800f11a627c44dc83bb8e560eea351c0210032021c1b588c70cbb038410980790c36270c32ac16d067a5164a14461b870a0e1c1c585832ed23c5c2228f30883b0e141c485e720cd0deea9c84e70132003c1bd88fb120e107444f88b50e5617c438680e10b06203443286a316be4f2c30d83990cba19541e0879e8dcf088420886e708060264007892311a25624207849d11ea278c23b872b0b064b541ce46e78c72088404c800f00420e141c386e713b2134420789e32a72160cbb4923d28d6415a373c403044114be04c800f070e0e2c2974639813218e4502872b001e27ac11083870716104420188d72a7227742c186a3072e27dcab289bd25aa240231cc40f044114be34086831ec512b62f885f91355109e1c3838b0d021a0ca054221801e12840454099811602640c6c00f09410266207800f13e614ac28d9539013219e450e818d14123dac49784db00560e1400c838724820594918418d81322874295851b001e19e4a9c89f300420e141c3838b099e242c9209231082251ac3db88de8133100c4f294db2a722864b89802100320e1c1c584110132021c4e29565031902664858021070a00641c3841111be) (ReplayFast.packedGroup 6 0x1ab4294452b8a46021423e89870e4e146c214943112da1ad4294c18b126a08fc2f9836f045a38544c188e70b0a1a0c54e8d7f28c1146e042847d0a52146c4b44529810a11f44b4818b0a4617cc214808508fa0dbc118822d066a24d44c388e712da25c439386b509d2260c340884b10f6161419f98348a470214a18847d12f9146e118822d045e0d7c1ae87172da110a692c80858852021400f822d002e5512214c34701090276118822d068a10a2042c51b251e021404e822d1c2a4372111c21b284d021628d809d265a02140c5822f117625444ae82e7042e17cc11189410a46243c10d852927ca2a8430f45298996251c0d58afa8a471ad4117836509b206749ca8aa1276d088e452818b0462088c1178f5f02e23cfc487451b8a46146c03d89348a37146c45d4523a65a02144c38729031657b40c588c301be4f72042c8d91296240c03b8977013a2854508894b11b2007c00b8a0d0e4e021448182131c2a08b474b8337031608c42c292d71d7227e411f8335137d0b8600f822d002e41f486a808504ca3b3a04ec22f0139062e0c5822d045e582c0c582e1265a105c116822f1131146e03d807d11650b8607e860b05c112b61f382c0884f0a442ca41c980ee06420c5c963031626c411785e70581062e0c589630a36246410d9417134e1c9c0e48427131e1ad429486e311161ddc475847d1192148c2569429131514a611785bd2821148e256898b11d60cf44d6451b884e263c35a8963031608bc23e82c1265a23242de89a1272a17844d344ad868208c41168429865e0cb43889888831712b419b8231068e0d04475898b0a3626c4214891912c6062c0a2814b062219d44cb44298852146e2568347127623ac4d68427131e08c400f822f002e0d9448c8963043611f4a0b88c9010a269c70a80770b0a3b241a58ee6895b109c4c7823106160c2401489b106ca24640b09456805319d44848028839308c4328830b068e0cdc0e4865104620c441a081451316258c0c5c8eb02da26b449d8427131e007c117801708fa2324042807703161dd43e396cf153a0d2c74c82611d7911f611794068317084c03b818a8393072448c8651046226b41888161132e196c214d38b136107263288231085226c4475830b06220cdc1a38341028a262c0b69329127623ac213898f003e005c464808500ee32bc0e48ece885319444d6865b132e23ac4d6842909b22684208840f080659ec46489a713261fdc4cd4429846210a449d8347061510a64d6833f041a1c94213898f04620c2c1888341028a262c05a838b0f01109e118822f06ba07d4a45835e883f08740ec440b86824c321fac7170e2226241b043ef872e202440f83f50e0e58ba1cec72d017d0e2e341816d0eee1f2443d818f2d9e0e263528387828a2bba1c2c48128910dee139827f20d50d36a8b811b25da017c02e889285a7189c31698408443151c29c908a83e7012404441a389a2136c26b8c8c832f1da4878418d831a3bf41db91f2831b0ed41d98f08830f1cbc0db4175876e46e20a8ceed07663bda073c3b50772472a04ec5e10581026614785948117100420b40198be60062015cecd1d5d009e122829280430ee48964019847a0b4a007c2210116009c007802b0042006404c88fb11e6039c3c28411081e0594471953909a2021c82b896e81331044207834d00420064043809d070e0e2cab2808b29b60264007802b2a721c2c0ba878502ca05440a58187140a237426880791d21061e1c283870b065da4222903282eb009c04c89d302ea233a04ec08b004e02640078021003210442079539010e02743c289cb13a6233c479817580f2186a04ec34d004200642088087081e54e41c3838b2aca009c04c800f00560e140b28151013a23ec073890709a25da20a8c02b00320594788409d8e160e141c3838b1d1a052c474408b86f6022c50b8099070e0e2c1a6840f2aca24342088a1b138e0eec470408b83e6009c0c384db013a05440ba840f011606340138099070e0e2c502834d0be255940738b031379061e214817482a302640c684eb0e4a1acc295851b001e19e40f9865b02ea133c730808b307622140a8819707de21243419287073a061a0bac08b03e6026432d872506f60634275852b0a36003c33c8027070e0e241c589d1254e05d49eb8a03099e60ec9308885083e0fbc0d1408b86f607cc01383890716022c267927d011607cc26786d309b6026432d8725031a13ac295851b001e19e4013840f2a7202742138a050be2160c7348b5e813b0e241c593d71ed62482045c1f30132196c045840b0139061e04c83890716103ca9c895524e505461c39260813b07cc04c865b0e4a0dec0c684eb004e0e241c589d1254e05d49eb8a030d661b944428151083d022e0f980990cb61c941bd818d09d61b540458429013a061c507442983e6026432d840b8a56146c0078679070a0e1c205439d870e0e2cab2839c8817103ca9c9240873b003c24e437b89ea08820c6c1f301320dec0c6865b13ce102c50b418d873a0dec0f9852b0a36003c33c8385080a0634a9c8f1f2475102ea5680991366101c20288e11436160c968439d86f607cc013809907120e2c4f389c913c21c949eb84e509aa203c4ee883d107220ec42086b3104621ec413885f3076102c1ce841d8d02106c23e81e72731102e392836d0d06)))) (q (q (ReplayFast.packedGroup 6 0x1e44a8144718b4616946a795a91a7907660ec85410a8a39ba0ecc1d908e256946e48129007e068c22194f7260a381c3cd877102a6070c1f28d0288e3051423841d9828a068c27684f109c610640ec44e3807e138c6ba8d852b4a359c31b871f10f9219e31b889e89c705140d184ed09e2138c24f847489c7138c1308daf0db2219c43e85110c6e4f141f28cef2b4a3372433c03f0e3f53cc43a44e3834600fc94b87990f2e215498784e30db2390c22c8e5489c7068c22186670a2218dc2e584f109de371c3f08e4288e3068c27684f103b3127c23840e59c9e22a466981a311920764271871f04da22cc6a38ccf01ca05144338473119756946a148b39166232c67248b39c9e068c22196b90fd21e7411b8c9e8e3f393c0d184431165138e66988c903b2393c45481a308861c7c27188b39a82367413394e88e3f1c7c38a94dc89c7334c727826d09da13cc20b80cf019a046c14b8da083b30f9472788a90346110c27884ef03b2350466c826701ca070c2718129025622cc6cc41d9a4ba393c45481fb040209b446680e5038605140ec88cb07c61c6c38a86ef1ac2186436c8b74919b1c6c103871509da13c40fd84f307c6105c3778cff0242186436c95b1190e31d41cb8ce89197393c0d1844301ca00ec0e182370f36138c3ad95f49193393c45484ed09e636cc6b282791192381c92e83e51a0603940e195972d11232613c81a3088653a245dc79d205d22de5238a410996290a1f0c5830b0e2c921eec53900820e3a1cdc0cf03c1068e38a81fb06f2068c1cd84ed09e20c1c24d8df91a5253d46ab42058022619a0d1c39b03461c6c38a855326b6232c102825f07ba32f46ab82651af2507c9b543dd9c9e22ecbfb420587c208149ad81fb1192232c1ee8207040232f46948189068e37421eec3dd116e567a465d4c307350f861ee88b709da13bc1f048c99a1e0e6a45dc23d195609cc65343e1963a2eec2668bb887bb1c6c0d187150dea0e6cac783dd11960e6cac783dd08a634946658e3887bb0f8c224844507ba068c2f388b709de37746f884a507c20f9c67243e1838e2cd21eec1a30bce0e6c45b871b040256a41f083dd06c636346ee8d1919ca0c140e397e31b6d0e6e38a871b03460e6c37741a3916e068c45d8c80834713b427781a3119213242678b70919313bc27681a316d613545b2439b919223444668cfb119e11541cd48cf9a6e114c46748d1888e1114467c3e31c0d2336723845111970f8c6fa48c9916e22ec64085e7166222dc45d8c810bce13bc46484cd1805232645b88bb190213b42f38c04917722dc27684ef1176561c5ad48bb89da13bc26c84d318f10e6e6948d37088e1144692839b1a3122de0fd820109de077406a88b71176230c463cc0b0996300a461c4d50992305a45fc83f2556044245dc20103f6077406a88bb09da13c42778c0d1826106c60248bb916e07ec10081db19f6077406a84ed1bc222ec1ed83e718ee1b7c60e48bb89da13bc60948b783f608040ee871b0e2a2a7a45ac71b0e2a5dea459c7e11b4522c671384a51c7122b60b08c38915705bc0db446d88ea2d7423648a98a6e14ec6b243f586820fd4b9283310e1e6222453c5d10bb214c2452c295011922860c48af8913f150c22886d92b5e21c244ec75529a9044610b8110913715242f4406b80d6528a44cc1b50d925d7244bc7352ef51f6e10c80cd0fb5225605685b9056d2236234849c911708f49a985692fed221607d802c90f3018c0f9486b821200d467b97ce909f151413e8af72a7d212e29285690ace01bc016482ba15e3a9401b90c52b0642ea40fc6b30996212441c9400901f125c28381f728e91fde109807910d65ec204cc569013115ae2b59828801f003cace443f801e10fa3eec00f2b911a2e007868a8d83003c36041af801e06ba3edc00f1b251936007864c8f6f003ca15458f801e163a3dac00f30711eb600793da8f1f003cbdf478d801e2c223c2c00f2ce51e06007942e82fb003c0be4603801e180a3bdc00f25191dd600793368edb003c9854769801e4dc23b3c00f11291d1600793388e83003c98b417b801e05ea39dc00f254100b6007802c8a63003c298470b8b0652d2374c6d90b911b9e333851101491b8e80982671f851b4e09486370f1d12b610884ac8b3708442cd434f8e5a0d3a35cc44520950c7e341831e8d5b098476646a38e565d4232fc2152755197602187b48c3f028cbbc461b80761f722cac54315e114be2a38e3c8a5714ecc2b418b801e0b240c59380816f00e405b452986725bda291c21126f1146e10b9690895b1ca4a1e4429841a5d021a7c33d2e610d2e115874485c3190c957426f841a226a04ec33d28510216015906120f609bc74d4025810a4e2c0124029aca60cf41c5883c804b4cb401280850bce5c1c012c025010a08b42148977005243541a589692652027417089348697062c11f973f126900a62728913042208c4117808526ea25b40ce818b06de0d2c1a788e713061cb40148337068225a4341838b160e0b344254029810a08c41858029061110a604284292652230a214c0850316040428d4025810a062c0128017265210a406b84ad0a375cfcaf644ad922608bc8838f6d038e443a23ec0352b8d10a611784ad2f350d7e01e94d4810b08c41178085286211f421485230a36261c393852b06be) (ReplayFast.packedGroup 6 0x585c02483e507c60f5c0858fcf1f8e3efc7e48fd30ac20c647ea952b1f990c6611384430a263f2c22c8fcc8217110c0859045208e3d2c2a0977d0f321e5c42a930f0632412436c86e6863354ac821410b8886042c0978f532a563d32097c3190a8204bc46a4319812a00ec94b87930f361e5c95992c30eb64c3c42380bd0632168c3d591210b960b9c26988d88633417c097d52b20a5042e1c08545046a1e4c3cd87990f2e4acc96188130eb6215498788d700760254c2a8847017a041408588db20b240fc7f08d31037a016cad38f1906320c5c3c5812f094a18d4be68423078a1b5c368847891b7168c3d580a505ce236681d957d1fbd235e7a795291ea123562a0854520bd234e01d943b108d234636c94f9046923360bd848e908f00ecab947e1906e211c080828f04be585ca6083e507c60f5c3f0846b1f823d147fe8d2d1fe91f863f08fc11e8a3ff41d88ff48fc3110c23384610fc1211e46694c1106e097c1eb83e307ca105c30788d108ce11ac42348d19f823d147fe8ff5119f168c6ad48cd906e0a443b148cb8b465a0a3f0d17321b215843f045b5a29a426c13090e2897b12f42da83d4897712ec87c4837906e0232464c6c10989211e8ca8f7b22fe464484391970076549a41bc4130b311dae09581c300720e0c3b581528fc346548c3917f21b246443f09196876302541d847e1844e144a38fd3bf0fc1144e29e85a30702129431a88470a26200440c871e8f8b3d6484e81c31f8502262a687c500920f5c203840101f602223e2c5ff2e9d1ade0188d7c8c773c141da91f6896358841db96b687eb1cb410b807b21cd0bc617a83f480b31adc10884fb1072209c41b8381033e12c441d877f0f9e20f43e4836b0e5a382c6cb835506a618ec04a8149028e0d2ca668889103a01643e28a9d05e10f4621683d083630abc0d893f905b922d62a497f28f7b1ef413b82791e8513b626d84ec80d301a40328208916700e40e192e691630f5c90348a9abfe2c2c8a8489f83a60822449c893113e413c228902c913f111422390349127413482d488b8d7e1bca43ec72d2d6e4b4cb10481b8d6a0d94c4747bda11e468413f8ee082fb0d0c0be463f8cf21e8431f86410c5218bc27847a1b01e19e2072c541046901ae072806a8ad703942b5434d81ca0d32169c0e505a516b607285ac896f039425b436781ca0d9a248c0e509211db607298488eaf0394c13464781ca191a390c0e530811c6e07295d28e2b039498c464981ca1922377c0e529311b1e072876c8c970394449463381ca4d4a2d4c0e50d8d13ce07292ca89e30394390420981ca0822277c33728f64934be844ed8e4a5c9a271c14b28851266072806b0759002e0058003017108b6072822d0dd61bb42ea93530a6111c641984dc88db4be43d543b1a72200eca6f40e581ca16a21c1d2c31026206a0fdc4130119039638a81fb01ca0de20d1c2770f7903960d180e5047a31f2100c54b3079068eadf80e5034608041c183b11cb20f8c36c8e548763068c07283832b7e13c427983b108ea11b463d8519307a4a621c1c23d0e361c5444597f70cee5212100c1a303f6080445a849908e205140e281db070511c6adf8d2909c611c4adf81a3088653dc6fc44e38346058424c88b52b7e0e0c0e383e519e51266adf8de2870713c4279864b16c5081ead583d481cb13b4278849f1aae0394adf8d791bf2151c0d18443093253a2072c0e5040e393c11281a308ca11acada87a11af234a471c8e1100b600fc1c1812b09c6389cad483df1b1e33cc04981c30ead138e3d08e11094a12642718291197a36941f283e319e621ac72a44e389e213bc2798bb3072e2f0a24cc2611b49081e07281a30932099c10384652b6a38e41f183e507ae39546798e270b46109ebbe92ef2a6d081e072849904ce13b4278849f0a76068c22194e91bf107662658b1e81cb03940ec84e30c6615240d195bf08da14841f3820703f6104c21381208c6718cc27684f3082d18ce0ec862b01c9138e1f181d981ca13c427984e303b2621c70f41d989c6076407281a30c661bbc3d08d1d08ce384238fd1210016400a377c4f109e6621c6f6463389c6039427884f30c661b64c438e1a8c6711c42a281a308865ae43f28855071a138c072863316b213c427995a5310e36ea319c5452b89138e23881d909c61bbc38f95bf06fe068c236863310fa15846c28d6b0086227a43ec545044a068c221887d2d72380c333886d0f22168c2d28df12b52363243ec5452b5d1c7e0ec847109c60dfc11281a3088636247378e070ac243f4b5c87df2b7e11b4319871e8ddf13b4278849f03b211c4271837f044a068c221846d0c661bbc87e86d91b12381c2b096b90fbe1c7e3c885a30b4a2d42377ce6f0dba37a2271c1a309c634d42338e5489c7068c1bf82250e2a1c6c37784f109de13cc2a084e308ce116469b8d0b1a4a1b642b086350e3e2d5c642471f9a4a129469095a90e3e3432271c7150e361bbc72c837f09de13cc36c8d791a521584ad68e390c6a138c5ab88b12b52363c38fc5a50f3d138e27884ef190a0f5c458447189da13c424f8d5683b307646b28d3b1ac214f411386d908e221f42718d4f2b46352c1bf85610f3d138e6b2887d044e358438f84e290fb18d431b88cb1aa51c7e27884f30aae15841d48d4a89c70e042388d650a7a)) (q (ReplayFast.packedGroup 6 0x98c849906504e242a2131c98d04fa098c8764993893e1a4cb8649918c66095a4c7c4cf1825263686f82672365262e0d784c093132f0458e49878a9e19e24c0c9812331261626b84d5164d13be277949e93071c8433c49819db60edc8ba476d8eda6144298497d8d1e15d2217c4a1093e10bc24a474b806a1d2a4bcc7c12a6925de28a85210cf1228601988a092eb430c1438ea492e70ee476f4971a0fa457413f8ece8d2b159434a42b598de0ad24b7cf7f1eea0ecc7bb496d9d3642041da907e92d7422c84083b320fd11fe7fd847f1fe525a69488e2292cf11cc25049638ef657ca4afc54125b11f0e7658ee10f863b5a4aed141233a1f0c8c4495b8426290a4aac33f067a29324a8c16d0f962a72193c203064e0b7a4a6c0791475252e03c8a5c9293517420b447b88ae11ea4a3c72d26da223a48ac7211229251613b826b20d9250e39586a892831cb43928c94927f13cc39d493d8a86151c87e90ce82ab06240aa47478e8e13642658b668d87159cc2845a989e216a4361493b82b600b23e1cc7f0f8653320a1d7a5028524e63988630926b178c2ea868c8c8f191c9a549318e2205f2494c06904a9053629d814c85b70b6c16e806512510e46c0283913095193600d864c924b249473d83b91f4924be03583aa925b01e452d492b809e4ad2494c63304b51b5e2a386d6924f08441078a58924b3e6c7cf83b71cf1248e22988929243224c22b920e8d871b0c298464d8022193248fcaa70d1e14c248ec48308e524662509298922b191c23949138dde4d2a488c91108a611548e14911a37e115c8f4490f88a240422b5c56b0759243648690331d260ed481e490d921a0ee41d98e8a921b3a241db902a8d1b1a44346853092171b040d784c4921348dcb2849079d4a430c1dc90ae920b42f416d49038b6214c2480c7fd093d23f61c997608e9f0eacb0084890e9e082247dd1af24261a7c90b48f5893e2ed425048f3ab42054a478c3b91d89008675f88f100423b02478c3b3076a3b2246dc2fb028506360c688db23d923be7db971f1f3923ae1b8837303f2504a474d6072c09239e228921e8c9b007432648e5b09a0ae2471c1ff03f2076a3ecc063215a1f6246ec00d11ba5172470c5493021237e315809891bb0a3c006802f0111236e8fd83b91dfd2366337831291af1cd4aa548d18dda1c823f0c049281d1f162b3951e8f1710141d4471f91f2164236bc45329d11b4697894768ccb018cbc345cb826a00b2289c6d90dbe4582006c513001a15f619b88f88a27003419b8763094b52bc20b4479a82a1662219c6c1097d109e38f94e2882b0f9420a4421acca127a20ac3e3058d0c6618c805f010d0ec6a73823286330ccc2b28590801b0034085c291106d03962cc8415093d003600680b784be20da006c3d701ca32dc00681452c2e02dc84b909d07ca0f8c7ac87c5214200e404a85a329ad02dea608443016e0f8c01f810b229e549c8a9410b837a1e5c987879b0eb600fc08591e707ca3e44113c09525e5042e2a285a30b96042c36c83e51f1d02de0de8797261e1e6c3ad87710f264acc8e290e1239e452cabe83e507c63e248e880b705ce1ba20dec5452bd1039665b83d701c904beab49367276a10cca83859103fe4b3a072c00d2982110cb0b804901ca54ac22f83e507c6473484d8f8d012a00fc09791d923ce04ac0e183832e7104be04a803f044a15042d1977d0f261e6c961875b224202f40e191c921ca475c02d85610841039685191d323d200fc1f283e31f2647ac04a977d0386539a006c0492982585c41b825f05220a3c3f0800d01ca0f941f183d7037a402c7e1812f1e8d06f6233846b23c5039600687e1106e0a3c148825f2982585c1eb80e508860f941f181bd20c642547e1909d2142089c2b084610a2642620dec1bd1e8e042c80a41bd8886119c23091e1044a042c7b38f871f160c647c7410b8b4600ecbbe8d5b0f261e6c3cb92b30eb64c3cab980a505ce4724abe90e481cb402c23391cc801b0f8c36b800d2982042c23584670fc220dc147825f2c2e06f4945846108d6168c072925524c20f942138fa881cb11ac23383b1007603921d8c3e51f7503962a085a301ca1e5c98785cb0f361d6c3c992c3256654cc04a83b1224202f417384d32afa440a0dec3e30dae0034a60810b08c2119c3f08837051e097c22196170a8a1e2c2be803b012a4a5c3c9879b0f2e4acc3ad930f017206f42d18d5b10a20294173957d21d506f604a803b0a8a4a5c3cd875b017202f41079285037a49e42a292970f3221543c98813258618d46de84a50cca1c943688423078a394423c457d8a8a08d42be83e51f7115f63cb930f0f2615141c082250b46172c36c83e51ed23ecc2b0857c8f171e2c1f285451f4e23447d1478b8a8a0efc01d8095252e1e4c96192572242496a36bc00d0dae5304085846108ce20dc12f83d72982110c1f1926924d6499436c83e51b7a00ec2a28fad1f5e3eac373c6d901ca5324be646d7a982042c235846707ae49b2006d4c10216119c00683d7217500361f2800c86331584289400da982042c2308837051e110cb0b8319001a3d847aa8f5d1eb6089c2b0851307c63d92006c10b063253042308467106e0a3c221961707c6430485b90bf0c6a431483585a30a7a003218cd4c108d6119c863410b8fc220dc147825f2982) (q (ReplayFast.packedGroup 6 0x183630684f0910b03dc44245b5a2a216d4be94b1d963a28ea5acc3a112f91836319860c96af1514330930496a314bc2a2853b24891efe7978ee51e0e3b1c3df8f2896174e5c5eb49a393464892473c8e723e5268e4d184511615268e4d1923a931326245dd4b118e222c42598c58525ed022e1ec808a963f16144ec4b1d94be0d945274b118e2e1c7448f4b0b888e48ba584cf2524c648a41db9244943b168c50e44c78d82131a509c4db16411a8639696150e5a1a820bac69f0a6e113a0a8ca132c59039e0ba80e702a112de24184b6960f53dc74e4b03ad5e47ac36e91e68b6f0d6c2db4911a2c2457c36c915a82ff05fc4884afb8b46068a57ccedb22ea0ed48b54af79efe0ee47394af1949a297c52e8a2114b21c94577c2150051244607d9782921f2444803890f202d2b165118a7114da5be45314aa792fa229a0bad1c102ea3baa550c03d2a912a7e22e845b06252a5655d8a971e7e2ad2523c20f1465290610b8211143d19c62698c8a83b313640ec466b8cd619c429848f1a27623c48924a1d8a8254bc9824a1b8a9a4dca50cc30b2a320c4a50bc3e5058d18ee31d91ee942b034c0284a0b8a9a53121b3c76306cd271e2c38c1e8d9723e42cc45b78b6e1b2a2b7d0ad0add26d623583ea92eb159c2004937b08600aa1b3c8f906ce24dc5c38aab17122e2c272872f0b0659448ef8f37107258d4a0182f12fba03245be8b8d16f2370c2f99767170524de1b38974926724cc5c38937162e2e34beb8b7c86cf1664209860f0aee031c4998b87126e2aac5248b8b283a1cb441e887b2d6e2dec99d912705e22c5c5c6940516f9031e06389c7018e0a04505408586ce0822015c085136a00acb374a1386722b3c19d8abe941b1c6c298468d8d1a0cca2b7d665075254142b7833292eb4e944ba827d141928462b48b10941f15349b5466989e65272331c6690a1a198a49dc1631275283613d8f3694173b6413d90869413134c5454a0587c63be24e3c9c71d49280e2f993e694033bd436c8ef88c73083431c442f8a4e10ba4ffd23d29ee43224fec26704692726155868c83c754f40f148938f5a1c441b94339ac6a0ce45f7413dac9e2b3209cc139027920a6414889308aa2722175c7bb05d512ee2a785ad0dd617a21b3c4bb06cd265eb0f8ab68edb1cd44cb46fd8dfa1db24fdc1f9080108ce7da81c120a1078e0f1823286b30d64a9282fe93cf0aac4f349a1a73e4cf437c499b88ce0c4a119d4af011907ee03195fa83c708cc163808d023e0cdc0fd807106824cb4064932906ee44144d087231336078c55f865f17d927ae36d92fc9347111493d499fa32e45a42289190885f14642f44233811a52bc0fd8599011a03241a094bd0202268c017899f265a4c9c01287110e2615d41f1948f2a421f741ec88f703fa10bc3558f2d1f4200ec119879b0eb6211c0009201038e49a24cfc9a306820cdc0469329019207ec0388411220a26844cf81e305ca2fb24f2c9fb162d268e046821f019207ec4d1932d264e1c4438789e507c6127ca4784a12a42110cb0c8ed307c227ac0cb43e187c22dcc2c48b2293cb023408089e493470234208808d26520d0419b821f019201c44fe83e30942110c1bb91051da61c8c4d0899b0b12268a4fec1fb011a4ca41f1909f2f5927be4f889ee8d131a24b9749fb970e2e342568b7c93f30b9c5c749f793ee0b941748a8293ef2a541718c4c93eb2c8c5eb8bcf095a2eb24f9cb2517a22f643ea8bae93e327c417282e9150127c662582e3152527beaae8bd48eeb1dd416f49eba69227a622e9668830b1c440c249e784a214c24f2d1931ef6456484392fb0f361d6c00081c7232122868cb919122d211444d6474789ea1d1a271c20d09c508b62f1822c889f113c45049e385d25d6a007c025001d10fe012843e91fb104c47e49e18a825532385c72b0e151f5e22b87d6928300f4ae74745804a1d121e8c72b128106c636283d08113022400640f581ea06c2445c735111527763968e7e914f009445349db841a4ef231cc36f0c712766395947c84530db4583409b8452026a092c36d0249275e0d6983693ab1cac56241278702049a4e9c365254527461b2946c939f116ca7244af8ffa094425749cd9fee26b24e5d5d91e6d272622489232465271e13a8ed88f5b5d643d6484f8c6a213a218c5650ace128424f817b092a10c4425413d827a082242ed57310ba1eaa4e2c2bf2a420d6c18449c39e621ae478b49c181520aea4a2c9451db6436c13290889053483c4908829112526fe0bd848100dd0d9e3778366937b09dc86449bb85de57824dcc469094101662668058936f047c08c8208923f247c27844ad86ca12b24dac02b20f63a7413590628d5b1804b31402b80561ab413b82751d6116a62d482fe933b01a412c40c7933a4532060c0c1018e00b24a2c9451d6e098475349b3abba5f224d8d0a529ee47ba4d7d07d29ee455a4d6d16929ee421a4d5c28504f23a924d3c49f094216d622e956484d309a42da49a383c62fba4d0cc1b15962fac60e924f17c5078e0f18acf2e2e308a4cfcbe90e52266a4cecef304ee426a4cdcbe317b64fdc55e49998d7e4c524cbc6bd09e1265610693d4931b055c0ae802c86f7591c1bd90ff04ca430a42dc85b0e7909c6138898d215209ec784498d84fa0a1c74f4271a366424c13f8ee884c7) (ReplayFast.packedGroup 6 0xeec5f84335925e500c4ff8f2b1d52270c773418b881e189c3168cdd0bb20d1c18084a1093e05840ad816308ba062c47785b5066923be014941721ba07dc5af8e5f132117662078cdd068e0d0424f84a108ba05842d88025282e07dc2ec8b11092a1ebc672452f8a5e23ba433c03710cd18e686e86389a872dec5c58aab15de2e1a244c489093d18e62098639155535069a1916e8c732e2c5be8b7b171a2c5c5bc8b8916fe1cac34186b5033a05b431c4d3da2e23b841dc91a08f471cb43d1497392e645ba5a3c46707d508ce69e8b47046534f68108f95038648423d1c72f183d0baeac982cb05d61e8a69dc7072ccd34de30c82ec9227121448945138dba144c8d14649a3361b6c8ce45b78c9216dc27842a38596016c15142438abe090a478c54127865df2477c8f111dd2dde5bb8b24977331845dc4d35a2d648f430c923e9a6302548904d2d9ee61ff2694d0ad1625348669084d709aa2cf249ec93d248d3496ab592de9a43307426d8b369a3b222c9f94d1996221252640d7bd299e60aa3a1c037071e1d0c03f4b499956129a4e3cea3124a5a2c010492fabee58ac4e348f191e25a2c48344bbac0e24ba055c13f0155081e38b870f097502ae05584b9040d272e62d8b4909a6315a4decc81137926aebe089ab1395343e4af908d0a6a422a362d3b5267a0ae436284be8273581c42c89288153082409c80a896e719c42c48b0b1a1e0f82367d4a516e5184630886ce9a232e3426c8b869a1f134c26c8bc89937326cb778ab4948f08345234d0d975a2e441738a4e970b2e145c384cb1719342e52095ca9a0750141374cff966e30741b28bf498c33184b694cfb9832307c56694a117d90886110907f0a7645b267bca712c46307a679c451088a463a677cbe916522f742568be299d329a451e8a6314e629c4b7d8a2299cb43740144c6b8a9e260a306c5ad0c19284e27284e909d631aa4c2c98514262f4a4dec9bd1e7933761f18cd98bc20002669d189089646725acce87204a09fc7e245c78b8e0c4a4fec3d90981248e32287dc86b314ec4fe40a981520d62490c7330de51dd6012877485ab248c490410f8e5e043a032c06505a9181e3038b5896b713d45ad45cb8686078a25ec0ab097908c611885ca920708bc481412f8a9604ba218c52508611d3e031874e87170cf41c549bf802226fa40fc4e7103d0fc61be83f089631cb4258463f8a9618fa257c4af2cc924861c6892092470e3449145ed8bda17bc3c84bcb94a628ec52c93ed144112a634184a896ef2f2c2668bd080532c5c0148b8a96e7307460984d3166d2dbe036829296d32dcc28c934e8ce319c45b78b7709962da2667c37324860dc2493c33d132d00a65bd8b871556249c396802899972fa453982e71841072619f81c89923134c6094905996e071c0e28f4687630b7c48281ff2699057e01d83b082b36014217800e815f02bc0af8159005919c633884d9099a324265ecb2905ce2ce265bd0052362070c7c24cab8b6251049f94c0d8e5a3032520c21514811eb612296648e3b112cbe6424fa8f2093c38e87ac940f00f45034ca789de4dac0154c9fa5860f1264dd6ef148102be0d380ae83e701840f94b638f5e1be45b14b73ab1a06ac5b942d585aa095264cc3e30003000464bc34703c52d4622e97c2802b0054b4c452f96a214bc85a8537216102162428483010931fe8f88e35214d31f6341816d2d49131e8448e3522d506be0d784c698eb198411a4bc3a2f6607c7704bb38ace548a497c0f3125d2bde57b8f7480030f9c00040a78f36071c3ad884715e100060008c7f0602029a5afc0f929f92bc6916926f0766492a54ac4511c6927d678d8f2b07663c3a46dc9f7173e2f5c1738a5e855b5af4b674001acba4cb400040f9a73e0ab205ed76f01f203f41d5405196be1282000c0512ff60f641f381b92f2a0c1c250982b11de241cab18b51260a1e6c3ad80bd000202545d943d1b0064662028c05105b30f9c15f42ad85b242b428a967480a30d041a38c970bce0af414f80250b7a0cdc20b8bc321ba0f4415689f5093e12840bf893b00a205ec01697a5035a236a4fad82b18ea4a621e8caf113e627d41e8858318fa276476e80791529325e1a38341082e2f0ca2e4c7596e20a5c4f7823b06821cb44cb8c7d2dde31d2361c6c32a4532560fb849499271bac3768756991b1ef486695751d592f0e3d7841717860f645b14985930a2622338c671192d31de1748c76990f084427f4c8597b22f4426c8b2499030a1413c8ea698ff216463f40a78192009415f805103c216c4053877b05f60aea63fd3270e1e0afc0f096070b62029cbb648bf917e13da63ec9ef13f2265cb778029047527e64fc8ba698eb31d452e4c7796860b8c5914c758e5a28840148a4c8d4b1cb43524c6f85d20b8c6224c61850a09e47504c39860262024e0c1dd267e270260bd16722e2111c8b54c0d963e13fa4b1d60712c658125e1c41717830f6437c4bb9a0fe45b413f8ed0976b03ec12e4bb382123c9a5b8cb7122a12dd6a2492e329f92dce9a7958d0a4223223a2cad900ee2e6216cd39f215a1d14c0482d896e30d0ca7e41d783fe07e40eb496382b2057c4b1418b83160b725b5d089233209fc76d4b67a7be579a5b1d15104aa598c032840096bf127c22e83a309292d762f9884c96b70f44394872f1931)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbe0c5933a877b0a741b3435783be08cc04e41878e62152c37585cf0c4a234450641278a9613c42c78982813b027454c40db8dba4e8a04ec12716724cb459b809d01b62c5c32f80c91651036e92c809d813a28f409381871671027651e8079265a2cdc04e8b3d0e52049c59c9651107e2194955883d0ff22c5cb0e85870922156430e8115077a4cbc06d8a06824f049c59d415d83da4f72093d32d082628f459b809d167a1ca410a84e5024e2ccc0b7868109fe20e40ae8b1706ae0cf459587d305e22ca459694bb0bf2101459743578e52085427f83ef1079057603b833f2e21049e2098a3d024e5f6458b4127a65a2cdc04e8b3d0e52085427f8839104e01dc19f96f52e222cac0f3809d167a4cb459b83f5072a5594a3284192d5a2cd4a529398813b4cb459b8215013a1b34b9f8b1700fa12ec2098a3d1676270c396833f07ea16240ae96672ca64f84a128395166619ec380867f0cfa20f441c883f03da079cab2876d0e2a1fe443d87cf104e4aac0898419166a2cb4b8586a705c612d43eb8543024e0d5a25dcb3916764cb459b82152e7e2c5cb63883d10f60cfc58f96410b7a194437b415dae7e2c5c19f932d166e1cb410a978b2c06161403b815c896718dc09488f2830f4cb459d89c3030e1f4c5944491947a01dc12f932d166e085459c961d0e5e60c4a4b93fd26ca161c41c883f072a2ca459796bb104e4aac37c87030ab20efc1e681e9166a132425943ef8eee05bca38428983c60d9a0c3c0df0be60b9c3fb409d8bd605dc59d81871672104c2ff8601147a2cbc5948a9900f2084c97087610ebe1ddc411931f013a5b2c43b83ef1655061e54c8289147a05dc59d85eb2f6221a43b2807904261fdc97080df030d0a260bb8b3b0bd65ec4431887b0b061cac54c96b716561ea43899625162e01f419f82890d460fbe11e90d316650d7607092e107de1d7a0c7c3b726a9061e594860b165d057659c84131479056e3968729184504e609c872f2dd904e65e7872b17a103be10a86e1031d03b6208813901da12840ad80250ef60d040f18337028a0e6c2098aab17122dec5c3816d030d03b6076821f06824cb41bb87231a8503b60ae80cf004a078c10f812101da03bc49d415d827205741ae85f52f410d760f1821f082600941bb85990e224a641ae96292c0e124425d435d843e045c065866882bb4ca49968145066e2aac5c08b8d170e1354b9095fc8273057402582c7068e104c2cc804b068e011c10f835d21ba0d0409c435d82ba012c1ae8347008e581c10f962901e62164027841302022e2c5558b8916f22dfc395892f0afa0e549ec880b10f65adcafe457da166271a1aec3470096087c023812110b2004c008833708265c8cabb859321ba104c0088047009621640099577028a2e2c5558b890e5610445c381b7115605b45c190d316f505761a380130826013c000804700962164a40815d2c0e087cb1480f306820c04994835d0272531c31c44f78a8a31d2258d6f3159512a654f8494892746f471a909a87e3078c14894ae8547158415143c18a961e821ccd1711c6a423a0e5d29f23b9059e4c2898881d7104c52e98930826103c52c8a212ca620e4404883d10f61ddcb7781e30afa294c39681cb14aa51a445c85eb0bfe18045288a4b27b20dbc075941b072a059c2588399149a0604948896916a25c244c98a5f121a295c58484cb103e0f0434b83f12479059e1ca872d14aa124ca32949302ce293427b84a914ad15f6335857d0826103c52c872d1442594441c8809107a1ddc0e58a5528d2624ca0c85ff0c0228ec5288a4b132a4f640b3967c8cd7110c2fdc40f094113de39684f7107a21ec526895515d20edc1ce41cb8826072c2fd8a5e83971b34c4984130e264a9451d8a21041a4cb40e545fb882628849c5989311420cdc0b7932d082628ec2fd85fd004a29648658a530cd650fa450c4130ec62884b7791270397104c52c8601149617fc5288a5f0e52072a355c56716190806843916900860804c15804718f6078c355902f0f365eb43ad8063010e040408f811902365eac2798f7b045e583c39d4201821645a484382011c6a0c1c4cf4201936608044504915ad663b62407c4452abd141e216880f0a0e1c5cb6f48f58cb65d5cb71418b831618acb2e418b831623be1a3808c8d370274316d46f2d9d0cd6240897c83170f9c1a3862d03164cb4bf2818b19ba4cb4316854f060e0cd4169867908b6174420281df004a0d04a0b849f03ee2c4424a90ad19c90cd6181954f07b20f8c221845b066918b61a3818b0c5a33741839419135608cc58b462d99ba23ba1d0c3a10925062e1f3818a852f38d478a418b868e0d040c582970c5a33740ef823d15de500c738462d881e0a5c996834707b2105c1a08b628c4f450c765827f20f10a5e34d818b052e18b431383e3081e128424f88f5122a2a9a14bc29719ba4cb420b945d2c92176234dccdd0d352bbe54c8b3716565b3459d49c395322cdc5958b3b00f22ba234dc9c30d36062c1a383412832500c73e8e8f1e0a070454c8b3716562ba459d49c3881e1a6a194c32904ad1a6e1a388ee831733740c5932d068e051419b940313563cdc79d8b8715562e2c524869b252526463968aee91df500c4978f368bb3500c4978edc83170d1c0c5932d19ba0f8c1ec83010942110c22e83348b6b) (ReplayFast.packedGroup 6 0xf8c81a47539fa24322297c1df0a5d1d1e0ef809c81871c1c35040a382f63462050c7472f71027e2898b8c80534cb404f876f00960f6c012845d0036262c051834d08d2030c1f386f7068e0c041a0940300521efca528aa30ce2272c60e8a6d0e4a162496a409f8ede028404f804b07b6009422e801b1316028c23480b1028a1dec1f386f7061623e43b182ef0ea605dc16e837106e6332c105870f06c61e84b728c188f430274a5287a12e9a067c5f947538ea630846118c1d15a229cc39581148ea702743a987a9294a32423d4c7a916b61e840f4819f117e29aa3d4c2ef0962291c17a974d17e91e865ad88868ef7030c3b7c16128a91db626c8a088ecf59144ba85908ecb008ca2a46498bba1bda289c9110a2619223b0c3651a191d7e4fc8a4c8ea72c0c8db91b10db246d2248c49127fd1c0eb1c87028e7f230c4c78c1c89331b6424c4733ad2a0232381c467011a5a5425046e1af0e1a9e03085f8830f153c0c38c928d470054bc384a1293a017c02e821d113d19ce2a498050b21154eb0393d288db0a641b343298e2e1c443198328889f18d47184369ade25914a2643599622123218ac5ff0ad200aa161c55308ca618a029d07508260b0c86883592246014c3398ec3006a11b42279133076e44ac89883690ae601b41c29137068e55b412d912f22260c54732467380a60b0c86884798516078a227c28d141d014e0299133058643442b4835922461534209859080a711e47f491190a561e6442a83592246014c221844f226e54fc31a912f08b244c2227c4652261014e1ac9123089e44dc02994c31d85014e88c827d0a7611e47f482c321a204040c483b70e9644ac029857315cd113e23c8fe9223214ac16190d10d3e113c76186732215113e34f853b076e44c4227912b070a44ba339c359224601242fa873f226911e688c83592246442c13a84791d860fc4899853b046a19cca618857226e44d434f873e8ce7110c2358461226e213c897447986b2448c16190d1226201c49c69133053a0edc454912a86b30d6489583b507663b0c1f8913288db09dc885435985861034868415584f60552161c2c302360b0c1f8913306b2448c885865d1ede047c08c879b0eb6078c021853b04ce0404012911d2d1202e40e08091127e3fa2161c23d02023b0c161911908f244dc236912308260ed41dc912b2266197e2b385eb8a961642236c5eb0f361d4caa1846d1fd117ae13285ea85873b0c1b482c28bd70f947b7977d07c644d21b4c4130cbe44cc2a585910ace44ac1da85ea8587104c1a38369226e3b0c11e83b90586448a32fc3b90bd7448c89884652c6d0d6611e913129960d6489b42c3a1a2442c13084131d8611e41a383e505860da62cc91328587104c1f1910b226a0b0caed4359a1a20fc489983590f2e4c3c88583f1226644741f191350c320da22bdc45d269d126601d827d0bd614449e244798202446424c879b0ea61e4c95990d12a863fa48988479226651cc1dc8315062e448c889804f08ce04d4bd392b126825e7a23cc071052611e224cc545006a09ec94b446dab6644c21f7c567162a577a1d3c54108da19721c8c04723b50baebbe85410b46025431c879311e24b0ca4341dd851e078a044c8790111053e3b7814e827b070c31c40f3868213ba010d80501e64c0c1f381e32c0e1044203810107b20f8c2178021215a04f4481853303b603c4b09809d124a3a8cab193050f361d6c4238af113ea09dc68841db843e0e9a09ec1772776087c4ce4021a606581c08085bd02ee1a1c10f83a7027a1264492802121ba3a8c5c48b7f170e5a2c2f8853b2db103ce079818b298e17fa079c0f303161d8a079c0f316fa16f40ed83ef0139076e5c684ad170d03ce07981218826062c47c40f383b603ccb2482f1072103ce0ed980517122e342de81770202087c9dd81e315562de42f983e72c0e58a4090899d01e60f8c1ec841101b22dfc9df8b8700ce2e1410a96d92b2a15dc0ee857b00b60bac01041db83b6087c0f196fd074f16c4a41971883b710bcc0289030a9e2e245c685bd149259240ed945d16fe17c49968b87042e5faa0edc23d265a2e1c0ed81e315562e2c1b396cd093e2f7c5bd41db97121c9c19b932d170e292455594032526592c0a297d316f50696bab965281ff07fc0d2884a81a3197cac486f70ce603fcac4850303b6197ca10968503be1ccc06880250f6e1bd40ff86f724a2065404283a7092919ce33a849c874f19d4339849d074e1d020eeceb7077243ca07fc0ff07b2077234bc913041112f6201956883bb03fc1ed80ff2b12140c39981dd0dea100c25e466b8fc60e3a330cc1719e6334a2fcc29503c503fe07f95890cc203542fc46618bce03feac496a301fe17e432fc4110e66062c98640ff8822100c1f380c30dee50846c0865f009600940bd84950c96019c1d387b501fd197e1f39589111a1bda31cc03b29e257aa312c03b006a39ca2ffc25f03c613ba2fcc6f72b660faa2f5c5450cc24a5a2e7c73721ed0ef612b818b077914be0cb809c877b14bc12b85490a9e0a541de806128d60c4a2c9ca1906160bec1ad87668b1f38d491a457dac9200bc37c452f86ce023412bc5150a9212ec1de8341068e032412b821f0aa2153c28b83e72e324374080852e8ab3071c04e44bb823e325c1b844b583ba581c248c78103c5)) (q (ReplayFast.packedGroup 6 0x407c2228e348ecf1d9c8138f51038e41623c2c413156d1d9e3b381c503823ef23b3cf990386486a3a5c3ed21591d0630c810910b91cee0958d248d1f1a3c7ca46c39e0a3cec36d8f388a0f141c36182e514fa0d3c53a46c3950e0d3c547450798de0b8c17485068d1f3eec36d8fb88c8f2d6c9c94605877240922c9c3e5203115461eb901c8a0f2e6c6159653107a21ec39696cd0d0602ec57444d390c24c7c3e38882896f14c43a085ad0de911e613d94d28877534c004874a803f006c00f43c98a7e1eaa078c4d501e10e8634783a08763125c28343938422291a044c3f101110086209802083ab075444f431987e20c621a1c4b70c8d007e00f89be86731ca440f42d78c561b0a162c25f18ed0af619e8950855f097c19c422f845e279a111c0d504450aa606781e188260782145c413019607860f082c684af0d0c2b7946483c3008415f413b89b204d679f82c50959040e0c5863081e30854a0040a78a9a1ed400683d70ecd008626980212652129a011c3f10bf100862698257082200842f38021026a040c01180f107620e4c08083e302ee027416f83e70bc6101c1ec9811215a06344928ea31612029c30d40218b62040c09a813b11365a74010413b826a008c07882bd03c104d6081802301e204ec1f1828b026a008c0f183f1027603c408183e305165bc40408083072610bc2c9428b800211e487a413b87e2040c01183e302760b5c1e481768277008c07882a905bd04d609a81e2820704ec1458103055311e4bee428b87c6040c47084071a51040e09d8103004504ee3df813a83b70004a57413580460aa41c9822f06260c2c09a873b053a0a4c2a482490b2104ee01185b11136129c2a8813b080e0f4407887d92e2904eec0285b11136008c0788407027602f43ec90ad075a1204b4e90dd0c0a4ed45c2413b894e15442d8889b004603c41c9822f03b60abc58981e3023e1e1439d8209027613cc4b341db83b60cdc2538551085e16c444d8023072610ec009801b1626078cb78859283b7129c2a885b11136008c589914903c6047c145942d0d0d008e2d887bf0046076c1a3965887d3160c3384023876216c43df82b707260fa418980230036601420384111136076c1d685f916a209723dfcc99295d0fa62f383e88f53604c14e47a1920a32dc7c781c120210fa61c98d1c87630ec410c85b107d20334a4843e981e2086411782bd2ee60aa40f1873b09e6526a1d8d483043216c44e0439387d2153c1d884a707260fc41f183c887d30e4c0f1828b295d0ec62a785b1045e0ec433685308763179c2a785210dda1bac31983e907260fc45a483030bf10e4e1d883930ccb1664c1195228763153c1d88cdd094d0ec61c9822f030d0e4e33284d30a9e129c3368303072608b41d88caa8ccb153c26984a7082223f437686eb0a9e16c411788d1123e08b424f846c89a73374a5743e981e21dd21e4c0010bf10b5604e8d211816136460241a3842e1fea048d0551faa0b5482483c9206a068c74a803707d2417c04883b9076a4174820856720b6134c2acc25f0b31134e2d1853f252e38d43c9879725864c3caf28829099e12041e183ed07510b560d18e95079240d42ac905d076a41042b393cd07ee3f8c1d4826509020b520d1c1a31ea6046c26986652081134e3df905d07920ecc81a41a39faa0f2481a83e920be14fc82d81a30f52134c3d090488f53097c04647a19faa1efc82e83c9206a38d41d98829208212041fb958a83470fa482f8fd5079240d402187bf20ba14fc08081e304be3ffc94b8e352d1218640d143e9879240d40488fff1faa1e841f480010f5241741dc83b31d2a410482a802f052a0e144148e348f531efc74a809107920fa400087a11faa40d482a83b5208222d4149838505ab0b5471a47a19faa3ffc13b82790fc51dee1fb960087d30f9c1f4455987921e821f4d05b1ea640a40ef855887933f541eb904920b60f8c82f83e51ea60f2446a84d287930f243df8e950a9a024412f826526d63f8a1e4c80b0f523f541f1905f07d25df43c992c320ba14ec1e443e987d23a543b7c25f03c5134e04a977d1196168c31c84d311e10fa67ff880b20ba0fa41f1905e87d3186429a810900620f5c42e904885db14fc42d41a38f2e136c87d40918ef63a547ff876f1ea6042401883e920be183c7ea827711aa5f3c3cd87970eb61eec17682c903465a2c05c859d1fd6024416382b68edf3f543bd8e951ffe09dc1f488d5006a4a5c3cb930f20be183c3d583db20910fa67ff83e90ef63a54142862b20b90fa63b78f530ef63a541f490350c560ee482e476f8bc23f543bd8e950c5641743b784130c1e3ffc0848237076e29243cb9041053a1eec17682c916e11dee3bd80630fad1dee3bd87d7a0821fdc1f1905f03c6097c7ea860f0fae356c405c3e51ea51f5e1f1905f0b461ea61eb90488ef71f5c3df905d1faa14ec7ff87a910163d4c81a82370f264b0c1f1877b20bd1ea63d4880ba0aa1f5c1c68fd51c6a2b8c221964d0f7e128424e8409075a0cd441447d78f7e41743eb8fd48fef40d43df83b320b91f8e74a87bf20b91f5e13c8ffe8f7f20dc14883128f6b1014006476f8ede3d4c1dc87a987ca40d23b7cfe3006a09cc11c8793258614ec3b7905f0ef61e861dc90348ef70f5c82483c98b46025431c88f10792134c82d476f8772) (q (ReplayFast.packedGroup 6 0xf8c70282651ac609b471983e71cc63404c2a92c30fbe2b9440782cb1c8a53bc72b426d816e0f6473642659c3a02dc73683e31c0a13ac27483e707b2340471998550ffe0ecc3f68e6b0a9218ac04c96ab1b0d047ec2d92b9079102de6b180b7023e381413283b51c3909961368d01016e00d427582651c6655bcc19880700f661e2132c0b7023e38141dc8e6b0ace395c1fb93cd0752361c731848104ca38d42228e4484db09b43c992c330b61952136c0b7006a15046d8826784ee4a5a08fc11f07ca340208fc0b707ae38cc4358db0816f13ac663831d1a0200ec05b8101306638cc08f83d71c09047e66380b707e239ac6d8861903c6097c080831d1a0200ec2a092970f2e1eec69b82c90232047c041826d05da38746ca8e57080e1d3a05bccc704ce39ac3858e05063a16f41f58cc11c3a02dc136470b863a34041eb80891c66398c152c25f05d5099e18e8d01054a38141eb8e631c660bac12f826703e6361a152ce63063a3404152879b0fce4cbc16583b330e63872152c31d054915762ae84eb09d2099c02d92970fe60e7a18ec31d07ca381218ec31d0cab0f6c719431d89d6139c2d183c3100e1e743b7902e84db13ac27483b31cd607746c3805b0ac20e7c45d87f480a7024c04a8052811f0c74392808e832701e4109883d107e1ddc955819303db07b432a425789b209b204bcc43012e29e43858c3715ae084c12b888318821cac9b2888d1725220e207825798862b5c04b8a7900f2084c3858c37187e128444f872d09fe2ba45c9883d184e208cb65825718791c2e44d840518821c2c44f8b928e17310c61f809714f21cb4447883d10f6085c56b84a100f21fec1ca870b077630f4a328c268e17025c53c807911061cb4385816f0ca25e24484489f988630fc04b8a7907ea0e5418f8c270b1201ec10b872d15ae128419f92d728ca30f244dc89b0812310244dc09714f2226c5c9807b05d2183c2cc8c430b061dbc76e489b988622363b18883812e29e41a28c2707762b5a43cc4132cb9025e43c8097019249644468883265a30fa446c0c90b7a5e845f04883842a2e4c19f8413181a310243cc0c91885218e2cc81be830f00940c3485d8a82556a42dc00d00c20a522ecc08d0bb118b631694a690b3116c1e047b5a8ea10b4bf646d38c7e0a72076c1e301da23a2358c4d904223cfc98d81ce8597114c165446588ca4fc2343c0792c862b3232ac21327d51816c2387748b270f3437c457d841a5b122a8d7b30b0634ea136c83b0efe20e43e7826d039d12a646c85c687ff19fc44840ef9e7e20f443d85f3108220e426c84e50e560cf43e6868302da5b34b5b94bb256e215c077855f0afe1ac436943a78b060692170c2130ca909b6a7093f483b7120417041bf84be078c86e4091812240641f281bf204a3f140489019020a409c7a4826d1d0e003404483ed1fde0b1c12f828f11ba5df47ec8793258a4b0c57e956f03b509b67e2826d04ee3fba136d0230122406408290271f8a0bac2a841bf820a409c1d38577037e2d647e28105204e0ffc80e85a304da356c7a443ff81220f5c80c41bf9f8a024480c81bf020a409c1f283d71e92407481182eb04be099c0f98fd8874f18647f7426d8b2602467e28fef0952409413680911d0e0414813861904f20ecc817901b0f2e15cc3bd930f07924072136cfd901223a1c08290271fde12a4812826d0c320ecc80d8fc5074e40741ff902107ee1decac583350f6912a60488e87021615f430290210aca4cb41b8849f094207dc2544605ad1e1c7a2bed68f0ace1c7a048cfc501221812268c99911c9024681184d11fde09dc71a845101220ed42a5980d2035134608290271fde09dc8178797261e183c8118e3508a217242218091081b1b3431f42cb88a202420dfc2a9082606fc80c8fef02ee3f14268902507e23a1c13b83b52036159c2068fd90d0e15f47f382cb16f217761a382928afb04148138895203a21ac7a48dfd1a0d13467e28fef037e406413c8e350822110c250902083b73f9c44a901c837f104c0ed83e50822306481181df037e027481084d708ca301a0edcfef020a409c30c902507e20f947438f4907ae40744358fc4837f0244082902720461bdcafc410587c604142f081050bba06fc7f781772032408c315840507ce0f648128f4903be407429c83b30d9e3484af3901b09464efc3ef90ad258642f4a768fe6837f103c082d32d03b640648118fef0b7a0f9c1ec84171e92077c80e83ed012a216404e81bf0afa0f1426684d114da306408289e31c6a3f122bed01d012a3fbc403875d0f3a1adc743857d04be40bc7e24859a03a40641f690231fde00048028fc5012a151c13a88438c7240bc71a879309a2327a0edd01920463fbc08080211fce0f9c1ec8f4903be407401e950b0eaa1d7496292c30fd2210ca7685950596128c62c80911fb2190c11681db0d9d0c3e0a287cf13760c3a42bc36f16b9213e2a0853b233d211e91a8f3507724a0a40fc52b0f32215434f84550db2198a405c69f01211fdea6285192bbd1f8e00082c68fb3104c08144db99b20b1a1afc547007a4a5c3cd87e7265e1e5c987875b0f264b14b4584db06bd1e0e3b3809c8e7b00540b244db841e1cf4aeb933506be553426d8727016a1e0ca5947d78c86577a3e3c4812a591b8e3718fd68f7f0fc404347b5a046) (ReplayFast.packedGroup 6 0x7c36d8c108abb00dc05b857b026e10ec23dc3db1c5110ee2a1855c886f00dc05b98750af604dc140c3db1c4903960038d331ca6001c0558cfd016e3974228804b022e047403884e709d2039472091db08ba074cbb98697180610dc60040e5816e001c72e8451006e150c30d40338202001c05b84e7028a19ac01980e5031210ec2a18265076a1cec3858dad050211ec0048742887719ac0728189020202dc0038e010a7a37ec22a8d9b050210ec6a240e58cd6104c00380b701ca38046fd8dcb1bee11541a38d9b0f1621e46ff478b89d2139430c8285179e2ef424b8bc481cb00cc05b814504ca150c00384e7071e1f7c40983b523561c2c7298e191c823764240834701ca0ee4733470b816e150c1c787e5106604dcc2e8e3b1c52384c0358e488cd7051400380b7078a0994020857b0236331409b83db196915ee05b85430156001c67e8cf50abb19acc2e43c58156338c08d8cb0826f56f4c2d40ab826e0f1405b80ab007a14f41c787e5106661743f4851d8f3a4e446ac43c5826e02ac05b851d0aba0f5c1e281450e150f1628e855d07ae38a42bd8d1f08c20f14712470b9a9a38a468f985d0e1620b22bdc51d026e02ac05b857b1c42618440b883130ba38a22bdc3d70ab910b627584e5142610b4632455d826e02ac05b8d451bf61574c2e451d826e02dc05584eb2ade200c419985d1ab213acab7957b100d115e27584e92d5504de2bd84570a3a02c400386f71bf602dc2728da9058e05dc60e813707d515ee28e80b701561b6c6f244578a3a02ac2758d5927221e4c961956f08ad147622180b7015614f427586d908a2111c22a851d078a37cc1eb92bb1c41147622886d90a7a13ac6fb83d7257638921e2c0ab016e1b6429e80b109d60f142bd878b07ae14723c5c4eb07ae531428c95df257638222bdc0071bd601ac1f543c58db214f41e28d171a8a1b6401d8d9b0af632c4be787f30a5915ee27384e5072206e4270855d8e164e42296c4eb09d2015c13b839f0a1e21721e2c3d709d60f1428ed2bb1a3d0f16275804f1416531428c851d0af612141e292bb1a990f16275803b257638b42ae8d6f078a0edc65a43c587220184a9887b7136d02ae00380b709d6139c0558e010a5a110c6af8e5d08aa34cc1eb8a0b1c5e399c04a986f07891d3e04a84eb09ce558444d452d800e02ac70083d71c5e1d3c2a68e671abe1e2c29687928f17001cc36474f812a001c0558e01016e13ac27383c51006206441998611c8261dc699889b1cb914b696198548157001c72980b70a86001c2968e190e9e39040358e2f0686114472e406b89020fdc1d58a130156140c035474f800e02dc225986110321f942ca8e5c8a5b00f405b8543000e14b4720844b0c374e6cc30452d800e0ed46628e5d000e02dc27384e50b2a11443f2883309be06e40e183911a65115e1eb8e2887970f64c2a8dee800f0f8c00380b708ae0f9c6719855100e1e7430d8d4484db37fc0afc3b71961001e3a7845707b202dc27584e70a86001c04a8343078a110c2258451100e1e741328e3b02be384caef84810a4214b41d78b690409057e1d983b51cb632fc41b8d5904be40ba003c74f08ae09b40af83e7016e3324003845119e9001e67a84eb09ce13a427286550fbe1f943f592c3102620cc1e283c330c21374003850f19da1b341cf83cb19cd1d3e22b83e307ce02dc6fb854330ea0d0c6784655aabe333222bc26d07c60f640af83e7016e33ac6f78d1f1c52139c272859508a21f7c3f288131066618426f8e210372115c70483b5196a0e443dd44578caa11442ca87df1026618471086cd1c4a0f2eaef84810a421e2c217426d87c60f641f380b709ce13941e5826d1bde115c441426d816e0f9c0af83d907c60f2c13685370e9e227c136853707961d3c446489b89ce1394bf843cb89ce1394671845725d233d43f2883309be0714670426d9142226c6718ceb19f2152431592e919ea1f7c3f292c310660f2c1368cd50d9a129a44dc8a109ce139444d8def11074ba471488830fc9228622b889f88aa37ea44dc88d0a860d0a446c4e709ca6154c388dfa9107070cc35474f88ae0d0a32ac4e709ca165422897c682bf0f8c0af4545812a615496d86b68687615497f95e682bf195466c8343016e057c6e583d91bde61543a7880682bf195466c815f0686151405b47bb8a8600f41c787df2586615471245458a8600f41ec838f0fbe4b0cc2a8dcf007a150c1ec838f0fbe1fa4961879d30aa15146a6465587ce057c3dd862b19c6220c45a825f0ca9220e1f387bb0c56338c673854909d613a42cc859104be155c2b48cd100b60e7c3fa879d205e33323ddc3e702be338c66c8cdf19f20d0c14186559c6a33320afc3e7016e0d0c32a8ce31bf611542238df71a2e057c6f9474f8f3a35142a2c54504ea57aa0afc3d91bde0254c2a88070eba1adc658839103c606e412f815f1a8919562288cf507b238a4c2a88070f3a186c6ac43438caa02da09bc4430896099471d8e49026e14041a1470b8f3a20d232acd3f07c636a4bed8d9a863b0c7465282871ab90c7613e827b19850bb627384e501a25a8c63c426d89ce139426e426588a2115c69540b79ac602dc7368265198e0f8c70283d91c660f9c680985525861f7c1dc8e6b0c560ed470e8e6315ca203c1658e4507de395a132c0b71cda)))) (q (q (ReplayFast.packedGroup 6 0x10242a5868b0ace0d62204c4e509d6101400384e718da06c4234802507b259ac58897ff0f690f5627584e709d21394641840918d10f2e1828006844f0ecc03f4117822e34ca0eac4e709ca38a468f98531c4104be6ac874f1a99045e72e874f1c5d01fe03f83d700fe0f8c003807f0f2a077c05b81171a3e38a40e182c70139045e003807f0f2a02dc08b8d2b1bca00e40e081ee822f001c03f8795016e61544018833022e34cc0ea8d12822f02dcc2a88070eba00e411340ad8886103203fc07f1bfe02dc08b812f1ad2366c1ec8e01079632c46a28d691b3609ac08483d91c025f3c2a087930f365a2c3f5875b015a362a1e5ccc11bd6115c3fa879d1a8a0984bbe412f822e35a405b807f1bfe37bcc2a87ff07d61fb43158457176637aa08bc0b700fe37fc08b88191b36001c2a58dfb025e37bc2a28cb111be0faa097c569000e152c2cb800707b238049e68deb051e32c46a28031025e37dc3c9841f0fd618fc366852c822f366c003854b0eb21e643f8880330aa37bc08b8d8b015a15a49b3864107aa0f2c70043d5800e152c0978cb1051e0bb404c412faf9e3512056c5b9015a366c003854b1bf635a422b8deb0d5633042b383f700220074658936707aa04243219883110204bc0b28d16822f200cc2a8def0f62366c21b8d6915fa045a21bc0930eb2366c0ee86b71961107e003846908b6345c2158df2878b1c3c3da407f886e37bc1e28e011bf602dc20f879900fe32c46a2876f2ef901fe3d283b71bd64f346b480550abe09cca398d9b0062214c3ac87510a6a001c32881e50dfe1864084858b1102510c03f441f9066107a21bc3c5277110ae22495c0883f0f146fd80b71c0207546ed43c5816e0f646f79855100e1e74c3242ed8a9618bc38d859684cb06ac20f41efb0aa4b6ca7541d589ce13940e386df09c1045e1ec8e00816f001c05b8cc9022e1e54671411d8c7a04b4215411799e2001c05b8cc908d2047431f8cf9076633c40ea8c9d19ae045c67e8007016e3324234811d0c7e33e430c811f19d633d42758ce70b4e018c1fb844528d6104c63341d599e2001c05b8cc908d2047431f83b919f10476366811d199a139c272955f0fca11c467a411d822e001c1c681d5023a152cbdb41d5800e190c0ea411d8d9a045c67e80b71992001c08e8cf9060e1b2c666802504be010c817885d0f2616743f585310ad2159c668845719cd047608e81d599da111467a411d816e04746644117816e3324003854f022e07bc37586ed19ea00942228ced2a22190caef848319ce12dc38d81d483df045c00380b7199211a431f8cf919ea11146768643023b577c1d98ce6822f045c08e80b71992001ca88848119ce11a431f81d5876633e208ec11707b202dc66480072a221204673846905da0e441da8c9c822f001c05b8cc909ce33b432a87df102655541828cda816f001c27584e7016e110c08b8ce30082047467e83d919d633c422d8ced2b82205c40c88010fca0f0c285838e823b045c6718041016e110c00388710fbe204cae08ced08b633c208bc0b70886001c22f8ced2b82205c40083d719d6616c1f18cfc816f33c4055d32d094100ce27384e508a6010429f97e0803f1fbc400985a800f02ac0198cf5015600cc08b8cc9000e33f400f80b708aa50d41eb8cea822f00cc055811719da001c67e80b7288e33d208bc01f0156001c0198cfd016e139c2728ccd022e32741eb8cf519d61b64c2d8cf110060e4441981b909c1045e0558033003e11845058cf9000e33f41eb8ceb30b661a4403403387ca007e0558007016e007c0198ce31c02351408b87932649045e96183db00d3616c6f740338066007c00380b708a2112cc3a8e5d1c763564992879325860ed4c2d8e1300d638a2019c033003e00dc2bd800707b601a472e81371c5101a605b8543071e1f94419800709ce139421d84dd0dba379a019c0ab000e02dc6718e0100d237ea00fc0ab000e02dc0198ce31c0237ec00f8069a86a0f6c6f7401f806632c46fd80ab19c6007c05b8455088e37dc68b81171be500ce00f80b7006601a4228844b04ca61d465f8e3b022f51ac1c880c180be01740ea40698066001c0348e5d1ab2010c09b847a80d300cc00380b700d2010421d80c11989039612f8e348183001c05b80410876007c0608e6703ba360c02280e51c32115c3f581ee81cb007ca0740c1808a02dc020843b000e0ecca078e1880d300cc00f806901ca045c02180c0822f001c05b843b076634cc66295411c31039600380b71cce3574021843a80d3007c01980690183001c05b8d5f1a0a3294c2e946b2a6220bc0318d390fd6115c6a44069800e02dc021843b1a663314a8b81dd00c6360c70c95590fe6115a019c0b7015633d4228857b0086333200fc033003e0f1403480c10156001c67e8c9d07e233e405b94470766169a060c4eb09ca104420380cf17f501a60558cf5023632fa00fc0330156001c05b807101ca338c7008dfb1a2e045c36c804b003e03046f980691bed0306a2380b680d3476c22e97730dee302a00fc03301ca02ac6718d17022e047427980071c0202dc6fd86d900e213a42218447004a19a46fb8df303a65dcc06086f700d2007c60840e580e202ac00380b709d2039421b855d08a2112c1328cf51c76012c08e8117004a476c37781d32ee6030437b8de500d2) (ReplayFast.packedGroup 6 0xc222844d025e047440e88150f3a1fb4082412f9a56001c1828dc0822f0c146e2407f80120fc4351400380061f7c3f487eb10261e741da84570766570408b400389ce13a403f84250846000c286838e80ff207440a879d0fda0ed422b807f0766045e00581058766115c0048007020a045caea83f11a12049e23486a2822f00246978d7f021b046ca98410588ae0ed465481050766330a082c0070a9600f49b98cc5194a097c021972880ff20543f68457076a20743ce8007076601fc6618ca90a9600f49b98cc504be14fcaf48ca480ff01041d988150fda20743ce807f1aba078c2a380b784be57a203fc45703ba00f44388d82807b0f9c004400b997635dc0ee8e4c801306c40048d270016002408281b1016e13ac201803d04ca01fc1d88117169901fe0d8800b007a09942018009016e13ac2748117169d00f6005803d0012043405b84bd00fe045e0e18e4880ff041403f80b7265e1f9441984e709ca137c4a08d90807b002408683d91ca50026082810d016e01fc27384e5022e002401e81c309be20bc41988130fca10ac99783d9021a38640358e40807b002c280810d036201fc0038d1b07ee59540ea8ca1077234bc2a58567310e16442cb8497090e18a40934009816e01fc08681b1000e089c0048d2f07b234cc997812f0fbd002605b807f007a13ac27384e909ca070c26f882f106a20cc3f587730fca579c284839f0012054a08bc105021a01fc05b811703aa384c1d98e5b026e1fac1ec87df265e39720eac00b0a02043400383f700c657ecac591a50ad61c8424b8c630d7a19e208bccbf1ab206c4695807f0a8e075408b8dd504f657a20eac105016e2d9c03f4117800e01fc68a8e5b0a9660f46d4865d1af5041603f810508a611347248e3b022e384c1e2807f020a114c724844d1c76045c7098007088602dc31f8187040e04dc28e87f4826f001c1da8457197e57546bd4105836201fc0038d2b1a4e111469181171a36089c6978105105e04be3f583b508ae3284aea8d08822f01ac0864105800e06c403f8d2b08860e3427384e50c7e1b3408284e0821b06c405b807f000e139c272810d1c52347c71281c308a6075426f88330fca0f749978e2d1c5e18ac0c38858821b06c405b807f007a001c27384e930aa200c961881910661f7c086812f026e0d0caaf81170a1a108c0ed862b030e21646a841db80fe02dc1a185390362396c44d8d2e825f002c28181b100fe001c22181db1a56111469181e51a5e0ee465083b3025e346a0f2c07f071a079400341db888601fc1c6800708a6113471d81db1cb6079631f818707d5076e005850300fe001c1dc8cbf0766384c097c4812b160ff40ed410d836201fc05b8e491a4e114c44d4053889a5702005c0530016139c272807f03620e341ea8b65020b1034c42405380fe002c27384e509d631b42038a8b03ca07c438486ff080a32240868e350362341427384e507aa002c5b280b70382070c6f2400b8016183c1ea81b100fe02dc27584e709d213942028b5317f617842048053020a4cbc55087df0a22204c2118d23038638ea082c4eb09ca0f54005840516a610340d8807f071a6212029c07f071a002c275840509ca0f545a9840d036204ba005c10502020f5427584e5080e2d4c57a80530812002c9948c72825f6214216400b89d613941ea8b53081a06c405b807f007a001c328870509ce07ac37f84e913b610b499793b50fbe1fa462f88130eba31c4005950b13a610940e18d2280a713ac27283d5080e2d4c2068af517f604040d880b700fe00f400386510e0a07ac37f83d90042179c0298c730172276c3aa842d258661540ea410580fe0e3420b83cd07d60f540d880b7007a1c240f281f10dfe1394082840d14862db40f7810d1a3e38a422981b100fe02dc71a812f1a0904160d8807f071a02dc6ef8105310a1d3c6f2440d836202dc0e081c71a5510260d880b71a66070c72e43d58362077a1e5c3b31ccd0f161138e5a840f06c403f8d3308a639720d8c1b100fe0e341f580070796190c1038987000e0f2c3218207269e0f1499681b100fe0e3427584e50d7a0fac2a786ed0bce1754012891f0c062fea1e5c1b1078a081c03f838d000e55e425f83eb0e1e1c646354207878a4cb40d8807f071a001c2318469097e130438b870f03ea07f4a3a8a13080a26d41038cd906f10f1699684eb09ce139463683c5080e1014644800709ce13945458d8109d2320c23492e318ae2c141dd8c8a878b001c6c081b1016e02ac7128e37060a36fcc2a92bf02390d6645d8806836306c400383070ec506c60d884e509d60d6462a84eb09ca2bd40a284e509d631c4003865103ca1bfca21435987aa0f2c00383070ff906c61ea800709ce13941fb81b1079a3604ab28c568363001c0d883cd1b0106c61fb83d5028a0d640d884a086b3001c32884e703ca1bfc272848d091e1c5c0fe84c306b106c60a280070ca2139c0f286ff09ca118c234840925c64b740d883f7091a123c38b81fd0986315c1accc8b28862c120d8c3d9000e11a420492dd09d6139c2728c6d13be06c42068b11078a0d62206c0070a9659aa1acc00708d20d6496e8417060e589a1d8c3b10e220f12204d2dd07ab139c27484e514260f34641435986b20f5420783cd14250d662078025000e11a423184eb09ce13942028c6d0362)) (q (ReplayFast.packedGroup 6 0xd0409b8bec81e7104cb6d8413159a078c215859901e510ae5c48bed069e307a004c14b09ae0022212c00705da15a435f984e85a70b4c4534423aa620a5220fc2952a620a72206c16f2db90d760b7821300f20d72204c33f0d0658840b6823f2d7d0f562d18381252e217432b87928797078c76e43c58a8e025442143b184ea52da1c7c407215a17e21bec0cd12c50d66b1d803f20710d0e01287690b510ad615a82b8863b104c356873702050c3602e840085c3007c53142cba5e20134a35805d0c950b0e16383568503431471a923884ff20ac71a922b24722bec789427d86fa0dfc911426d94e2298c00f8a6c84cb0b1c0ef878284b30b2c71a42298f3214449804227806a5eea10cd1671c6a4212103c8b70eda2a342668a9083e318ac16341ef80521d920f5c10b11f107962a18e8082bb0ba43968077067e0574a4641db82ee14ba0ead09b23ba47847c682eb239906c67688e351d3505e601a885c82bf18cc12c4155a55a60c209fc0250ed1000e0018856826f000c170412f80061842092c0032d61047e0018228823b000c964411780062b82086c0030249041600194ba816f000ca29408580061d3203fc0030f1101ae001870c80d3000c426405f80062122029cffd08a6466a026c05f28d500ce0668219004a12d200fc72d144608540b6833d003e20f427d803314e64e2c04e9389099a29a4535803d8d7a225a019c4fb0d062aa479f84cb14d2027453581ab1159007e341833d02da1cb43bb87c910f6529c19096b7017601c411e8577061a2922005c4f51589002639796d52195001e2a587210a61000e003800b0a96000c2b380090066007a004c03d001201a4001800b007a159c003854b00121644307811f050100f60058003000e152c2b380338b2201ac00580250006159c003854b001213ac27384e507b6103c202843318d9000e0018d490006384c001800900160f946f580431c1e00f470c800700663834321810d08b650e470486cd29f500ce001800907ca37ac003880f0fbe204c029811d1a360c146dc400b80060024019800b000600cc0428e16806701fc0268033020a013405b807f00e2001c275812f026e396c6eb8e3f063a05542228d2f08d2045c71683f7279a0a645d8411780fe375c0aa8d2f000e1ae408b4137810a0132097c04d00fe0ee46ae412b88b61f1a082c04d00fe0ee40358e4c809b02dc03f8071000e13a400f804d1bfe35146e58dfb04fe04146f9845b09021f1c1c2843d053235a40bc8db5062e2e8a082c01f009a37fc03f8d4504fe14ec05b8dcb0182007c0268dff00fe351468a87931026047409b40c1831204ac22494d2816f01fc00380b7003e01346ff8d45060e37ec68b806b1be610acc34881c80d7001c321845b09021f1c0358439003a04fc9d88977075d01360268008816f01fc0198007060e021472d8d2f016e030471f40b79aba014c40c87e5101d02161dc807f800e139c272807f016e02146528307197e3284229955f0fca20cc26f81c5195d021608280848183116c240849c810b030400480450006001c7078e0d0236116c04680870942127402e85030a025bac04240c18006002400381051a92046cc1f83071ada384c68d8d9f085653fc32e40b78006002405b8cad25d6373205bc07f0006001c05b8cbb1966329418e8cbf205e1e6c3f3955f101e110c2298cb91942190ca6840b780fe02dc0608d5504fa0d6400483db1c4a616c03440c1800600240038105025e346c234951701820812097c0b7000601fc0828d490a561e6c3f3812f08a6384a097c07f07ba02da082d2eb001102de00180091c2e4bac661407f80060024003801f00fe532c9758dea80ff007c0048007058632c2019c3b91c99002e1f28dea800700cc005800307663932034c3e71ca500ce001801f836237da005c003036237dc00483db007a000c00587ef1002394cc2d8e24801715dc00183b508ae002a001c069000e000c22d801f0c7e1b3401e84e709ca00cc0af8e5d2baa01fc6c18d3308ae114c23887f0806701a41da80070006116c00f863f0d9a043429f80b7020a115c3f7880130b632d4714807f0066347a082cca91af601fc0198d08816f001c2a595d50ad232d42c8860f0b8501a6003801f007a152c0d88e0100d2201c3ff879d0fda115c6b495d526e632c412f8d45006a5ca200fc009003e0f9c0d8812e803f00240ed811b021a06c405b8def003e075205bc1db021a0ecc29f8e2d30b6201c3ff879d0fda04140f180b71ab9076e0ed83b3076a330a0edc1b104d9057e0d8815f007a38020afc3b5007a3312097c3cb1c01000e0d880030012001c6f983b3076a38fc65c803d2baa39046b984570fde2004c2d83db1c4101a600483e707b601a4700410d87b60022001c00907ca000a026c04d08ca001a001c003000e37dc0978d1708d20432097c12f0006002409595c1102a1fb422b8d6903b607946ff811b02bd079622b8d6903aa076e003854b2baa00f4c1e8cb11c02372c0c48d450a8211e20eac4571ad200246ff83b7196260fc370412f8006110c086812f089237ea086c0031bee00240ea811d102a1fb422b8d6903b6043465841db800e13ac2748057076e0e7c6ff85570a9617ec2c841d5800e0c146da41b187ca002209bc009000e04bc18283e51b6904be00483e51a2d000e00184451c92) (q (ReplayFast.packedGroup 6 0x41c12f81f304d10cae0839312838f18e40e391ae85bb0f143a593128063426c19591bd069e47840188071018e40bc3cb930f0f264b0c24983db05ba0ed48e691dd0526471c2d195e5215a133c1f683c2869f0f9c018432b87ca00c601891df065618ac0388664865701c419582dd066b097c083432ba3c245348de909b1f1a00c48ef807110d60ed48e682dd238e2dbc35542e1a79a4732018c2e123c214d48a683b9065646f48e683e500623e32170c5bd05c24752195c3b926110bb633e86af0ca61c9402f95f085c30f8c8f042dd85ba0f8c8f083d7239a3bcc1708f8d229a21ac84d42dd85ba3bca170cef307ca0b768de83b90d96477a16dc593082d0ad628f851701f50abe10a872d09fe20f441196c90eee1a049e783b72ccd09665668a23157a4b4456541fb87c60f9416397d9271a0f940fd42578e3603ea120c2c703f7001c297415f82be06fa00ec01d269507562a4829c836f1cfc4638c0481f7165cbec859081130f9404482c701f61784044c3e3036e0f9407d860f2fb2022400394031dc23b7c74d8ecf1ce627ac9c840fb83aa1662053c049001a1efc07d80a683ab1534bec85910ace5dd40db83d72d2a0d1c1b889fb082d06de2a6841307e216642c885690bb905e62d18178813f1bdc003809e82b701141634151a11e53dc8b8410d94b228ec52f8a4f04ae3cfa083c3e507ae0752081d7d90d9503ce3879590815b150431c403180621d02017c0ad005e404c079900707720ecc742900f2012043408183ea81e73f0c7f6802f202609e40568f4720220f8c80a82eb020d00be079901507c600bc0a88e8481e700bc7428fed1f8602b47a3886b01e6041e1eb900a805f3fb4056810d005e016e1638006805f00bc8048fed015a3d1c808810d202a3f0c2a0825f051e57ac1758fd70f26402c02d856125660f5c1209593200e0b247f28e3504b2225492f84430c7d00be08690151fda3f0c0568f47202200bc660825f05d6402a081cfc302064f343718e3482074f3408140ad87ce0f9480890151fda3f0c8038043015a404c083827925f208e2056d00700860f6c80585a301e63a140ee8fd704c238d412c80ad10b9041e30c810682a33f0c0798fec826f159c047410d87c6078c12f83e707b2402c7e18f47200e151c3d08638820f0f241ed900a820707ec03183f70ef640441d58335088a4032079d00704ee38d41da90090ace243c047c5eb2fb24eca00fd7d905d9001e00f808f14924cb45c38217000e183ca31872b2c9205dcc1888390f9e03cc1a0842b05e24cec5c68b7d13ca02741b586b506ca188c309819d016e19ec02f40f3800e007c0478a49265a2e1cc18883d10f61f244228839042e183ca31872b2c920b245bd836d0d060544555839d256e2ba454e96cf02da18542bc8073020e09040db805f021a01fc3d2835112f1023e003860f003e59241649463265a0ba453682e905c22314395834108560bc499d8a7314ca57bc04e819d1e7e206c256859b1072194c32c8613011e041200fc21f003e0dc2047c3ff0fa9007e99680070192593c00f823d011e0b945f18be72d9a10ca047c0c9003e08f4003964f265a2e2c5c396cd2bf9007e00380c92c9e0cdc996860f003e2e2c5c38215125e599c34195fc803f001c3078862800f001c5c4840f000e2e1c5c48aab003e2dec0b6841314922e2c0a8872d27c5007e0038b89003e506404e401f800e007c2158b8c803f06e400386cd05e20d043b18932800f03cc00f9069004a001c9968c19013a307c0818bed0d060cec4979632803f00940798007003e308460f810317da0cec1778599125e06fc11e808e803f0094079800702062fb49968c19183e5dc499482ef159a1a6c00f410385e203ca003d32d0826001c5678a2315960bc418f8abe800f1cdc2098177026e29c460d82e300ee0bc45f382af17de23e4aa5816d020615a450882b126fa001c9f086f102b504de209813714da0bc417041378e6e104c0bb82e300ee04dc5f182f117b623e443e8577020504de2c48737082605dc09b97710e2a1afc47c954b01ea0cac16d810303160c0c2684137826e30741a782f117e104de03b833f0e6e104c0bb88f902060bc40bb87372a9608f43928413254a02740f1984301d217345f59425028a39c2079c0f3013a5064079809d026e0ad453782dd066e307c1a092a5159a2fb439c80770d0605b4b538c1885bb0cdc9c58c21183e194432d8c0702c20d049528acd17da1ce4188807702da3064177862c856b03340f18552826f03cc99d809c81e703cc09b840f056a2b3c5118ac115965bfc39682dd1586223c41e88390ff2209c5658a23159e500c1fa831f0b124e9c1ca8abf158e5194ab2970908322b24266972c85bb10b44d042b5826e10140798137081e0b7415a8a6d003e2eac53142b5881e0b7419f8077086e0b8c39b817702060d040bb984d056a613c5f1834f17b50ad62b482b5142110de0f1802b06ce1284221966d14362c1c77542dd87261cdc5388bf918362ffc171807701c22f9c16e837903f24e8414f87d5224e308a16ec19d06d60cdcb8d82dc88670d045ed4137826e2b32216c39507e904de0798a6f28c60cfc03b813685bb02144f6413797ee59240bb813705ba0a7c9968c1919f61f54610842b8682449a09bd4632c92036407e841717ee06741b58a6f0ec6) (ReplayFast.packedGroup 6 0x51720c0c1a1171505c606584f503022ddc47c83371572104c52e8b25042213e441e877702e106065c585df01db1af434240cb9716032c99d818b1021032e99d80cb01d905c6a1483411751059e55b8583157104264968ab681f30c4c00b97d48033037c00c40c982e213f200cd2d1306215dc41c931f00320a6200bc1db00960b1c009c0130a92011c00b97d93049005e3658013800a011c02780170026004414e84ef127626342f383d10ec6059a013d07f1d360ee484540058192012c0f081ff0192012c00282f1004e080c07c856e804f012c02380c90022004c00b893b03fe06e4002804f05e20b1ca9080270212145434882510c1260942ba4109a6061d8c48c40f9817a03e4a2e81812e66042411742038192012c00995208213179416340058192012c02381ff0022004c0278017127606e40088005053a60942a482c6800b04241018763094223ac00282338ebe249c4f7420384b60954290912727f625dc50c41b98192012c0dc82c683ff03240edc04f0096136a0dcc5e10191042649b924c8193001c0238143053a0a4cbec85692a460324003804702860a4c122829d0ad25f643b18017002600440a2933b295e0dc41b99127013a332c10581f503ee1c44387833105de0ad404782b706c624ec16a84a12e9a1b0c3438a648193011c003814305260a742b497d92a4606e439a870f0022011c003814305260a742b4825d0ec64cec1b88ccf03ea0044023800705260a742b4825d01925f640258017002624ec67481db06c20c140d784a10d86042434741db8572149caa88a1883735ba400341af94e62b4461085b5184506b68289287218259dc91a41a58d4e555a067c49f019d064e176879082ff064c4474143868e001a086c1330ec5028609994ae80df337406980c507b60f9406a86510266009419b834711de0d04183830300de105c2cc8b63046607fc0bf97e5093e128424484810c0e0e8c22196b5035e00b40a181ad05824374a2e829f193627cc086820301422a8c0ed83bb034a06e2101c59913fe131c63f83e10ec22c2a0bfc133004a0354069834711de0c1c181859906822d8c0ff80c506f6098c01683a502fe080c2cc8303060e009422196b50cea19bc2208581050226c429898810d820f8458585bb06ca1b7c1558d0d2321098e1a38599060e04cc47780d504c6110c33a84350b022dcc423426381aa16641bd820397965664a2e982b122a01e4b0f41ff880207fc101888502864a62119c3fb2532127c250817b2d6a49fa10fc7132efd01be39b9417058207d40fb81f900de173c30f863080df183c2c6984d011e152c00f84310ace15a442587750dfa01bca0689d71366110c13f8c8083732e94614807d05ca3b72099c2a90822087c2098337068e0d0406481e3000e1664497813323264374a7e8929065207f4b868b128267104c5c38aab17162e2410a8550823705140e18746811b0f940d4400d992e04cc00694cb133500361f18133046611ac37b808d001a23ec2308049004a046c00d806300c209944668263176e2f645e3839723fe47f436c91f8823702340068133046611ac1f1946b023606e49094265811a216a119c08d001a08cc13286e08467078c099844307c60234006831308be097c0489215214a4824119864f2e1d09961f197a103e70f941ab41b9a42248547ca90a5242e23ec24c8022811b023402483d7080e07ac043408d87f2101c1f281b90266119c1f19211011a48547ca9201054a42920dcc3e30371076e1f480a083730b1c0ed41a9858e14ba02dc05b22b904ce09994c303c605961a38312826701240d481318e7a05940998131136d06a60d480d5019a0b2a0d4c1e3004a124402485f52982021c0d481b91f3106a60268049010e01740d4821b041106a6024929b03e6021c03092f10fc21c0c0d4804904be17d440882b321d2447c8fb8f9522b2024c2d282a283e700943c093fe8373012495885330bea02c403090ab21de099410288b1037218e20f5c0630619072e20b83cf0801041e021887082035f6404cc54b304900c60c59126804700c4779800507c60cd40f14005800a00c47798023213646f4083809923be04048f0914d0d124aa41d9902f238e1e5c9e6930f07924732080c0cf020200c4779802304be00140838099237a426c1f38f8d07b2473416e91dc820f46f40188ef3004607748ef83b315c6471a011c0311de6008c0f591e12136438c067914d04d2001c08397d9237a010c32e87930f364b0c3f38763082e0fb424991dd0396079422991e3005e360425183cd30b247320f5c0cf0202477412f83e3237a0a54249844308a2478c0e3c1870c7d0406003914c819f00c4779909b229a071c08083f1019e477c3448f8d0a765a2c88d8021071e0caa0e3d14d213600c4779800503e60f8c1f381eb07b246f47c691cd23ba151c0e341f3a13607cc8de91e1229a00c4779800503d640bc3cb930f069e0d4414791df065653641704351869e426c0f991bd000a00c4779914d03d640bc3cb930f0f264b0c24991e1052a0d448e38cc12c2e47341f685a32bca0f0c26791dc86a30d3c14a90e3213607cc8de800500623bcc8a681eb205e1e5c98784930886010c8f08541044a15841a891cd2bca0f54366863f23c50d461ed82c6869f00c40f18ef283d7097c344826903d64daa0f9c0311de6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef49968bcf156e043439681092845045655b932d179e060c5eb81911e7e20f443d877701961ca44a9894f2fae2eb41788ba70d061f3419e8389022906460198b2302ff0354bca410d82fe04345e7417fa6522f5c394878502fe2c8c10694af019609bc41e834107162e9a0c1c1a1171105fe1458b8882b7056c1898923061105bea2689c9289504fe16080d0822718bc31581130c020344bec82c1054e552cc1e957f0622034431582c1054e18bc30097d903c650641bb829f058e0f94089832701e6104c307857707b6005c2029845027e05bc2219553134505be100882b04fe09dca7b8f12827f05140fa820b03c60cdc24f84a123b6269c24a8443098219ec09f816f02fe314c3388b4b13a231720bfc17f10fe1aa4396872518b505fe42087792ca606445d2807b150905be0fc820b02da1f2c2ed413f954604fc0b78d0b07e62be20b7caa515da0d94587413f935e429c783827718fd044e2a5983d0ba503ce06897d90b1a0ad439885df058e0b04324854b027e095cc1e86bf2a965432068c01f02165f64003841328063b6205dc61904b5016604381eb082d00f644a973b03d500761d483ab0a420072019cacd0066303c01e8c19042a307c3408059184202ec60380f10cb606ec554883d17da0cdc41182f1063610345fb8419182a206c04e80f3261902ee02c8c210066303c60f8681007a3064566816f017603441a3834117122fb4089809d04de136441e95cd0eee1f2412a9620822703441a08bed00b2308401e8c19183e1cb45668215115a06ac1c58c15107a132c27d40d1817600f4019849f004502ee02c8c21007a306460f872d0066303c3408acd02de009419b833d067e2fb45c482f10fa62fdc5f2836b0176027413784d9033a20e444487cf020a0b349fa40bb915a4c34c1681a71261016660f8acd004a016460380bb066e0cf419f8bed1712225cbfe893506ea1aec2f181f70f1902ee60f8acd007a306401982af181d016601e8c19183e1cb45668033181e05bc012844309361cd402c938b0d7a027413186f30dea4e249f68bed0cda08b449a8337060a0cba02ccc1f0066303c01e84430936306460a8821083613245fb9275302a222a01ecacd0066303c12d8411080629bc1ae8bfc80672b340198a6f00b230643d18c1f042a096c03c817f111e2ba419b833f107e2fb45c492ab0f5a044c06f8be4806700cc01e4059807a1ce40ca80d100b24c9c5374059980e308460f865b0e4a084c03c805908162fb202cc33d18f900f605d8763017600f4610809d06822fb460f96fb00b102ee01e8c21013a30643948c1f04de20f43bb87c910f6060c1a0834717da2e2454e8683017658820c1c03d1842306404e8c1f04de20e43e7883d10f61f243bb872903062fb454e96b70d06588411e857700e202ec14d8b88830709743fe4059acf6301a01ed38f183e099404e84f50f4600f4221814b13ba20f43bb8735022a2fb41a090d32fba0de453781f503922e2402c87d3182a1af49e3860d0d09045619e857c80b3128c1a087fd02825d2201ec20d08ee096c603826717da060c3bb9653107e4aac1a082f1007a5f745fb8c1514de016408a8079022607049d64183907a060c01e8c1484cf19d4457833d0eee1f24156857c84cb1a4c5f687170e2202749c78263983e0cf40b687a327125dec603425b8286096c3b18c1884b7096c04e8787000d097617782f52bc22fda12dcacd000e25fc4bd8c1f068e449c61097d717ee0bc4b7c8bec84ab0a1c139832084a321dca2282d0849f10145bf4233a95e08ca066d071050a09e475540ab852e3a9a014c3470052078c05580d507ca001cc1540aba8321662014c0d501560334014422f86fe14dc651422787ee0faa10ec4a31a6100de01b80431d35007e085965d03f65f64315801f044e24f4003860f043a3a6c76f8ed11dc23b3caac86db0f2e4c3c2e283c90b4a3b5444a8ebc844f5974bec800703f6104c085830728063a6c7688edb29ea3a0a00fd65d2fb216343178629004a0ad408582270a960c1c00f8425307a18143ba88e30d92103c00386cf043a3b6a113d65d2fb207ec0858405308a001c10e8e9b1da23b84a7b845115f1087620994028407061c33941ff814233da08dc0b102350046008824e83fb1cac59840ff83fa03fa0e9c4590fed071e01a8266830b010c1134161a7de0da20abc2bf0a5d04be30b812e81ff069c07f40a9831651ac03085f9015211a40e340a9808e51ac03081e3031617e4bec854906324bc40268157061615240f197d900ba16c457580fb057602a42b2835b0eae141425089e9093d055e16c953102c2055c1c8818b008e17e4a3580150e7a152418c867308d2061418596692706248424f4161afb2078a0abd46b02c212840ab806103c6006c0c5938b004a087436381d3057e103c339829483b70bd41964171ad863dc2065c0cb265a2f42065cb8b0193032c592817117b213d464280c9175e076c5ea81ff055229720ffc6b5033a0d949db9395016216f49e887d483b7032c59280c9175e05c45ec895912ae183cbeb40c992ae256406584f502e232149fd8b9d014229740648bd511f20cdc55c8bd90e52252cb2582f1175105c60b88b8b03031afcbc641719716032c5928181177e135c5d7817117aa4ca452e84fd10761dfc2f3819d15722c04a1941b996c6) (ReplayFast.packedGroup 6 0x1e6c3f3819383ca3c1a0afc00d1d3e09e476741278a763454af58e7680b70f941f183d71cee3c2c02d8f06824b0484bff815e82370484079c0f3262a0494bff40f38e6200943c780f3004a1e3cbec81210d9624e2079c0f30fb103ae09080ea821b0f645b140db80421d8c09081090b7a1c1c2f98b99173e032c0c1894701b60032064c12102125ecc064410786da043204ac5bf0325016e1758f00801b486408d8091001a47cc854805b1e12025413b915c80b7046c048800d23e6016c8d98307020d046e02d91b30042049c05882c7023500368ae83d7240a049c0068f0900b646cc010921d10d642a2093c1271f2d016e0ea805b012207048f980412432114c0e3887083ab484c90e97430142048402d8091038247cc90c845307ce3e5c1ec9205066e0dcc1b8876b093e1c4c0fc920d0902022a0e0c1c107ca486400683371f2e0f5c90290a904e20baa02dc1e100b502561c690a9243238d4473963f03aa5dda02dc09500b6049e1f2812723e507563eb818c812b075419b827107ce42a41f191f30a8e3c247cb95eb0f361d6c1ec9205012a1adc8ae41e1866e077e050841e83ab0cdc0e4c1e30142108a0e3c7e90f3a42a41d8915c83830f8c90e4107871a239c0108c7b243a42a487681070fd21e7432e915c836f0284c39412787ce487429f9219071a049c90f88e703824c440db4127a432049c04894f52151049e8ae80a121520f9c90e853f071a071c0c681272955071e1c681c70f361f9caaf963f0fae484a0e3c1c7205e1dbc78441c187b60f9c90c92052a5248720dbd55f215106ce35a84ec835b17bc448413d88fe25bcb8a9165044204f483f416b88fe1b5c4b5414f838611540a781bc82d305a40b58748835700844084173814205ca0d3c0210cc9065675580cd1dbe4d141308eba83230d9435a80b52bc20e1c998401f837e007c4d9418b8a9a60920c3c4a32f6a07642668b26830b47948a7861923cd033606694b08307160c2c380ca82df2d1c2504137853a032a095c5412609048e091812a823b1a6434e869f0239040e04987b32bad03fe00b8230801f003c97582270976018c9a390ad1149002e01996e519ee002c1738abd2df22f6a07dc185260903162a580fb0ad2159432f8e4b0206028c0379825026e01141ed80c506321bec184842701fe449c2e34103820607c409bc1370b31040e0378103002e01bc2a5964503060fc41ed816e830701bc04c40ff87ca11ba068caad25a22882037c18300de0c1c2a580fb0ace042c07f8021014603442cc825f030e1b3404e83572d0e58ec1ac903910ba168c1ed9269038a18ea0c3c06f03060c1c2a580fb01fe028c4bb84430ace042c04e89b12c7640e4a7b81c52469060e0378307014607ca037c021265a01bc16340ffa832152c07d85630ace042c012830727160f041be88e303be60b408a80ff311a105a0b0c021058d04de00082c68147023c2b2813701465f6432f83470025056e2f892c7279504de2a589cf2e7e028e012854b026e0ad42cc86cb00420c1c09289cf081e007c120951d01a6028c24f413f804204fa080c1010d9504ce97c9304824b03cc47c41198d060cf435240cf88b20076240801c817b1b140d989fc815f26f45b5408783c62c4a041c3931482256a040c08100fa01ec516408194a601e45594049801e0086099818a801f449c0248021080a0204024800f02b6049401097610bd216bc20381eb28d65e1c1ab408185120dc41b9871303f207dc0248021080e00942eb85e50bc24c0c96e808b010206fc16f868d0212032c043875f2c3e0cf40114081a2a21ebca2484af25c501260408049051217840f18599010613bc043c5990212032c2c19192810717842cc84070a4a148428a92dd06e20dcc0fb81f90e220e8406780830ae602f40df83330465020e301808a8103049447c980480934b7414485e10949008696e802107c60a242f084172606078c1cd8067253100861ec94af2a3e008416992dd082d0086092802125ba003c0ad9581009223240fa9495082d012614a8061010e51ac0248475036e06b2010d58102b6049400797dd010602041f18413300a17a42d78407075a4b74010890b07ce04645aa86cf036e02bc3ed415b877a04962f092dd295e0dc41b981f90e2604943e2808a824b003c1b9871306e207e4a5780250bc24b741ec80590116011c452857302b5003e0ea800f0e6e1ea2007c1d5001e17843d4400f86f207e4b1381d525ba049428f85270b56174415a85ad001e022c236806d075e122c5ba412583aa23e4bc740138ec6127c64a83708003061cbec951f300a0f9c0f0897707b20f8c2b180010a966094092816108de004c0b7c76300b105860c397d9004a547cc02854b000260941f381e112ee0f6409292f10ac6118c1848161084e0b5c0fb837082c305bc1509520824b061ca8f854b000225dc234845b2fb2601418483e7057e60940f083d90ace15942b1852125e2005409285010e3616dc9df89c502c20bfa092c49f30f6022a000d7d907c60004101411587b61002086c16d024904260c18b230212043452d8ab7042604545de80cb03222e9c19e965b30422f3a0c8c1830bee2c8a0c1c109156e04545de818306ca2eb41788ba72df6032a0c1c115177a2adc0868a5b265a59e45e7410997ae1cd40658373066e2f5c9c58b23022a)) (q (ReplayFast.packedGroup 6 0x23ac17681ab00ee032450180db0545030e06189b90091030e024801301ee04842cc81bf01960424012802106260c2432882ef267623ac17681ab00ee03240c180c281ef00841498295015200041894013804a04840868049024200842f285e70f5202a407b82cb0ae215cc18989cf002503de01081210bca1ea402480a90bce12a2012c04903960094126802105960be4480402583960124090802103c6240417b82f9059615b41298573056e022c1f180f7004a03fc50a41cb80920084210410d821a0ada0cac0212a2604320c9c1210042329a079c2b701ee072a075c1210b9d02aea8e80fe80ef02ac075807701e6001c0c6c021058e547416094690e6e624c5d585fd043e16cc18182fb05fa15541a14077815603cc0758077059a4cb40f1818d05ca0b8c0df8233055e08f41a08c610326578c1dc8408831b0b84996823b059a03ac1a08991065502ae2cc818d01d6008403b800705820b1c08d81e3081e02ac171984d2a1a07dc5d593448157032c00380eb00420634163819503c6046c05882c10aee03cc19b82b52a1a30e40b58bab015607645e99781157502ae1768725015608b455a92d5174902ae18d88f50d0602ac1508079155d0656075806f032a0c44177800700420b1c08d82c1031a01dc15a950d2dc20d6c9968737282e325c10581d505c607de1ed93bf040e25120eac337019606ac2bb96670c5219ec27841ab845a2ad434d8ba4832b5f4c9a2418d800e06ac07540f3800e03ac077c021142d03ae03b80eb05c60b9c47c810881d71b2c07580cb11f20b42075c0f30d9a01dc0c682a701d60424996837326760dc411d87110e1e0a6c17081f704de03bc41c832b0f9e5c94198830d05b20bbc8bb418d81e61c9403b82e5265a23e499d823303aa0b5c0f182af04de0d5c41e83650a5209fc178819281e703cc47c912705a503ce89381d880ef01dc47c818d00ee03cc207825681e7063403b8121032a03cc12e419580ee2eac0c681f30e5a0b7c2c4833700ee04840038261017e21fc16388411e7e0354132418d80ee048416f8007031a046c47c8bab066e0b1c058807b032a313c56e97171859065618f978115a506360c6840f00ed063603b812105be311c08d941911f2078c56c87451892020c19b80430e4a2eac61481950d0605b436d96a480ef0b7c996807718de095a03bd32d059a0b7c0c682e915b60cb416f82ad03c6063416f82e915b601dc021834105e24cec61983650589063616682df031a080c13582610bee0b7c166818d040609ac130820d055b10ac169426b8b0a21f413596cc841b09941018215059a0b7c19f818d0b0a1cb413784d9107a20e418d85290f9e1c043408261041a0d0417887fd055a0bbc0ce836506a50b7e9968b990546032c1ba82e12ca620e43e7899113f20d0421582f106e64cec1b882df061a1c4458c81f70d6a06741b2945106a50dd639682a3042e046ca0c8aad173e2c64137883d17560e2c5c7436987ae1be415b435d861603fc1894359a7162e7a1abc043050a0032136c80b005d01fe1b780df00fd0286050826c834b02840d2435181422522005c0a10015034605080d0869f028436840838142020a0f7c0a103dd02a605080a880b3028402c433581425b92199c0a11299072e05081ca835f02840d7425981420962018c0a100610b6e05082da840f0284103432f81421d92045c0a101150136050804c81030284040432d8142141a195c0a10ebd0ca605086e0864f02842ec432181420e4a18dc0a11a150c360508d0c85ff0284af742f58142332a176c0a119350056050801485c302844cb42df8142236a11dc0a104750096012888485bb009449d42d981422c7216bc0a1148103a605080e885a702844fb42d1814227c2166c0a113dd0b2e01287dc857f0284a01417d804a05f215dc0a12ddd0ae605092f082f700940bd40d78142035a15bc0a1082d0ace0508a2c855f028451a42ad814229da155c0a111890aa605088c0854f028445e402d804a00b2152c0a114910a8e0508a4a85430284526429b814228ea14cc0a114d10a5e0508a728517028453642878142288a140c0a114e109fe0508a8884e7028453242718142293a134c0a11451099e012853084cb028451f426381422982130c0a114e909760508a8284af028453e4255814228aa11bc0a1147108ce0508a8e845b028452c422181422882106c0a114f5080e0508a2483e7028454041f1814228ca0f5c0a1145d07960508a2683c3028451b41d98142297a0eac0a11489071e0508a1e83830284549419381422a1a0c6c0a114fd061e0508a30826704cc4f0416b830e2f340ec8bc882bf423c13d8ee0827b028439941278142028c47786e0813300843b1409182d604f202dc0a128d5010e02d8efd00860f8c78540438086003429a805b1dfa024473b8ecf0c323a7c11b8797261e1eac1eb8f0080b73a7c021815f071a0244021800d024e1e6c3f38e35031a5ddc78380911cee1654579845300b5024604883e51df9024674f8043001a3b3c13c83e71e1640bc3cb930f07b65364780405b9e1a02443eb8f0280873a7c02d860f02425f647858ecf000e0b1c1f28efd00860f6c50e8f0080b73a7c2cc825f00b63bf404c8ee91d9e0a34759865d0f361f9c0378f0d0086064a04cce9f0b32097c02d8efd00860cdc04c8f0d205e) (q (ReplayFast.packedGroup 6 0x7c183802108ce005428986f7021a172c16381ae80ab0084183895f007e013c770804b005200d48ed93050f2e4c3c02a83df230a144c96640558cc20542027c04f007e015c02a808b1a7a007c2ac801f01160e645e183ef0cc1022e9c687bd07ae4614175919c80ab0c1c3ca80a309de015476881b116261f5c76b84451db5015600f80a309de0a7408480551c6a0ee458987d7231611148cc4055807e5df43c980a300aa45941758d3480ab028c8b6914725660edc8b193cd21ae0c1402a8243062e44fa02bcf83014656cc57b404f807e189400e938d009e01040a2892b07ae146402b86d929f63de405e844722fa05bc9b094bf23b5015e29e8625260a1e5c987879325863b6c057919923023df405688d3119e168c698956f10a2083c0cf81cd0efa20240c7405387ca007601f80531da200d48b586d9003a53ec8b2401d877e00fc029916b0db23b4401a80410a7a1944099910907b63dd49c893c5017a1e4c3cb850f0a2219843f5930f16ae1ba439592c12ad212e4b56849d003a140c23b848522c60edc1048057073e03640ad4053a9ee007c32884510cc20f441f78af88083110c233845d008253dc01f853d1da245ac8b380350db218d433388750f3a04aa020c45d08ce110c01f853d03c6097c71a916b0dce459a01fc0532346010476f803f232a028c0f1830703bd014e0208edf03c6097c8468053233e029c8b78e3508a2466a029c0411dbe00fc8ca81b722f21c0c1d9916e808301048b783e51f0200fc020916f0f2a468c038908d232a4e348cf80cd076e45e41eb81d32336460c8c68053228a0c040ef82c7013d014e2238d15025a0e0c3c94041803e01c401f838d077252248ca919f01460fbc8d1918d0896423400f8052807f007c020808d22de00fc8cf806f1a824234029c0e50b3100fe046803f12e501068ca80411ffa00fc76f91530312423413d8053233e213c1db917907ca3e048cd80c1029e070c8c691a302460532029c01f007e062c020d153007e3b7c8b78973233e028c6a0908d04f638d201fd195007e029c020403f83c6097c7fe919f211a00fca84808d00a5010602987e90f3a3ff48b7908d0082028c8d1876f037901068468ffd0082467c3b7823880a745bc7fe92e92346028c8cf805307b9007e47c97d90116001c64b809306820afc76c809103f60c7400f4093881e5f640458007192e0afc049408b81160402049ced11d363b64b0d94f681235f64003840f01960a945c3872d0ab6093a045d7d903c6103c048809b01160f9447c806f0126273204dc08b01220f9447c840f01260802045c5fb012218bc31483e511f201bcbec858d056a026c059813f2a1a022c18896e106b613c448e8694811702cc04888f900de0ad409f950d06925f6403b809b0886046c025802923b60c0461c840f093e11dc4ae87c3011605aa059c091016623e204dc8f90122026c059c40f0225026ebec807708860f944d64093afb2044c03b409187ca23e4207941703ea0f6c39b80eb043603dc262818d07ca046cbec809101d20492045c07b040d02160f1802e80e71b64042403b814e0692017c02f1dd6281474e808b00e63bec0498e75007616f40178eeb07ae2804a7d8eee812700bc1f28eea811700bc775808b07ca39d2045c08b1dde0bac77a408b805e0f5c775408588aa02f2017ce9d29ee00bc77a838d08a2111477d80231de203fc3eb80e6805f0e3474e8eeb005e53d477a407381fe13ba018c5f301be0dbc10b96c70062280c968808b107221140398075263e4cac43b85a50126021404d80b31139021608b808528e605a43d340b381be06740cc825080ff136427e883b10be1dfc41c87cf108a1ca41b594b92bc206740e786b50faa02cc3728637069601fc04280dd02050486bf3816682230d940d9403d8a861c7200dc01b00790436014949c8203012416340ff80de0402008c01b002103de09097fe81b75bac03b40d18b320c9a064c35712e1030613d80c08187011c09840bd8a824e4411493c481335d2c139408b82aa0442043c58f2181019e0688ab4809302640094031878e60c2012c88703d222fa009c031002604843398025002600c4090980500920ff403340498092022c0098121017a096c0128021010e0a541c28395006210bcc02807107c602a4061843f03fe0cd43fd820b06e1030e4148473180a0a640d18c08817b004c01883e3024200940108087052a0e141f3808b0152259c2a784a702ad022e010829d010f009400980310242008415b83e3010e0d449cf81590116078c1c284ef017a4cec048c00702d60f42045c0130779021e0098031000e04840129151037e0f8c15b80210b7a078c04383d102d64f044f24087800e228cbf4402587c60244043809107c65eb409082b700420a54061802507ce269c0eb808b0e264c32048c121056e004c1f380250042001c0bb82950116012406189a703ad00961f38013024200cc04e8031004216f40128091000e0a5412281ff05ea0cd42c184ad0422582417885f317b902461ec83e30192097c58997152f5a02a404840c987c6021a012c1210042009415b83e301860a5404340c39782004c0188121300a0652012c013024200c4c028021000e05dc14a82b702422f045da808a8027179c024801301ee04842cc81bf0196042401280210b7a030c18582ef2676) (ReplayFast.packedGroup 6 0x127cb7482dd02f61c44028808a806f097c02985fe804f039c50c401d803a009c0e4801d004e13bc14e812b006d009e00e8039060e008401f8041270a423c6878037004e0f9418083d71eae41e4841822b0c6e0e042d192bb0f3e08bc1f6855f210242b48304039808200740db805712d500de00e8037039201048454037803a4664845804109de00dcad9916d1c6a2c4c22287d7231500de01c91a1152a45b200ec0a9271a4cb40618037003a035c0274037a71a00fc05193850082024c33080eb0209007606183db271a00fc0518037008200748aa8ee102be05e48c2401da71a028c01f80c307b6007401bd08920fe423c8418451006e5842061c10b26764cb441b828f0246097c02d808b07da4e3401f80a32376030c1c884430432131c0a886350db2199c436887510de4b0c3ce930f2b6e08d4aa6908320e60f6c163801a815300842a480a90205024e01f981d01264e1413d83990db2131a082c0a3271a2f0c00e896c80fb01ec03e800281fb01f403c81090576154411640f982c204fa06bc013010d033e0a580ce81a313642e081050faa046435840cf842607b4c45407f833a1c9c26c807e810f089c045406b98520eec056404b80960d1c0a180d0809700a40f782892dd200a40f792dd0096035c12f806b07ca1c3c1e9873508861b3c043406b865e00a6014933a80d3182c07e811480070a1c034814d0006061c159806b046e033c09782d701f209a49fd82f1040607941b785f3025a078207cc06b046e000c0c386b3025e071c16b83652f3a0782035c12f038e033c996873503e207844ee883d2dd221ec110814108560792034c28700d2060411b814d050e01a400181870d6604bc067872f27f6080c2f9836f038e23fc41c883f00be2194087822103c21a0c34081e52e0607aa034c12f038e09a4035823700d207c419080f880d3033c393840303c24b7412a84970be201a40f540f984d204bc0e3806b046e0444067406b83420a1a001c2870276080c00181f1019e5a540f096e7044207f426981e4800704ec0358237019e04bc0e382d7022209a479f88410e4e080c2f9889903ca0784341800301f21b54b6040f9827601ac11b812f038e3cfc41c931f019e0b5c08882690d9206d41b1829f113207940a7810104be03e409781c709b213141ef8c7e829f033c10185f3044201dc11f82ce82233cfc41d885f0efe20e43e784d9032103e6221806b046e04bc0e38f3f107e219441d885f09ea004c09d8203019e07840fe8111044209a41a381b511ee0b1c07c943906521b4a09dc13b046e01ae35e978c80d31a041b586b500d601a44068825266504ee09d814da65a07c209dc12f05ae071cadc813b04d1051e0098810825f0a1c06ac0d5020104b6341833880ff01fc0a3852282530b9c2f987b910d221dc0968620823319fc33e889080eb01d4b66407f89fa20ec3bf821700fe052405a41058f9e1cbc0e786b52bc252e408283650faa27549988637035901d6341836d09fa20ec42f883d10f61f243bb88390e5e0cf4b6796212e420464b5b8637025201d42bf84ab0f4e1e943b888550f82054c33382f3025e52e2004c72f2ace00220a0c683067616144a1413f800e034209cc58902550476a8e811d2dd1013e027896c826f1d8c00541338ad2023c1468245026600cc08d872b2e7e1d8c178933b01ca0cd404c809d190e0d940ce84d910720c3c2914133851e04941634131a73e022a096c5772e390476388817c806b0a4c14e8569229e422401f85411db600d494b8797261e369c8ad808f233a144c42885c90a22167c2d0811d09ed04ae0c18108803f007c1b44125803e069a091c01f06a1002e00f800a818b007c0624109803e0422090c01f0f5102ee00f80ba80b3007c02c4033803e00ca08fc01f0241046e00f81fe81e7007c0794117803e06ba089c01f04b1043600f82da8207007cc1240f7803e191a075c01f07dd03a600f813881a3007c06840e7803e35c2072c01f05e9037600f8cbc81b3007c18c40cf803e0aba060c01f15b502f600f8c4a8167007c0e040af803e30ca056c01f1889029600f8b42813f007c615409b803e26a2046c01f1349020600f8c4c80e7464c039908a8073069401c809f011a01ce04091a10b7a0f947bf804f233201cc7fd408d803e00e404f84ef053a04241f2808d07c600fc027809b0d3e05c413680730309026e01c809f011a0f942de804f01363dc47be881f1e89026e01c853b09de027c1f286250b7a013c94b8797261e1e4c961808d014a453c4c0809b07ae033c8c0840302e5029636c80a50a2213da04fd7a9013d023601c84ef07ca3e0c8ce83e307ae023401f409f89de04da01cc039210d02061f1803e8073422c83d908f0d3e14dc1f28f5721120204842845907c600fc36c83d72106027c7e097df00721154259866320f221b40a092c30439027e0e981c930350206845908907ca3d5c83d908f0d3e14dc223809f03be119c0e480811d35027e8478fc1089e21cc459409ba33a3b6c7fc81752311024e77086d91db5024606f8213023d023617591848117007c15b4055888627fa029c01f0b31010601080550082014c0274041803e01049c5808b0042015c18385130fc6172c0d740418042015402080c28117008402a80410052030a02ac30700aa06dc085917b2342015c1d9917080af)))) (q (q (ReplayFast.packedGroup 6 0x417f801919fd008e000800909de0c549d9401d800209dc13a802e8037000412f84ef0a92064a000c76f00125a543b78009000201041a381a48003007401980010052011c0a2805b05720d34030801b02ee193464b800b05ce224c050401b80c60184009876f007e022c09197ad22d23dec00d857706be443200ed32d0039004600881db2a1d0076000805b00c6017403080290ede00240098811040a022ca2e802305220b1c1f2801d0229008ea2e8443002600ec163811501b626b2000cc970001007606d97ac800304f4893802d0ede000400e80330026002400a85f92dae0924011813126760c4c18498070c8a0ac4133867705aa128457f40238652008a016d12700020ca41898651001600740198023066a0394173933b01420274178881b0131008e00981a8803b00041948013058d00063b7800905220c4c3b78009051e0a440208577044a028c000813d003a003c045945d0016008c06280330962044c09b80a104fa00c2011c0a30a96036402282c2803b1dbc0048291004500360df8009a65a00340f18009005a042415d801d000e01dc9fd803500f20ccc0ec822d022209c201ac12b0196014c03b810901164e7c14f8035072a1fec5334035821a05ac79e401d805a078c06580530256013c8c980fd031200a47fd400d801200b4c10801d03b208b402981090e4e594499d80cb02560cdc1d3800d0db6276200ec1e3005a00740038053025601e479b80292ff500760f1802d00f2013a004d38b224e0cdc016932d0576004c07697fd068203a40658035001208b45e48bbb174a067c0a582bd09c6041c11e865101be388c46b800a801303a40658341066e04244c88ba10542002400e80b102022dea01acb2113222c6a016caab0212000c9968ab50196014c08f941d107a21ec0168a9726764e2c19b8abb001a276436d9640805b0424996806727f62ac455a8003283a20f443d872f010e044455d9127066e02fc1a08aae804b60c4420812880170144005401d89ae052c012400b801600d400e400b8016007456c825705e201aa00ec02d188d002e005802d00a22b62005c00b005a00dc6278c4904ba020400e80550ec60d141dd8c2e805b00d401b8042801700b4028808300e2002c5a0407180a2002c5f1800b00a201c403a8c4706ca067439386b5003a015400981010582034c14f811d06aa30a41c587d080eb002c0564071986a00d46188051803a5a5402a40438016313a01ac00b006e2b7c00e8055068e007402a8043001600dc27a80132df230bc00e803500a9010e01b800b17d100de00e973f00a9002e0058263001607cc001872900a2099400e8055010e13d4009826f107a5ba4080838b2a3a1c44069817d04c1002e00e80550f0e002a016c01d0f0e0152005c72900162d14052802d01ba160c447883d10f6010c01b8a9a8087196c04b872909ea004c00e80550ca2059454d81632d6e047459f4037907a21ec39484f50026007402a9357167e00d608080d3023900b605289171236007410b87290b06223cbd9982f107e196432988650bda18743c986db046a41f2005c01d00aa0d1c00584d90d9a13d4009802d00ea010ca8e9521006e02c46478071006901d65f38037157a25944b08bdd06ca01fa01bc08d0136030468180ae805b007402a84f505e200b45f38037157900b6178834700265ba416081010e1e1c4c5b081f503f20d8417d808b022a53f4a8d82928017085c36684f5003a01541a3802d023600cc55e800b12ca09bc178883910762f74677877f10be0342016c01d00aa0d1c1b881f52dd21c4427a80132a3a0404069817d01621c3c26c82170e521b3407b8135107a1f240168add018223b456a8ad306c21a0c17785830d42194418981450052074444386db03d2079c0cc819b218a5a5c23e8322805b007402a834706e207e4b74871109ea004ca8e810101a605f405880db042e00b41c5809f00f21fecb4b839501c20454612402d803a01541a3837103f207d4b74871109ea004ca8e810101a605f4058870f186a30b41b0816d05f600b403c89090a3610a40a28c3b012e059433b811500c6048200ec25f0039015e08a808a803b007403e8054808702f40f98b45186a313c10b8110803b01d402b807703c6022400e80431d05007603b81e3003a3b62021c043038a3b6a044c055014a099454d815d168901d606a8074810f085c10a800280af4cb4056807700aa311c2c2805680eb015403a807b04c501d60198be700aa161403b805780a60f2a02ac055265a2e6202ac057012e13d400980552ffa2e7a02ac0570196015458c82a3042e042426c811117220bc45c780751559015e55682a300aa2c6403b84d702121cbc10b9393107e4aac41e8777019d015602b809700aa0d6202bc17f16f101565bc8aad088603c426a883d1072208c41380cb03762e3c1118b97083a0d045ca8dab1a59014627a8146809f04ac0298edc8083029c07f808880732fc45688c1d1322308a01bc99117b500a600e8029000e00140259695068e1e1c0ef91db2dd24e34009801d005205dc0028711093e021c079817b092900a600e8005265a04041f2802923b600e4020804f224e0dcc1b880370e1e07d4261816b02560154250404f803a010403b8101265a0d041ed81b90115010601c834703bd00e6024951d265a007400280530942) (ReplayFast.packedGroup 5 0x4450c804700861d8c02c40218042003c014829d01de0152010c00f005206dc20a8050802b003c0148030801f003c0628164801f5a74025800f0042058400a82c12a360f94028400f834a012c007805080970594025812702c1012e19482c7027a004a016c1e30059002e005804a801317fc004401f859201da005c01f00150006000875280ab0004483405180023cb2027d45d0015012e0008ea2808f5e8c00540438592036a01fc7d3001500f6000963a80770004b2f40378002422a01ac249001500c60009086805f0004857402d80023a6a015c0011d51008e0008ea4803b0004848401b8002430200cc001218d001e00090a4800b4314000c01d0002008400d80088003001400080070052031c0154007803a00bc002c01d0062001c019803f005a00a4015800500820802002c307005200140008627191a18dc06480230db60f9400c86250b0a2d5a016c02d005600c4019801d000e00040df803707ca00d201bcbb929ee161cc158b13070a600201ac01d048100c600e802b058e00c4996834100a6007403b8037037d00c601882c707ca00740148034806f1ebc034808a806300ac002831100de06fc16082c7003a4cb41a087af00ca022c034821f022900b600e805280570074004402780fa002200ec34700020a741498569000a023c1854019808201ca002c001000a010400e8019000a0f9407c801d800a010401b401989de0022006c0df01c602e2002c00504be014c00c8005003a008412f800d004e538cbd1803a804f00040028bb90192007401080cd0606323436d8301127a03ec3cc8855007a097c018827704f23cc200ec25f000213bc022801d00560d9c2b4937d2a3a4ecc000835d00da5ef2002c009068e010c00c800105260924013804900860c4c0168045003200041498245048e011c07a8231000a00fc8ac91970db61d8c8938038808f00640008293048a28640738042805b00640008293048e00b405540458052028c1894043806e002201dc007006100de000969c806b014c011c0013055006600c802300ee00c2006c325001900c6000805316264c840064023868e006699d8001003201dc0118009062600ac01491512f7900be01183128033000414e82930ad20064013c54b0e3d0066000829d0526012400c94fd005e04dc013402fadd21c4c1b881f90ec6015c0804019862600a402491270ec60004149800b05e2092c055804b00020a4c14e813300324562016c0010249009e3b1857700160bbc01386f1005a0a7c3b18577006602842f9932b263e21840198805022d00b6ac28033013a028436785f32b362fac60d8acb1826067c04840198066)) (q (ReplayFast.packedGroup 3 0x1400386db0031002e005813e806f002c01c403380160d3a017c00b014100b600582888057002c05d4027801600ca011c00b0139008600582fe803f002c155401d80160aa200dc00b052d005e005828a802b002c60e401180160a02007c2730017002c007805300220052005c00f002e007c029812b050a0a0c99681bf03c602141a087af0015005e0078053006e003c0958139030602cc03d802c802b009c015401183c6003e01080c50042010400780290022049401e951d002a0c040118019000a0074017886700350056149806d06b9004601082b501ce005408581dd0092003c185804d002e0b1ca8e80ab07b6) (q (ReplayFast.packedGroup 2 0x20ec02f8c510b821dfc33d867f0d3202d405b809502921d540064001800200161a3800a8003009c89383730e4600040168007000a005401b8025007d001e00080070059001600080130009000699d8023002600a40228009053a00cc000819700561d9a003c027002600c404582e70076013c01a808e800b) (ReplayFast.packedGroup 1 0x287630016009c000802f007e17cc1b783450006005c00880870e5e007400f87872e7e0bc4011801b001e008413784d90d6a0674256881b1072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34114 : (runProg 6 (evenMask 217) (s34114,get4 s34114 0) p34114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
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
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h94 h96 h100 h102 h104 h110 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34114 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7101,(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4692,(R (R Z7707 u44 44) u94 94),(R u79 Z750 79)⟩,⟨Z2029,(R Z5397 u22 22),Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6563,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z173,Z3866,(R (R Z7206 u82 82) u88 88),Z173⟩,⟨Z987,(R Z4811 u124 124),Z7841,Z987⟩,⟨Z2217,Z5849,Z2217,Z2217⟩,⟨(R u63 Z3024 63),Z6728,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R Z4104 u76 76),(R Z7392 u110 110),Z353⟩,⟨(R u90 Z1317 90),(R (R Z5040 u76 76) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u104 Z2497 104),Z6099,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3237 63),(R Z6831 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4304 u22 22),(R (R Z7542 u88 88) u110 110),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5201 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2663 36),Z6284,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3454,(R Z6957 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R (R Z7123 u44 44) u94 94),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4734 u76 76),Z7733,(R u96 (R u79 Z794 79) 96)⟩,⟨Z2102,(R Z5416 u22 22),Z2102,Z2102⟩,⟨(R Z2884 u40 40),Z6607,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3902,(R Z7236 u82 82),(R u65 Z225 65)⟩,⟨Z1037,(R Z4915 u76 76),Z1037,Z1037⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z5959,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R Z3092 u44 44),(R Z6754 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),Z4144,Z7444,(R Z400 u88 88)⟩,⟨Z1366,Z5069,Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z6140,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6852 u110 110),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4354,(R Z7565 u88 88),(R u15 Z630 15)⟩,⟨Z1808,Z5240,Z1808,Z1808⟩,⟨(R u49 Z2705 49),(R Z6368 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3500,(R Z7004 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7144,(R u1 Z44 1)⟩,⟨Z940,Z4763,(R Z7765 u110 110),Z940⟩,⟨Z2135,Z5491,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6667,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z275,(R Z3985 u22 22),(R (R (R Z7283 u44 44) u82 82) u110 110),Z275⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4940 u22 22) u76 76),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R Z2343 u110 110),(R Z6016 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3162 127),Z6784,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4206,(R (R Z7497 u88 88) u110 110),(R u65 Z452 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5098,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u49 Z2548 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,Z6881,Z3321,Z3321⟩⟩,⟨⟨Z688,Z4456,Z7649,Z688⟩,⟨Z1885,Z5297,Z1885,Z1885⟩,⟨Z2764,(R Z6435 u110 110),Z2764,Z2764⟩,⟨Z3559,(R (R Z7039 u82 82) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R (R Z7174 u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z971,(R Z4784 u22 22),(R Z7793 u110 110),Z971⟩,⟨Z2171,(R Z5703 u124 124),Z2171,Z2171⟩,⟨(R Z2987 u26 26),(R Z6697 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4048,Z7335,(R u15 Z309 15)⟩,⟨(R Z1181 u95 95),(R Z4984 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2372 u38 38),(R Z6059 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3198,(R Z6805 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u90 Z504 90),(R Z4253 u22 22),(R (R Z7521 u88 88) u94 94),(R u90 Z504 90)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5181 u124 124),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2610 49),(R Z6228 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z6913 u82 82) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4636,(R Z7680 u44 44),(R (R Z723 u94 94) u110 110)⟩,⟨(R u102 Z1960 102),(R Z5320 u22 22),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2795 102),(R Z6512 u94 94),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3633,Z7066,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,Z7109,(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4704 u124 124),(R (R Z7718 u44 44) u94 94),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z2064 104),(R (R Z5401 u22 22) u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2850 127),Z6571,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3875,(R (R (R Z7211 u82 82) u88 88) u110 110),(R Z190 u100 100)⟩,⟨Z995,Z4846,(R Z7847 u44 44),Z995⟩,⟨Z2224,Z5863,Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z6738,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z365,(R (R Z4114 u76 76) u124 124),(R Z7401 u88 88),Z365⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5050 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2509 49),Z6107,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),(R Z6836 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,(R Z4312 u22 22),(R (R Z7553 u88 88) u110 110),Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5205 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2667 36),Z6292,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3460,Z6974,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7127 u94 94),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4739 u76 76),Z7740,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,Z5439,Z2108,Z2108⟩,⟨(R u104 Z2891 104),(R Z6615 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3922,(R (R Z7245 u82 82) u94 94),(R u65 Z237 65)⟩,⟨Z1052,(R Z4920 u76 76),Z1052,Z1052⟩,⟨Z2303,Z5967,Z2303,Z2303⟩,⟨(R Z3096 u44 44),(R Z6761 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,Z7452,(R u1 Z414 1)⟩,⟨Z1376,(R Z5073 u22 22),Z1376,Z1376⟩,⟨(R u113 Z2535 113),(R Z6152 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z6859 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4359,Z7596,(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),(R Z5245 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2724,(R (R Z6387 u88 88) u110 110),Z2724,Z2724⟩,⟨Z3510,Z7008,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,Z7151,(R u65 Z65 65)⟩,⟨Z950,(R Z4768 u22 22),(R Z7771 u44 44),Z950⟩,⟨Z2143,Z5505,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R (R Z6675 u44 44) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3990,(R (R Z7287 u82 82) u110 110),(R u102 Z286 102)⟩,⟨Z1129,(R (R Z4947 u22 22) u76 76),Z1129,Z1129⟩,⟨Z2349,Z6031,Z2349,Z2349⟩,⟨(R u127 Z3166 127),Z6790,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z470,Z4236,(R Z7503 u88 88),Z470⟩,⟨Z1447,Z5123,Z1447,Z1447⟩,⟨(R u113 Z2568 113),(R Z6199 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,(R Z6890 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z692,Z4484,(R Z7656 u110 110),Z692⟩,⟨(R Z1896 u38 38),Z5303,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6448,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3575,(R Z7045 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R Z7180 u82 82),(R u65 Z128 65)⟩,⟨Z975,(R Z4792 u22 22),(R (R Z7808 u44 44) u110 110),Z975⟩,⟨Z2178,Z5823,Z2178,Z2178⟩,⟨(R Z2991 u26 26),Z6705,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4060 u22 22) u76 76),(R (R Z7348 u44 44) u94 94),(R u15 Z318 15)⟩,⟨Z1201,(R Z4990 u76 76),Z1201,Z1201⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6068,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R Z6818 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z513 15),(R Z4262 u22 22),(R (R Z7526 u44 44) u88 88),(R u15 Z513 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5185 u124 124),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2624 113),Z6255,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3403,(R Z6928 u110 110),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z732 15),Z4652,(R Z7684 u110 110),(R u15 Z732 15)⟩,⟨(R u102 Z1969 102),(R Z5326 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2801,(R Z6528 u94 94),Z2801,Z2801⟩,⟨Z3641,Z7074,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R Z7114 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4714 u124 124),(R (R (R Z7723 u44 44) u94 94) u110 110),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5407 u22 22),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2860,(R Z6584 u44 44),Z2860,Z2860⟩⟩,⟨⟨Z194,Z3880,(R (R Z7222 u44 44) u82 82),Z194⟩,⟨Z1016,Z4900,Z1016,Z1016⟩,⟨Z2238,(R Z5868 u124 124),Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R Z6744 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4124,Z7413,(R Z377 u40 40)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5054 u76 76) u124 124),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u49 Z2518 49),(R Z6125 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6842,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4324,(R (R (R Z7557 u44 44) u88 88) u110 110),(R Z589 u44 44)⟩,⟨(R u102 Z1755 102),Z5210,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6335 u110 110),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3467,Z6980,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R Z7133 u110 110),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4746 u76 76),(R Z7755 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2113,Z5450,Z2113,Z2113⟩,⟨(R Z2907 u88 88),Z6624,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z247,(R Z3966 u124 124),(R Z7254 u82 82),Z247⟩,⟨Z1064,(R Z4925 u76 76),Z1064,Z1064⟩,⟨Z2318,Z5991,Z2318,Z2318⟩,⟨(R u63 Z3126 63),Z6767,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R Z7463 u44 44),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),(R Z5081 u22 22),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2540 113),Z6161,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z6871,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4366,(R (R Z7639 u94 94) u110 110),(R u79 Z658 79)⟩,⟨Z1817,Z5285,Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6399 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3522,(R Z7022 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3794,(R (R Z7163 u44 44) u110 110),(R Z87 u82 82)⟩,⟨Z961,Z4776,(R Z7783 u110 110),Z961⟩,⟨Z2153,Z5594,Z2153,Z2153⟩,⟨Z2965,(R Z6681 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z291 102),Z4020,Z7299,(R u102 Z291 102)⟩,⟨Z1153,(R (R Z4951 u22 22) u76 76),Z1153,Z1153⟩,⟨Z2355,Z6039,Z2355,Z2355⟩,⟨Z3183,(R Z6796 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z483 u26 26),Z4242,(R Z7509 u88 88),(R Z483 u26 26)⟩,⟨Z1466,Z5167,Z1466,Z1466⟩,⟨(R u113 Z2573 113),(R Z6211 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3355,Z6899,Z3355,Z3355⟩⟩,⟨⟨Z697,Z4500,Z7665,Z697⟩,⟨(R u102 Z1905 102),(R Z5308 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2782 102),(R Z6476 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3593,(R Z7050 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7186 u82 82),Z141⟩,⟨Z979,(R (R Z4797 u22 22) u124 124),(R Z7814 u110 110),Z979⟩,⟨(R Z2185 u110 110),(R Z5833 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3008,Z6713,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z334 79),(R Z4072 u76 76),Z7356,(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),(R (R Z5000 u76 76) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6083 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u94 94),Z6823,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4290 u22 22),(R Z7530 u88 88),(R u15 Z524 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5189,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2635 113),Z6264,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z6947 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),Z4664,(R (R Z7693 u94 94) u110 110),(R u15 Z739 15)⟩,⟨Z1990,(R Z5351 u22 22),Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6540,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,(R Z7085 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z7118 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4724 u124 124),(R (R Z7727 u94 94) u110 110),(R u79 Z786 79)⟩,⟨Z2083,(R Z5412 u22 22),Z2083,Z2083⟩,⟨Z2872,Z6595,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z207 1),Z3885,(R Z7232 u82 82),(R u1 Z207 1)⟩,⟨(R Z1020 u82 82),(R (R Z4905 u22 22) u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5872 u124 124),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3075,(R Z6749 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u104 Z386 104),Z4130,Z7426,(R u104 Z386 104)⟩,⟨Z1349,Z5058,Z1349,Z1349⟩,⟨(R u113 Z2527 113),Z6132,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6847,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4344,(R (R Z7561 u88 88) u110 110),(R u15 Z619 15)⟩,⟨(R u36 Z1771 36),Z5218,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6352 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3493,(R Z6990 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7140 u44 44),(R u1 Z40 1)⟩,⟨(R Z888 u26 26),(R Z4750 u76 76),(R Z7761 u44 44),(R Z888 u26 26)⟩,⟨Z2130,Z5484,Z2130,Z2130⟩,⟨(R u49 Z2926 49),(R Z6656 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3981,(R Z7262 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1074,(R (R Z4935 u76 76) u124 124),Z1074,Z1074⟩,⟨Z2339,Z6007,Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z6776,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4192 u22 22),Z7478,(R u65 Z446 65)⟩,⟨Z1402,(R Z5085 u22 22),Z1402,Z1402⟩,⟨(R u49 Z2544 49),(R Z6171 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6876 u44 44),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z671,Z4444,Z7643,Z671⟩,⟨(R u36 Z1834 36),Z5293,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2745 113),Z6415,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R Z7029 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R Z7168 u110 110),(R u1 Z100 1)⟩,⟨Z966,Z4780,(R Z7788 u44 44),Z966⟩,⟨Z2164,Z5647,Z2164,Z2164⟩,⟨Z2976,(R Z6688 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z300,Z4034,(R (R Z7315 u44 44) u88 88),Z300⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4962 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2364,(R Z6048 u88 88),Z2364,Z2364⟩,⟨Z3194,(R (R Z6801 u44 44) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z492,(R Z4247 u124 124),(R (R (R Z7517 u44 44) u88 88) u94 94),Z492⟩,⟨Z1490,Z5173,Z1490,Z1490⟩,⟨(R u49 Z2595 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,(R Z6905 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R Z719 u110 110),Z4624,Z7676,(R Z719 u110 110)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5312 u124 124),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2791 102),Z6487,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3602,(R Z7057 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,(R (R Z7202 u82 82) u88 88),(R u36 Z159 36)⟩,⟨Z983,Z4806,(R Z7835 u44 44),Z983⟩,⟨Z2203,Z5843,Z2203,Z2203⟩,⟨(R Z3012 u124 124),Z6721,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4095 u76 76),(R Z7365 u44 44),(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),(R Z5036 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6091,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6827,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4300 u22 22),(R Z7537 u88 88),(R u79 Z550 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5193 u22 22),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2652,(R Z6276 u44 44),Z2652,Z2652⟩,⟨Z3437,(R Z6951 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R (R Z7701 u94 94) u110 110),(R u79 Z744 79)⟩,⟨(R u104 Z2006 104),(R (R Z5361 u22 22) u124 124),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),(R Z6552 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3654,(R (R Z7091 u88 88) u110 110),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,Z7106,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4696,(R (R Z7708 u94 94) u110 110),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5398 u22 22),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2846 127),Z6564,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z179,Z3868,(R (R Z7207 u82 82) u88 88),Z179⟩,⟨Z988,Z4812,(R (R Z7843 u44 44) u110 110),Z988⟩,⟨Z2218,Z5853,Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R Z6734 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R Z4106 u76 76),(R Z7394 u110 110),Z354⟩,⟨(R u90 Z1318 90),(R Z5041 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u104 Z2498 104),Z6100,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3238 63),(R Z6833 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4306 u22 22) u124 124),(R Z7544 u88 88),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5202 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2664 36),Z6287,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3455,(R Z6958 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7124 u94 94) u110 110),(R u65 Z28 65)⟩,⟨Z811,(R (R Z4735 u22 22) u76 76),(R Z7736 u44 44),Z811⟩,⟨Z2104,(R (R Z5417 u22 22) u124 124),Z2104,Z2104⟩,⟨(R Z2885 u40 40),Z6608,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3906,(R Z7237 u82 82),(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),(R Z4916 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨Z3093,(R Z6755 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z406,Z4160,Z7445,Z406⟩,⟨Z1367,Z5070,Z1367,Z1367⟩,⟨(R u113 Z2532 113),Z6147,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,Z6853,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4356,(R Z7566 u88 88),(R u15 Z634 15)⟩,⟨Z1809,Z5241,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z6380 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,(R Z7005 u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7147 u44 44),(R u1 Z45 1)⟩,⟨Z941,Z4764,Z7766,Z941⟩,⟨Z2136,(R Z5492 u124 124),Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z6668,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3986 u22 22),(R (R Z7284 u44 44) u82 82),(R u102 Z282 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4944 u22 22) u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2344 u110 110),Z6019,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3163 127),Z6785,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,Z4208,(R Z7498 u88 88),Z455⟩,⟨(R u90 Z1422 90),Z5099,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2549 49),(R Z6184 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3322,Z6882,Z3322,Z3322⟩⟩,⟨⟨Z689,Z4460,Z7651,Z689⟩,⟨(R Z1892 u38 38),Z5298,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6436 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3560,(R Z7041 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R Z7176 u82 82),(R u65 Z118 65)⟩,⟨Z972,(R Z4786 u22 22),Z7795,Z972⟩,⟨Z2172,Z5818,Z2172,Z2172⟩,⟨(R Z2988 u26 26),(R Z6699 u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4052 u76 76),(R Z7338 u44 44),(R u15 Z314 15)⟩,⟨Z1188,(R Z4986 u76 76),Z1188,Z1188⟩,⟨Z2401,Z6063,Z2401,Z2401⟩,⟨Z3199,(R Z6813 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u90 Z505 90),(R Z4254 u22 22),(R Z7522 u88 88),(R u90 Z505 90)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5182,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2621 113),(R Z6231 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z6914 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z4640,(R Z7681 u44 44),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5323 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2796 102),(R (R Z6516 u44 44) u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3635,Z7067,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7110,(R u1 Z12 1)⟩,⟨Z758,Z4708,(R (R Z7719 u94 94) u110 110),Z758⟩,⟨(R u104 Z2065 104),(R Z5402 u22 22),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2852 127),Z6572,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3876,(R (R Z7212 u82 82) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,Z4894,(R Z7848 u44 44),Z1004⟩,⟨Z2229,(R Z5864 u124 124),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6739,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z367,(R (R Z4116 u76 76) u124 124),(R Z7403 u88 88),Z367⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5051 u76 76),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u49 Z2510 49),Z6108,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3245 63),(R Z6837 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z586,Z4318,(R Z7554 u88 88),Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5206 u22 22) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6311,Z2669,Z2669⟩,⟨Z3462,Z6976,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7128,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4743 u76 76),(R Z7743 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,Z5440,Z2109,Z2109⟩,⟨(R u104 Z2897 104),(R Z6616 u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3950,(R (R Z7246 u82 82) u94 94),(R u65 Z238 65)⟩,⟨Z1053,(R (R Z4921 u22 22) u76 76),Z1053,Z1053⟩,⟨Z2304,Z5968,Z2304,Z2304⟩,⟨(R Z3097 u44 44),(R Z6762 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,Z7453,(R u1 Z415 1)⟩,⟨Z1382,(R Z5075 u22 22),Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R Z6155 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z6860,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4360,Z7622,(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),Z5254,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z6388 u88 88) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,Z7010,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R Z7158 u44 44),(R u65 Z66 65)⟩,⟨Z951,Z4769,(R Z7772 u110 110),Z951⟩,⟨Z2144,(R Z5506 u124 124),Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R (R Z6676 u44 44) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z287,Z3992,(R Z7290 u82 82),Z287⟩,⟨Z1130,(R (R Z4948 u22 22) u76 76),Z1130,Z1130⟩,⟨Z2351,Z6032,Z2351,Z2351⟩,⟨Z3175,(R Z6793 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z472,Z4238,(R Z7504 u88 88),Z472⟩,⟨Z1452,(R Z5125 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2569 113),(R Z6200 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨Z693,Z4488,Z7657,Z693⟩,⟨Z1897,(R Z5305 u124 124),Z1897,Z1897⟩,⟨(R (R Z2778 u22 22) u38 38),Z6455,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3578,(R Z7047 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R (R Z7183 u44 44) u82 82),(R u65 Z129 65)⟩,⟨Z976,(R Z4794 u22 22),(R Z7810 u44 44),Z976⟩,⟨Z2182,Z5824,Z2182,Z2182⟩,⟨Z2997,Z6707,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),(R Z4062 u76 76),(R (R Z7349 u94 94) u110 110),(R u15 Z320 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4995 u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6071,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,Z6819,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z517 15),(R Z4264 u22 22),(R (R Z7527 u88 88) u110 110),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6256,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,Z6929,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z734 15),Z4656,Z7687,(R u15 Z734 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5348 u22 22),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2806,Z6535,Z2806,Z2806⟩,⟨Z3642,Z7081,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,Z7115,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4716 u124 124),(R (R Z7724 u44 44) u94 94),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5408 u22 22),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2863,(R Z6587 u110 110),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R (R Z7227 u82 82) u94 94),(R u1 Z200 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4901 u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2240,(R Z5869 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3063 127),Z6745,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4126 u22 22),Z7415,(R Z378 u40 40)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5055 u76 76),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u49 Z2524 49),(R Z6127 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),(R Z6843 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4338,(R (R Z7558 u44 44) u88 88),(R Z590 u44 44)⟩,⟨(R Z1762 u100 100),Z5215,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2695 u124 124),(R Z6336 u110 110),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3488,Z6981,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,Z7134,(R u1 Z37 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4747 u76 76),Z7758,(R (R Z885 u22 22) u26 26)⟩,⟨Z2115,Z5451,Z2115,Z2115⟩,⟨Z2912,Z6627,Z2912,Z2912⟩⟩,⟨⟨Z249,(R Z3974 u76 76),(R Z7255 u82 82),Z249⟩,⟨Z1070,(R Z4930 u76 76),Z1070,Z1070⟩,⟨Z2319,Z5995,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6768 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4189 u22 22),Z7465,(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),(R Z5082 u22 22),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2541,Z6163,Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z6873,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4368,(R Z7640 u94 94),(R u79 Z659 79)⟩,⟨(R u36 Z1821 36),Z5287,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),(R Z6400 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,(R Z7023 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3797,(R Z7165 u44 44),Z88⟩,⟨Z963,Z4777,Z7784,Z963⟩,⟨Z2154,(R Z5596 u124 124),Z2154,Z2154⟩,⟨Z2966,(R Z6683 u44 44),Z2966,Z2966⟩⟩,⟨⟨(R u102 Z292 102),Z4024,(R Z7308 u88 88),(R u102 Z292 102)⟩,⟨Z1154,(R Z4953 u76 76),Z1154,Z1154⟩,⟨Z2358,Z6040,Z2358,Z2358⟩,⟨Z3185,(R Z6797 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R Z484 u26 26),Z4243,(R Z7510 u88 88),(R Z484 u26 26)⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨(R u113 Z2575 113),(R Z6212 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z6900,Z3357,Z3357⟩⟩,⟨⟨Z702,Z4504,Z7666,Z702⟩,⟨(R u102 Z1906 102),Z5309,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2783,(R Z6477 u110 110),Z2783,Z2783⟩,⟨Z3595,(R Z7051 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z146,Z3848,(R (R Z7188 u82 82) u88 88),Z146⟩,⟨Z980,(R Z4798 u22 22),Z7816,Z980⟩,⟨(R Z2187 u110 110),Z5834,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u90 Z3009 90),(R Z6717 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4076 u76 76),(R Z7358 u110 110),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),(R Z5029 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6084 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6824 u44 44),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4292 u22 22),(R (R Z7534 u44 44) u88 88),(R u15 Z525 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z5190 u124 124),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2636 113),Z6271,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z6948 u88 88) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z4668 u124 124),(R Z7694 u94 94),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),(R Z5358 u22 22),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,(R Z7086 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R Z7119 u94 94),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4728,(R (R Z7728 u94 94) u110 110),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2084,(R (R Z5413 u22 22) u124 124),Z2084,Z2084⟩,⟨(R Z2880 u40 40),Z6596,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3886,(R (R Z7233 u44 44) u82 82),(R u1 Z211 1)⟩,⟨(R Z1021 u88 88),(R Z4906 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5934 u44 44),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3082,(R (R Z6750 u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u104 Z392 104),Z4131,(R Z7429 u44 44),(R u104 Z392 104)⟩,⟨Z1362,Z5060,Z1362,Z1362⟩,⟨(R u113 Z2528 113),Z6135,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),Z6848,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4346,(R (R Z7562 u88 88) u110 110),(R u15 Z620 15)⟩,⟨Z1783,Z5219,Z1783,Z1783⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6363 u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3495,Z6992,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7141 u110 110),(R u1 Z41 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4751,(R Z7762 u44 44),(R (R Z889 u22 22) u26 26)⟩,⟨Z2131,(R Z5486 u124 124),Z2131,Z2131⟩,⟨(R u49 Z2929 49),(R Z6659 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3982,(R (R Z7267 u44 44) u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1075,(R Z4936 u76 76),Z1075,Z1075⟩,⟨Z2340,(R Z6011 u44 44),Z2340,Z2340⟩,⟨(R u127 Z3152 127),Z6777,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R Z7480 u44 44),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z5086 u22 22) u124 124),Z1403,Z1403⟩,⟨(R u49 Z2545 49),(R Z6172 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z6877 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z677,Z4448,Z7646,Z677⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5294,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2750,Z6416,Z2750,Z2750⟩,⟨Z3547,(R Z7030 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R Z7169 u110 110),(R u1 Z104 1)⟩,⟨Z967,Z4781,(R Z7789 u44 44),Z967⟩,⟨Z2165,Z5649,Z2165,Z2165⟩,⟨Z2977,(R Z6691 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z302 15),Z4036,(R (R Z7316 u88 88) u110 110),(R u15 Z302 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4963 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2367,Z6051,Z2367,Z2367⟩,⟨Z3195,(R (R Z6802 u88 88) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z495 90),(R Z4248 u124 124),(R (R (R Z7518 u88 88) u94 94) u110 110),(R u90 Z495 90)⟩,⟨Z1491,Z5174,Z1491,Z1491⟩,⟨(R u49 Z2596 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z6908 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4628,Z7677,(R (R Z720 u94 94) u110 110)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5314 u22 22),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2792,(R Z6495 u94 94),Z2792,Z2792⟩,⟨Z3613,Z7058,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3860,(R (R Z7203 u82 82) u88 88),(R u36 Z160 36)⟩,⟨Z984,Z4807,(R Z7836 u44 44),Z984⟩,⟨Z2204,(R Z5845 u124 124),Z2204,Z2204⟩,⟨Z3018,Z6722,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R Z4096 u76 76),Z7374,(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),(R Z5037 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2477 u44 44),Z6092,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),Z6828,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4301 u22 22),(R Z7538 u88 88),(R u79 Z551 79)⟩,⟨Z1659,(R Z5195 u22 22),Z1659,Z1659⟩,⟨(R u36 Z2653 36),(R Z6279 u110 110),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3439,(R (R Z6954 u44 44) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z746 79),Z4680,(R Z7702 u94 94),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),(R Z5393 u22 22),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2834 127),(R Z6555 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3656,(R Z7092 u88 88),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R Z7107 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z4700,(R Z7709 u94 94),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5399 u22 22),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2847 127),Z6567,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3873,(R (R Z7209 u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z989,Z4834,(R (R Z7844 u44 44) u110 110),Z989⟩,⟨Z2219,Z5856,Z2219,Z2219⟩,⟨(R u63 Z3031 63),Z6736,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z356,(R Z4108 u76 76),Z7395,Z356⟩,⟨(R u90 Z1324 90),(R Z5047 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2499,(R Z6103 u82 82),Z2499,Z2499⟩,⟨(R u63 Z3239 63),(R (R Z6834 u44 44) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z567,(R (R Z4308 u22 22) u124 124),(R Z7545 u88 88),Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5203 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,Z6288,Z2665,Z2665⟩,⟨Z3456,(R Z6971 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7125 u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4736 u76 76),(R Z7737 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2105,Z5435,Z2105,Z2105⟩,⟨Z2886,(R Z6611 u44 44),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z227 65),Z3907,(R (R (R Z7243 u44 44) u82 82) u94 94),(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),(R Z4917 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2300,(R Z5963 u82 82),Z2300,Z2300⟩,⟨(R Z3094 u44 44),(R (R Z6759 u44 44) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4164,(R Z7448 u44 44),(R u1 Z408 1)⟩,⟨Z1369,(R Z5071 u124 124),Z1369,Z1369⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z6855,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4357,(R Z7573 u44 44),(R u79 Z645 79)⟩,⟨Z1810,Z5243,Z1810,Z1810⟩,⟨(R u49 Z2707 49),(R (R Z6384 u44 44) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3503,Z7006,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R Z7148 u110 110),(R u65 Z62 65)⟩,⟨Z948,Z4765,Z7767,Z948⟩,⟨Z2141,Z5503,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6671,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z3987 u22 22),(R (R Z7285 u44 44) u82 82),(R u102 Z283 102)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4945 u22 22) u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2345 u110 110),Z6023,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3164 127),(R Z6788 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4232,(R Z7499 u88 88),Z459⟩,⟨(R u96 Z1425 96),(R Z5100 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2550 49),(R Z6195 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3323,(R Z6887 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z690,(R Z4464 u124 124),Z7652,Z690⟩,⟨(R Z1893 u38 38),Z5300,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2775 u22 22),Z6439,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3561,(R (R Z7042 u82 82) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R (R Z7177 u82 82) u94 94),(R u65 Z126 65)⟩,⟨Z973,(R Z4787 u22 22),(R Z7803 u44 44),Z973⟩,⟨Z2176,Z5819,Z2176,Z2176⟩,⟨(R Z2989 u26 26),(R Z6700 u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4056 u76 76),(R Z7339 u110 110),(R u15 Z315 15)⟩,⟨Z1189,(R Z4988 u76 76),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6064,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R Z6814 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R Z507 u76 76),(R Z4255 u22 22),(R Z7523 u88 88),(R Z507 u76 76)⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨(R u113 Z2622 113),(R Z6232 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z6915 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R Z4644 u124 124),(R Z7682 u110 110),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5324 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2798 102),(R (R Z6519 u94 94) u110 110),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3637,Z7070,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,Z7112,(R u1 Z15 1)⟩,⟨(R u15 Z759 15),Z4710,(R Z7720 u94 94),(R u15 Z759 15)⟩,⟨(R u104 Z2066 104),(R Z5404 u22 22),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2855,Z6579,Z2855,Z2855⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3878,(R (R Z7213 u82 82) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1005,Z4897,(R Z7849 u110 110),Z1005⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨(R u127 Z3057 127),Z6742,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z374,(R Z4120 u76 76),(R (R Z7406 u44 44) u88 88),Z374⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5052 u76 76) u124 124),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u49 Z2511 49),Z6112,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R Z6838 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4320,(R Z7555 u88 88),(R Z587 u44 44)⟩,⟨Z1712,(R Z5207 u22 22),Z1712,Z1712⟩,⟨Z2680,Z6312,Z2680,Z2680⟩,⟨Z3463,(R Z6977 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7131,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4744 u76 76),(R Z7744 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2110,(R Z5441 u124 124),Z2110,Z2110⟩,⟨(R u104 Z2899 104),Z6619,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3954,(R Z7248 u82 82),(R u65 Z239 65)⟩,⟨Z1057,(R Z4922 u76 76),Z1057,Z1057⟩,⟨Z2312,Z5983,Z2312,Z2312⟩,⟨Z3124,(R Z6763 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),Z4180,Z7458,(R u1 Z426 1)⟩,⟨(R Z1388 u95 95),(R Z5076 u22 22),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2538 113),(R Z6156 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z6869 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4362 u124 124),(R Z7629 u110 110),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),Z5255,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6395 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3519,(R Z7012 u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7159 u110 110),(R u65 Z68 65)⟩,⟨Z952,Z4771,Z7773,Z952⟩,⟨Z2145,Z5507,Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R Z6679 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4000,(R Z7291 u82 82),(R u102 Z288 102)⟩,⟨Z1145,(R (R Z4949 u22 22) u76 76),Z1145,Z1145⟩,⟨Z2352,(R Z6035 u82 82),Z2352,Z2352⟩,⟨Z3177,(R Z6794 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z480 u26 26),Z4240,(R (R Z7507 u44 44) u88 88),(R Z480 u26 26)⟩,⟨Z1454,Z5165,Z1454,Z1454⟩,⟨(R u113 Z2570 113),(R Z6203 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,(R Z6896 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z694,Z4492,(R Z7662 u44 44),Z694⟩,⟨(R u102 Z1899 102),Z5306,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6459,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3579,(R (R Z7048 u44 44) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R (R Z7184 u82 82) u110 110),(R u65 Z130 65)⟩,⟨Z977,(R Z4795 u22 22),(R Z7811 u44 44),Z977⟩,⟨(R Z2183 u110 110),Z5828,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u90 Z2998 90),Z6711,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4063 u76 76),(R Z7350 u94 94),(R u79 Z328 79)⟩,⟨(R Z1205 u22 22),(R Z4998 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6079,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z6820,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z518 15),(R Z4266 u22 22),(R Z7528 u88 88),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5187,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6259,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,(R Z6932 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z735 15),Z4657,(R Z7688 u94 94),(R u15 Z735 15)⟩,⟨Z1977,(R Z5349 u22 22),Z1977,Z1977⟩,⟨(R u63 Z2808 63),Z6536,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,(R Z7083 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,Z7116,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4718,(R (R Z7725 u44 44) u94 94),(R u15 Z765 15)⟩,⟨(R u104 Z2076 104),(R Z5409 u22 22),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2866,(R Z6588 u110 110),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R Z7229 u82 82),(R u1 Z201 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4902,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2241,Z5870,Z2241,Z2241⟩,⟨(R Z3068 u124 124),Z6747,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4128 u22 22),Z7417,(R Z379 u40 40)⟩,⟨Z1341,(R (R Z5056 u76 76) u124 124),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z6128 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R Z6844 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4340,(R (R Z7559 u44 44) u88 88),(R Z591 u44 44)⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨(R Z2696 u100 100),Z6347,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3489,(R (R Z6987 u44 44) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,Z7136,(R u1 Z38 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4748 u76 76),(R (R Z7759 u44 44) u110 110),(R (R Z886 u22 22) u26 26)⟩,⟨Z2116,(R Z5452 u124 124),Z2116,Z2116⟩,⟨(R u49 Z2920 49),Z6628,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z258,(R Z3976 u76 76),(R Z7256 u82 82),Z258⟩,⟨Z1071,(R Z4933 u76 76),Z1071,Z1071⟩,⟨Z2321,Z5999,Z2321,Z2321⟩,⟨(R u63 Z3128 63),(R Z6774 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4190 u22 22),Z7466,(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),(R Z5083 u22 22),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2542 49),Z6164,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z6874 u44 44) u110 110),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4424,(R Z7641 u94 94),(R u79 Z660 79)⟩,⟨(R u36 Z1822 36),Z5288,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),Z6411,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R (R Z7027 u44 44) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3808,(R Z7166 u44 44),(R u1 Z91 1)⟩,⟨Z964,Z4778,Z7786,Z964⟩,⟨Z2155,Z5628,Z2155,Z2155⟩,⟨Z2968,(R Z6684 u44 44),Z2968,Z2968⟩⟩,⟨⟨(R u102 Z293 102),Z4028,(R (R Z7309 u88 88) u94 94),(R u102 Z293 102)⟩,⟨Z1167,(R Z4954 u76 76),Z1167,Z1167⟩,⟨Z2360,Z6043,Z2360,Z2360⟩,⟨Z3186,(R Z6798 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R Z485 u26 26),Z4244,(R Z7511 u88 88),(R Z485 u26 26)⟩,⟨Z1471,(R Z5170 u124 124),Z1471,Z1471⟩,⟨(R Z2593 u82 82),(R (R Z6215 u44 44) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,(R Z6901 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z708,(R Z4508 u124 124),(R Z7673 u44 44),Z708⟩,⟨Z1923,(R Z5310 u124 124),Z1923,Z1923⟩,⟨(R u102 Z2787 102),(R Z6479 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,(R Z7052 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z152,Z3849,(R Z7194 u82 82),Z152⟩,⟨Z981,Z4800,(R (R Z7833 u44 44) u110 110),Z981⟩,⟨(R Z2188 u110 110),Z5836,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u90 Z3010 90),Z6719,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4092 u76 76),Z7359,(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R Z5032 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2454,(R Z6087 u110 110),Z2454,Z2454⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6825 u110 110),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4296 u22 22),(R (R Z7535 u88 88) u110 110),(R u15 Z530 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5191,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2645,Z6272,Z2645,Z2645⟩,⟨Z3432,(R Z6949 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),Z4672,(R Z7696 u94 94),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),(R Z5359 u22 22),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z6548,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3651,(R Z7087 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7120 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4732 u124 124),(R Z7730 u94 94),(R u79 Z788 79)⟩,⟨Z2095,(R Z5414 u22 22),Z2095,Z2095⟩,⟨(R Z2882 u40 40),Z6599,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3894,(R (R Z7234 u82 82) u110 110),(R u1 Z213 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4908 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5955,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3084,(R Z6752 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u104 Z394 104),Z4132,(R Z7436 u94 94),(R u104 Z394 104)⟩,⟨Z1363,Z5066,Z1363,Z1363⟩,⟨(R u113 Z2529 113),Z6136,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6850,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R (R Z7563 u88 88) u110 110),(R u15 Z621 15)⟩,⟨Z1785,(R Z5220 u124 124),Z1785,Z1785⟩,⟨Z2700,(R Z6364 u88 88),Z2700,Z2700⟩,⟨Z3496,(R Z6996 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7142,(R u1 Z42 1)⟩,⟨Z917,(R Z4752 u22 22),(R Z7763 u110 110),Z917⟩,⟨Z2133,Z5488,Z2133,Z2133⟩,⟨(R u49 Z2932 49),(R Z6660 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3983,(R Z7269 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1112,(R (R Z4937 u22 22) u76 76),Z1112,Z1112⟩,⟨Z2341,(R Z6012 u44 44),Z2341,Z2341⟩,⟨(R u127 Z3153 127),(R Z6779 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4196,(R Z7485 u110 110),(R u65 Z449 65)⟩,⟨Z1404,(R Z5087 u22 22),Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R Z6176 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z6878 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z680,Z4452,(R Z7647 u44 44),Z680⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5295,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2753,Z6420,Z2753,Z2753⟩,⟨Z3553,(R Z7032 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,Z7171,(R u65 Z115 65)⟩,⟨Z969,(R Z4782 u124 124),(R Z7790 u44 44),Z969⟩,⟨Z2166,(R Z5652 u124 124),Z2166,Z2166⟩,⟨Z2979,(R Z6695 u110 110),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z305 15),Z4040,(R Z7317 u88 88),(R u15 Z305 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4964 u76 76) u124 124),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2369 u38 38),Z6052,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,(R Z6803 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z502 90),Z4250,(R (R Z7519 u88 88) u94 94),(R u90 Z502 90)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5177,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2597 49),(R Z6223 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z6911 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4632,(R (R Z7678 u44 44) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u102 Z1956 102),(R Z5315 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2793 102),(R Z6496 u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3620,Z7062,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3861,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u36 Z161 36)⟩,⟨Z985,Z4809,(R Z7837 u110 110),Z985⟩,⟨(R Z2212 u44 44),Z5846,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3019 63),(R Z6726 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4098 u76 76),Z7387,(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R Z5038 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2478 u40 40),Z6095,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6829 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4302 u22 22),(R Z7540 u88 88),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5196 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2655 36),(R Z6280 u110 110),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3451,(R (R Z6955 u88 88) u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),Z4684,(R Z7703 u94 94),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),(R Z5394 u22 22),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2837 127),(R Z6556 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,(R Z7093 u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,Z7108,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4701 u124 124),(R Z7710 u94 94),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5400 u22 22),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2849 127),Z6568,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3874,(R (R (R Z7210 u44 44) u82 82) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z990,Z4835,(R (R Z7845 u44 44) u110 110),Z990⟩,⟨Z2223,Z5861,Z2223,Z2223⟩,⟨(R u63 Z3036 63),(R Z6737 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z359,(R Z4112 u76 76),(R (R Z7400 u88 88) u94 94),Z359⟩,⟨(R u90 Z1330 90),(R (R Z5049 u76 76) u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2503 u110 110),(R Z6104 u82 82),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3241 63),(R (R Z6835 u94 94) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z568,(R Z4310 u22 22),(R (R Z7552 u44 44) u88 88),Z568⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5204 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2666 36),Z6291,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3458,Z6973,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7126 u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4738 u76 76),Z7738,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,Z5436,Z2107,Z2107⟩,⟨(R u104 Z2888 104),(R Z6612 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3914,(R (R (R Z7244 u82 82) u94 94) u110 110),(R u65 Z232 65)⟩,⟨Z1051,(R (R Z4919 u76 76) u124 124),Z1051,Z1051⟩,⟨Z2301,(R Z5964 u82 82),Z2301,Z2301⟩,⟨(R Z3095 u44 44),(R (R Z6760 u82 82) u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,Z7450,(R u1 Z411 1)⟩,⟨Z1375,Z5072,Z1375,Z1375⟩,⟨(R u113 Z2534 113),(R Z6151 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6858 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4358,(R Z7592 u44 44),(R u79 Z646 79)⟩,⟨Z1811,Z5244,Z1811,Z1811⟩,⟨(R u49 Z2719 49),(R (R Z6385 u88 88) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,Z7007,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7150,(R u65 Z63 65)⟩,⟨Z949,Z4767,Z7768,Z949⟩,⟨Z2142,(R Z5504 u124 124),Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6672,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z284,(R Z3988 u22 22),(R (R Z7286 u44 44) u82 82),Z284⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z4946 u22 22) u76 76),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2347,Z6027,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6789 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z460,Z4234,(R Z7502 u88 88),Z460⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5121,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R u49 Z2551 49),(R Z6196 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,Z6889,Z3324,Z3324⟩⟩,⟨⟨Z691,Z4468,(R Z7655 u44 44),Z691⟩,⟨(R Z1894 u38 38),(R Z5301 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6444,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,(R Z7044 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7178 u82 82),(R u65 Z127 65)⟩,⟨Z974,(R Z4791 u22 22),(R Z7804 u110 110),Z974⟩,⟨Z2177,Z5820,Z2177,Z2177⟩,⟨(R Z2990 u26 26),Z6703,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4058 u22 22) u76 76),Z7340,(R u15 Z317 15)⟩,⟨Z1192,(R (R Z4989 u76 76) u124 124),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,Z6815,Z3201,Z3201⟩⟩,⟨⟨Z512,(R Z4256 u22 22),(R Z7525 u88 88),Z512⟩,⟨(R (R Z1524 u22 22) u32 32),Z5184,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u113 Z2623 113),Z6244,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,Z6920,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),Z4648,(R Z7683 u110 110),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5325 u22 22) u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2799 102),(R Z6527 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3639,(R Z7071 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z7113 u44 44),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4712,(R Z7722 u94 94),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5405 u22 22),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2859,(R Z6583 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3879,(R (R Z7214 u82 82) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,Z4898,(R Z7850 u110 110),Z1006⟩,⟨Z2237,Z5867,Z2237,Z2237⟩,⟨(R u127 Z3061 127),(R Z6743 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4122,(R (R Z7407 u88 88) u110 110),(R Z375 u40 40)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5053 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2514 49),(R Z6116 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6840,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4322,(R Z7556 u88 88),(R Z588 u44 44)⟩,⟨(R Z1737 u38 38),Z5209,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2686,(R Z6332 u44 44),Z2686,Z2686⟩,⟨Z3465,(R Z6978 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3742,(R Z7132 u44 44),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4745 u76 76),(R Z7754 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2112,Z5442,Z2112,Z2112⟩,⟨(R u104 Z2902 104),Z6623,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z244,Z3962,(R (R Z7252 u44 44) u82 82),Z244⟩,⟨Z1063,(R Z4924 u76 76),Z1063,Z1063⟩,⟨Z2315,(R Z5987 u94 94),Z2315,Z2315⟩,⟨(R u63 Z3125 63),(R Z6765 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z429,(R Z4184 u124 124),Z7462,Z429⟩,⟨(R Z1389 u95 95),(R Z5080 u22 22),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2539 113),Z6159,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3272 63),(R Z6870 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4364 u124 124),(R (R Z7638 u44 44) u94 94),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),(R Z5256 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),(R Z6396 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,Z7014,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z7162,(R u65 Z70 65)⟩,⟨Z960,Z4772,(R Z7782 u44 44),Z960⟩,⟨Z2146,(R Z5508 u124 124),Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z6680 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4004,(R Z7292 u82 82),(R u102 Z289 102)⟩,⟨Z1151,(R (R (R Z4950 u22 22) u76 76) u124 124),Z1151,Z1151⟩,⟨Z2354,(R Z6036 u82 82),Z2354,Z2354⟩,⟨Z3182,(R (R Z6795 u88 88) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z482 u26 26),Z4241,(R (R Z7508 u88 88) u110 110),(R Z482 u26 26)⟩,⟨Z1456,Z5166,Z1456,Z1456⟩,⟨(R u113 Z2572 113),(R Z6204 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R Z6897 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z695,Z4496,(R Z7663 u110 110),Z695⟩,⟨(R u102 Z1901 102),Z5307,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2781,Z6463,Z2781,Z2781⟩,⟨Z3589,(R (R Z7049 u82 82) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3845,(R Z7185 u82 82),Z139⟩,⟨Z978,(R Z4796 u22 22),(R Z7812 u110 110),Z978⟩,⟨(R Z2184 u110 110),Z5831,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u90 Z3001 90),Z6712,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4064 u76 76),(R Z7351 u94 94),(R u79 Z331 79)⟩,⟨Z1235,(R Z4999 u76 76),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6080,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u110 110),Z6821,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4288 u22 22),(R Z7529 u88 88),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5188 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6263,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z737 15),Z4660,(R (R Z7692 u44 44) u94 94),(R u15 Z737 15)⟩,⟨Z1989,(R (R Z5350 u22 22) u124 124),Z1989,Z1989⟩,⟨(R u63 Z2811 63),Z6539,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,(R (R Z7084 u88 88) u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,Z7117,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4720,(R (R Z7726 u44 44) u94 94),(R u15 Z767 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5411 u22 22),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2870,Z6591,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R Z7230 u82 82),(R u1 Z206 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4904 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2269,(R Z5871 u124 124),Z2269,Z2269⟩,⟨Z3073,(R Z6748 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u104 Z383 104),Z4129,Z7422,(R u104 Z383 104)⟩,⟨Z1343,(R Z5057 u22 22),Z1343,Z1343⟩,⟨(R u113 Z2526 113),Z6131,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6845,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4342,(R (R Z7560 u44 44) u88 88),Z618⟩,⟨(R u36 Z1770 36),Z5217,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6348,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3491,(R Z6989 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7139,(R u1 Z39 1)⟩,⟨(R Z887 u22 22),(R (R Z4749 u76 76) u124 124),(R Z7760 u44 44),(R Z887 u22 22)⟩,⟨Z2121,Z5481,Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6655 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3980,(R (R Z7260 u44 44) u82 82),(R Z269 u38 38)⟩,⟨Z1072,(R Z4934 u76 76),Z1072,Z1072⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z6775 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4191 u22 22),Z7467,(R u65 Z441 65)⟩,⟨Z1394,(R Z5084 u22 22),Z1394,Z1394⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6875 u44 44),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z669,Z4440,(R Z7642 u94 94),Z669⟩,⟨(R u36 Z1828 36),(R Z5290 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2744 113),Z6412,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,(R Z7028 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R Z7167 u110 110),(R u1 Z92 1)⟩,⟨Z965,Z4779,(R (R Z7787 u44 44) u110 110),Z965⟩,⟨Z2156,Z5643,Z2156,Z2156⟩,⟨Z2971,(R Z6687 u44 44),Z2971,Z2971⟩⟩,⟨⟨Z294,Z4032,(R Z7310 u88 88),Z294⟩,⟨Z1168,(R Z4959 u76 76),Z1168,Z1168⟩,⟨Z2361,(R Z6047 u88 88),Z2361,Z2361⟩,⟨Z3189,(R Z6800 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z491 90),(R Z4245 u124 124),(R (R Z7512 u88 88) u94 94),(R u90 Z491 90)⟩,⟨Z1473,Z5171,Z1473,Z1473⟩,⟨Z2594,(R (R Z6216 u44 44) u82 82),Z2594,Z2594⟩,⟨Z3375,(R (R Z6903 u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z718 u94 94),Z4512,(R Z7674 u110 110),(R Z718 u94 94)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5311,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2789 102),Z6483,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3601,Z7056,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7199 u82 82),Z158⟩,⟨Z982,Z4801,(R Z7834 u44 44),Z982⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨(R u90 Z3011 90),(R Z6720 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4093 u76 76),Z7361,(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),(R (R Z5034 u76 76) u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6088 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6826,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4298 u22 22),(R Z7536 u88 88),(R u15 Z531 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5192 u124 124),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨Z2647,(R Z6275 u44 44),Z2647,Z2647⟩,⟨Z3434,(R Z6950 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),Z4676,(R (R Z7700 u44 44) u94 94),(R u79 Z743 79)⟩,⟨(R u104 Z2004 104),(R Z5360 u22 22),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2824 63),(R Z6551 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3652,(R (R Z7090 u44 44) u88 88),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7122 u94 94),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4733 u76 76),(R Z7731 u94 94),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2096,(R (R Z5415 u22 22) u124 124),Z2096,Z2096⟩,⟨(R Z2883 u40 40),Z6600,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3898 u76 76),(R Z7235 u82 82),(R u65 Z221 65)⟩,⟨Z1023,(R Z4914 u76 76),Z1023,Z1023⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5956,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3086,(R (R Z6753 u82 82) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u104 Z397 104),Z4140,(R (R Z7439 u44 44) u94 94),(R u104 Z397 104)⟩,⟨Z1364,Z5068,Z1364,Z1364⟩,⟨(R u113 Z2530 113),Z6139,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z6851 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4352,(R Z7564 u88 88),(R u15 Z622 15)⟩,⟨Z1791,Z5221,Z1791,Z1791⟩,⟨(R u49 Z2701 49),(R Z6367 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,Z6998,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,Z7143,(R u1 Z43 1)⟩,⟨Z922,Z4753,(R Z7764 u110 110),Z922⟩,⟨Z2134,Z5490,Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z6663,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3984,(R (R Z7278 u44 44) u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z4939 u22 22) u76 76),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2342 u110 110),(R Z6015 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3154 127),Z6783,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4204,(R Z7491 u88 88),(R u65 Z450 65)⟩,⟨Z1414,Z5089,Z1414,Z1414⟩,⟨(R u49 Z2547 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R Z6880 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z686,Z4454,(R Z7648 u110 110),Z686⟩,⟨Z1871,(R Z5296 u124 124),Z1871,Z1871⟩,⟨Z2755,(R Z6431 u44 44),Z2755,Z2755⟩,⟨Z3557,(R Z7037 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,Z7172,(R u65 Z116 65)⟩,⟨Z970,Z4783,(R Z7791 u110 110),Z970⟩,⟨Z2170,Z5683,Z2170,Z2170⟩,⟨Z2986,(R Z6696 u110 110),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z308 15),(R Z4044 u124 124),(R Z7332 u94 94),(R u15 Z308 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4965 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2370 u38 38),Z6055,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,(R Z6804 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z503,Z4252,(R (R Z7520 u88 88) u94 94),Z503⟩,⟨(R (R Z1495 u94 94) u95 95),Z5178,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2598 49),(R Z6227 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R (R Z6912 u44 44) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4634,(R Z7679 u44 44),(R (R Z722 u94 94) u110 110)⟩,⟨(R u102 Z1957 102),(R Z5319 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2794,(R Z6503 u94 94),Z2794,Z2794⟩,⟨Z3632,(R Z7064 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z162,Z3863,(R (R Z7205 u82 82) u88 88),Z162⟩,⟨Z986,Z4810,(R Z7839 u110 110),Z986⟩,⟨(R Z2214 u44 44),(R Z5848 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6727 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z349,(R Z4100 u76 76),(R Z7389 u44 44),Z349⟩,⟨Z1287,(R Z5039 u76 76),Z1287,Z1287⟩,⟨(R (R Z2479 u40 40) u44 44),Z6096,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),(R Z6830 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4303 u22 22),(R (R Z7541 u44 44) u88 88),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5200 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z6283,Z2658,Z2658⟩,⟨Z3452,(R Z6956 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),(R Z4688 u124 124),(R Z7704 u94 94),(R u79 Z748 79)⟩,⟨Z2015,(R (R Z5395 u22 22) u124 124),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6559,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3663,(R Z7094 u88 88),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34114 ok34114)
