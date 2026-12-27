import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 11408850980) (lf 57349)) (node (lf 417827) (lf 1008913531800387648) (lf 8707854105766852788298) (lf 417827)) (node (lf 50033081294923) (lf 8855337974269622157364) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720617126) (lf 1004418177570586674) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731907717) (lf 3375457) (lf 11140530214) (lf 9731907717)) (node (lf 1974465) (lf 8855139796094808195088) (lf 1974465) (lf 1974465)) (node (lf 1071978770998018190) (lf 7600959383852160712768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 864780748316999696) (lf 118759201898546) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 8264925057125391384604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272279) (lf 8855419053356566134862) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445145505848) (lf 765686707202113544) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164982626875817996) (lf 878301994975412276) (lf 118759872987196) (lf 10478164982626875817996)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 105015306240036) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 8117333081340843999244) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204359) (lf 3547567) (lf 118753161838628) (lf 1204359)) (node (lf 8486322024707295297670) (lf 112163272949836) (lf 16375513192) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 1008905279020630068) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 122609640030264) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3309929) (lf 8707664936990316838954) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 7600869285471334072336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 981902380672499858) (lf 981890277923520576) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 14967046232) (lf 16443662515) (lf 16443662515))) (node (node (lf 1482899) (lf 1116999919636250640) (lf 891820483057057848) (lf 1482899)) (node (lf 1548349) (lf 7379517370382741323804) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 9150666047623862812768) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 9002857859474782650376) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615939724) (lf 1080962877555081268) (lf 108864805060676) (lf 8117414157133615939724)) (node (lf 1026932878649893058) (lf 9150449847353957941294) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942181) (lf 115461539381284) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 103363488743436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 990899676335603748) (lf 9463472261)) (node (lf 4093992973) (lf 1117005970372755534) (lf 4093992973) (lf 4093992973)) (node (lf 59929625468941) (lf 8855301946572114755638) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194661) (lf 1004418178241675324) (lf 7584194661) (lf 7584194661))) (node (node (lf 112709673787525) (lf 3424633) (lf 8707746001783609655338) (lf 112709673787525)) (node (lf 134702859460787) (lf 7527136352371890192400) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106587207) (lf 927851480038883400) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 1004423677276291154) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 852024) (lf 12282159239)) (node (lf 499741) (lf 7896107269240841109532) (lf 499741) (lf 499741)) (node (lf 51133398294605) (lf 1004413776705437704) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020074998952721350716) (lf 120955406614536) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1564833) (lf 1080963977066709046) (lf 9002956971651933814852) (lf 1564833)) (node (lf 118210990497927) (lf 9150566940944269787182) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 11140849702) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 7969885229540465754124) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 16375513124) (lf 11208417415)) (node (lf 11745452175) (lf 1080983768276009050) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464460) (lf 7527136375461634375738) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211047) (lf 1004421477313478724) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 3441023) (lf 846774590507515954) (lf 13892722831)) (node (lf 1107989974220161190) (lf 8043708236831480463376) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 9150593976835685220424) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 7231754255613330292744) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 878307492130979886) (lf 7748515319844572790844) (lf 3959644171)) (node (lf 1564859) (lf 1080949679992766492) (lf 1564859) (lf 1564859)) (node (lf 105180088500219139439820828) (lf 1004410478438940684) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105535) (lf 882782497342259212) (lf 2105535) (lf 2105535))) (node (node (lf 6509830161) (lf 1080971125435793466) (lf 129755660517446) (lf 6509830161)) (node (lf 57729259986953) (lf 9150422829054728552500) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 972882534281707562) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 8117540246923703418892) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 1098971775351734308) (lf 548869)) (node (lf 6778429477) (lf 1116999922857476160) (lf 120960372670546) (lf 6778429477)) (node (lf 99739700883462732043010058) (lf 7896125296833490157620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044900) (lf 1099000916571226162) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187977) (lf 3490145) (lf 107763280150566) (lf 1187977)) (node (lf 1466419) (lf 7084333429808762830864) (lf 1466419) (lf 1466419)) (node (lf 63227757764691) (lf 8265042170506912530496) (lf 63227757764691) (lf 63227757764691)) (node (lf 1657395039200706664) (lf 1004421477716131914) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570256915) (lf 927831143100301328) (lf 134152364916786) (lf 5570256915)) (node (lf 103916399583387) (lf 6862999529118679597084) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930377) (lf 1008923970718318676) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754200477940) (lf 97865662087176) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10478164998020239958028) (lf 900818886352863267) (lf 134153036005436) (lf 10478164998020239958028)) (node (lf 1728707) (lf 7379535394676855488558) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695256) (lf 105015977410596) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8657969217) (lf 6936777489418304241676) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335435) (lf 3293509) (lf 134148203675684) (lf 1335435)) (node (lf 3959808043) (lf 1080976071694614604) (lf 9002984000946279481426) (lf 3959808043)) (node (lf 8634058123378647646346) (lf 8265105214304626065460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 12818645048) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 11408965674) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 8855247882485865283600) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972369477) (lf 8265105220901695832128) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 1564776) (lf 16846315699) (lf 16846315699))) (node (node (lf 1482885) (lf 878300893853155356) (lf 990899676335603768) (lf 1482885)) (node (lf 4094124085) (lf 7379535384781250838556) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 122604673597448) (lf 138003407855819) (lf 138003407855819)) (node (lf 1130536563082215610) (lf 7969876220142187741192) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 778273) (lf 864791194952532022) (lf 7969903274725300846660) (lf 778273)) (node (lf 1026932878448541828) (lf 7896107279136445759534) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942115) (lf 122610311200804) (lf 942115) (lf 942115)) (node (lf 3326211) (lf 8707709956493916209164) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 13288128548) (lf 13221601413)) (node (lf 7315365925) (lf 123156241842260) (lf 7315365925) (lf 7315365925)) (node (lf 130305886871749) (lf 9150485880549023481910) (lf 130305886871749) (lf 130305886871749)) (node (lf 893029) (lf 1062972120223285308) (lf 893029) (lf 893029))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 118758665027626) (lf 7526974222789667537028)) (node (lf 1499191) (lf 8043645186436697161744) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 963880277192114248) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117027414004498612) (lf 1099000918718709842) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1777815) (lf 1008913529384468508) (lf 990907372917112888) (lf 1777815)) (node (lf 106115557138589) (lf 9150485866255372320796) (lf 106115557138589) (lf 106115557138589)) (node (lf 51133398229021) (lf 1004418174752014344) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056863) (lf 7969939270536971042824) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 900827140340645946) (lf 9002983993249698086980) (lf 1564827)) (node (lf 127008023044231) (lf 6863008549512073887796) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 111060070252556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3490135) (lf 990910671452045348) (lf 1122313)) (node (lf 96218744414351) (lf 1080987066810892384) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 9150449853951027707962) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960495) (lf 1099000917779185732) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706439) (lf 89620667195420) (lf 1062947375842525234) (lf 13892706439)) (node (lf 35737953558581) (lf 1080943082922999824) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 981896874993287244) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 8707493781512778776584) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 8707746011679214305340) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 9150566931048665137180) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890863261) (lf 12818939916) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056383) (lf 990868890009763852) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 918841539252813888) (lf 9002983994349209714758) (lf 12953329821)) (node (lf 57730333745161) (lf 864790090139303988) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1098983323848310826) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 8707854071681992327180) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 972875381952888868) (lf 155659)) (node (lf 10847144907794593103878) (lf 963880284506996808) (lf 120960775323736) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 9150503893848021368884) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860028488) (lf 122608700391480) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885787659) (lf 3195235) (lf 120957419880486) (lf 2885787659)) (node (lf 102816619602099) (lf 8264925050528321617936) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020456222141603906) (lf 918839882737614912) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 1098989372571549770) (lf 1990771) (lf 1990771))) (node (node (lf 1466515) (lf 963859940119330832) (lf 1098976173398753330) (lf 1466515)) (node (lf 138001260109995) (lf 7600869292068403839004) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117015867454570696) (lf 1117012562409111636) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140754200461528) (lf 1062924286098341896) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 103914386186381) (lf 918841538447507508) (lf 972880880585080892) (lf 103914386186381)) (node (lf 46734412128261) (lf 8043618181331607306286) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450662432) (lf 122608700391460) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249018049) (lf 9002812825677532119052) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 990895278289027108) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 113262784577614) (lf 9003002018643323879512) (lf 837765199679471754)) (node (lf 59928551710789) (lf 8855419039062914973748) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 134155384815672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946296333) (lf 3506545) (lf 7453331375972059414570) (lf 1946296333)) (node (lf 64325524299827) (lf 819734302656217104) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9150666030031676768320) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131123) (lf 15838576735) (lf 8121131123) (lf 8121131123))) (node (node (lf 5838659603) (lf 864780749122306076) (lf 13288128568) (lf 5838659603)) (node (lf 4362575925) (lf 7379562406379015110684) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956933029675162) (lf 1004400582565707784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852630109) (lf 7453376393276635529224) (lf 7852630109) (lf 7852630109))) (node (node (lf 188431) (lf 918841538581725238) (lf 118760409858116) (lf 188431)) (node (lf 98530627489893313900199942) (lf 918829987132964910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990885) (lf 134153237332004) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 107761535320076) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 1098987168514752548) (lf 4764803079)) (node (lf 1351139265865924620) (lf 136352529055828) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 130305886871693) (lf 1080963973643927606) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 1004411581708681284) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918820095555379332) (lf 3416479) (lf 134151828045866) (lf 918820095555379332)) (node (lf 65424633258023) (lf 7600959357463881646096) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 8043744296414825070664) (lf 119311441649815) (lf 119311441649815)) (node (lf 136355885383860) (lf 1062972122370768988) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1777801) (lf 1116999920441557020) (lf 1098997064119550008) (lf 1777801)) (node (lf 105565801365660) (lf 8043699236229295472668) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555767837) (lf 1062972116733624328) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007679) (lf 9002983960264349253640) (lf 1007679) (lf 1007679))) (node (node (lf 1826967) (lf 927848738104918074) (lf 1062957271447568452) (lf 1826967)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 860290894329774122) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 115458116829196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989884648439812) (lf 3359067) (lf 120953259130916) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 1117024662070427760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 8855337977568157040698) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 14966898758) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 131952334995523) (lf 8117414167024857743410) (lf 18143082815497)) (node (lf 1405158271937331252) (lf 8855446040869469945872) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526963769429) (lf 8265123241897275113548) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295481) (lf 846751500763168776) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 981880387217866798) (lf 8117459208518689669180) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 6715425586424339398702) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1008927827197264028) (lf 1004423672578670604) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958111) (lf 91268860657676) (lf 1958111) (lf 1958111))) (node (node (lf 1843361) (lf 107215269298240) (lf 115462277578826) (lf 1843361)) (node (lf 119310502109321) (lf 8855301945472603127860) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 1004406082942500914) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 846767993437601828) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1098976173398310948) (lf 1204357)) (node (lf 15503581351) (lf 1117002666804314147) (lf 14764802140) (lf 15503581351)) (node (lf 120410282221707) (lf 8855364995867386429492) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960523) (lf 516152) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 3342691) (lf 9003001991155533185062) (lf 10403029131)) (node (lf 133603213631667) (lf 6862999522521609830416) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 9150503900445091135552) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 14966997074) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 1008913528579162128) (lf 990895278289027128) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 8264952078723155656732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961290) (lf 8265123247394833252438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 103363220307976) (lf 1007707) (lf 1007707))) (node (node (lf 12684861581) (lf 981883685752750132) (lf 8707854098070271393852) (lf 12684861581)) (node (lf 97926681115941660810297348) (lf 7379562416274619760686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 122609103093796) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1157561459784024256) (lf 972854491232010252) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 891820483057057828) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1008919577168183374) (lf 9003074078436385194076) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 9150666023434607001652) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194667) (lf 1004411581171810364) (lf 7584194667) (lf 7584194667))) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 8707709972986590625834) (lf 81000833945388945089052676)) (node (lf 64325255864357) (lf 7379535378184181071888) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 8043699260418551283784) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 16375513183) (lf 8121131093) (lf 8121131093))) (node (node (lf 1499287) (lf 927831143905607708) (lf 13556596792) (lf 1499287)) (node (lf 4362575901) (lf 9150449837458353291292) (lf 4362575901) (lf 4362575901)) (node (lf 53332555817045) (lf 882810539452432392) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102023849557459036) (lf 891787499989942280) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 86441664369572614215221262) (lf 981884785264377910) (lf 134153572876356) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 981880382318870574) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 1004410480183771174) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 882782499758440460) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 14496235556) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 1080981571400237142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629901) (lf 8855446061760190873654) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 13154115652) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5301985295) (lf 3539325) (lf 8707854088174666743850) (lf 5301985295)) (node (lf 135801968418983) (lf 8855337954478412857360) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 8265123239698251857992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 1099008064269221996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 1099008059235991608) (lf 1946378259)) (node (lf 516155) (lf 927827290783072284) (lf 516155) (lf 516155)) (node (lf 6241820749) (lf 1004393985764278284) (lf 6241820749) (lf 6241820749)) (node (lf 2105595) (lf 765688905285795852) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 981886984287633466) (lf 115462009143366) (lf 2214830097)) (node (lf 57729259987013) (lf 7527109350565335220276) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 909832139498405930) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 129751768203276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907719) (lf 3539291) (lf 134148204068900) (lf 9731907719)) (node (lf 12953444497) (lf 7379400270195359711248) (lf 12953444497) (lf 12953444497)) (node (lf 131405532717199) (lf 1080966172667183162) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 1004423676470984774) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784712) (lf 878297594512916496) (lf 7969876243231931924530) (lf 1224996691971784712)) (node (lf 1531963) (lf 6862972507520915324956) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565960) (lf 981897974504915022) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528305946681) (lf 990866690986508296) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1286173) (lf 1080959579020197934) (lf 7969903270327254335548) (lf 1286173)) (node (lf 1597507) (lf 810743596075876398) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 1099000914021089292) (lf 778331) (lf 778331)) (node (lf 1056889) (lf 7231889365801174908940) (lf 1056889) (lf 1056889))) (node (node (lf 1335331) (lf 981891934036115520) (lf 129755928952906) (lf 1335331)) (node (lf 972888033719779464) (lf 900818887158333492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 1004411580500721714) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 93462246801444) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 972870983906312228) (lf 90117)) (node (lf 1368227) (lf 1080969474624847936) (lf 9003002010946742485066) (lf 1368227)) (node (lf 58829174317131) (lf 9150485879449511854132) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 1004423675128807474) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1122437) (lf 3408225) (lf 103365233573926) (lf 1122437)) (node (lf 1974417) (lf 9150287701274697891856) (lf 1974417) (lf 1974417)) (node (lf 8781650092016033906830) (lf 900825484228100160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 13556768842) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 720655664502898824) (lf 878307490117713936) (lf 120958225186866) (lf 720655664502898824)) (node (lf 103916399648939) (lf 8855220867485170778140) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 8855446074954330406990) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775554777) (lf 6936741458422261956616) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164998020239958042) (lf 837768497676632116) (lf 120958896275516) (lf 10478164998020239958042)) (node (lf 1614019) (lf 819750795330633774) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 122607492284452) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 765688909446594572) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335431) (lf 3178821) (lf 120952453529636) (lf 1335431)) (node (lf 1368201) (lf 963882483530252364) (lf 134156257230956) (lf 1368201)) (node (lf 8634058124478226456770) (lf 1080962874132299828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 118760074313784) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3342697) (lf 9002812842170206535722) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 810727103401459728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089988771729391762) (lf 1008911876090396736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 14764728412) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990675) (lf 783715955829489692) (lf 13153894456) (lf 12147990675)) (node (lf 4362575931) (lf 7527091322972686172188) (lf 4362575931) (lf 4362575931)) (node (lf 121510733439131) (lf 860264503768612872) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 7305793433487435923464) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 1080971125033140276) (lf 7969885260326791331908) (lf 270363)) (node (lf 918844288368394372) (lf 7527172397661583638574) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876647) (lf 122609640030244) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 7969840193544191967244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122437) (lf 3391821) (lf 107759119400996) (lf 1122437)) (node (lf 7315365931) (lf 117660831105108) (lf 7315365931) (lf 7315365931)) (node (lf 12249124504285601153036) (lf 7527172402059630149686) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194637) (lf 1004423675799896124) (lf 7584194637) (lf 7584194637))) (node (node (lf 112710479126669) (lf 3449251) (lf 8707755008982864412714) (lf 112710479126669)) (node (lf 16443154611) (lf 7600923328666862616592) (lf 16443154611) (lf 16443154611)) (node (lf 65426781003847) (lf 8043708267617806041160) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320629) (lf 1062964973599031378) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642887) (lf 981874339434151964) (lf 15838576696) (lf 14429642887)) (node (lf 106115557187765) (lf 8043681221830785957916) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241869909) (lf 12818907144) (lf 6241869909) (lf 6241869909)) (node (lf 14020102020550485573692) (lf 9127657480) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 1826977) (lf 1116992774085738550) (lf 8117540277710028996676) (lf 1826977)) (node (lf 127008023109831) (lf 8855446057362144362542) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 14966636582) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 891789699013197836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 972892974139195428) (lf 13355901063)) (node (lf 16040452267) (lf 1080983770423492698) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 864793388674187322) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 107764958167108) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3473791) (lf 11945836594) (lf 11745222795)) (node (lf 1107989974220161174) (lf 8265069165716397735952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 9150666034429723279432) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 7305541231908302716936) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 900827139535339566) (lf 7969876248729490063420) (lf 6107389979)) (node (lf 1564855) (lf 1116978477548601372) (lf 1564855) (lf 1564855)) (node (lf 123709890977997) (lf 1004411577950584844) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056439) (lf 891789696731217932) (lf 2056439) (lf 2056439))) (node (node (lf 6510092321) (lf 1116994973108994106) (lf 134153707094086) (lf 6510092321)) (node (lf 57730333745221) (lf 7379562419573154644020) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 1004423674591936554) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 972854492306014220) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 97860293378084) (lf 90119)) (node (lf 10773348927598900822020) (lf 918844286085726280) (lf 14093713490) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 8043699249423435006004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 105015977410616) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490069641) (lf 3514795) (lf 108862791794726) (lf 13490069641)) (node (lf 32439284441139) (lf 7379481334988652527632) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834460741651) (lf 8855337980866691924032) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194349) (lf 1004423676739420234) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 927848735286345744) (lf 8707836078174203740210) (lf 5570453523)) (node (lf 138001394393259) (lf 7084360458003596869660) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272265) (lf 1117010363385823316) (lf 15101272265) (lf 15101272265)) (node (lf 1153058410315284696) (lf 7969795155348894924808) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361549) (lf 900827139937992756) (lf 8117513251714218213436) (lf 10537361549)) (node (lf 1613893) (lf 7527109347266800336942) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 103360468844580) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657838145) (lf 97865930522636) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597579) (lf 3342661) (lf 882808885621522468) (lf 1597579)) (node (lf 7181033515) (lf 1080976073842098252) (lf 8707854110164899299410) (lf 7181033515)) (node (lf 8634058124478159274122) (lf 8855401024664405458996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 129755190755384) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3441009) (lf 1062942977796014122) (lf 1155085)) (node (lf 31339638579237) (lf 9150395787665754980368) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610195) (lf 9150548936441364922432) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 852063) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147990661) (lf 819744752848519196) (lf 107759119401016) (lf 12147990661)) (node (lf 4094124061) (lf 7527109337371195686940) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 1004393985495842824) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255348829) (lf 8117450172732132589576) (lf 8255348829) (lf 8255348829))) (node (node (lf 221207) (lf 878307492667850806) (lf 8117477227315245695044) (lf 221207)) (node (lf 1630279) (lf 8265042160611307880494) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 12818645028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 9002857861673805905932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3440975) (lf 972886377069330468) (lf 1613957)) (node (lf 7315169293) (lf 123158389325908) (lf 7315169293) (lf 7315169293)) (node (lf 112713566560397) (lf 918834385179476022) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 1098983325056270396) (lf 893005) (lf 893005))) (node (node (lf 918813498284261508) (lf 3219847) (lf 120957688315946) (lf 918813498284261508)) (node (lf 31339772796967) (lf 8265006115321614434320) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 981894675970031688) (lf 119311441748167) (lf 119311441748167)) (node (lf 136355885498548) (lf 118760074444888) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 14563860617) (lf 1080953531236483100) (lf 1098993765584617528) (lf 14563860617)) (node (lf 864795044787683484) (lf 7600977378459460927516) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 6241869853) (lf 105012488110088) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 8117513223126915891208) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 918836589504331834) (lf 990899677141106756) (lf 1826971)) (node (lf 8486466157489772093634) (lf 7084369478396991160372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 1099000915765919782) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8117477196528920117260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188959098322862084) (lf 3211609) (lf 118754235842596) (lf 1188959098322862084)) (node (lf 131403384971431) (lf 1080987068958376032) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 900822185693216826) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 1004413780866187334) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892968591) (lf 107214866432035) (lf 1098976173398360114) (lf 13892968591)) (node (lf 66524279136309) (lf 1116971880478834704) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 1008918473160163404) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 9002641686692668473352) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 95668451049518) (lf 9002893916859104002108) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 8855446047466539712540) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123160135155916) (lf 9396019212) (lf 123160135155916) (lf 123160135155916)) (node (lf 2023663) (lf 76972793561100) (lf 2023663) (lf 2023663))) (node (node (lf 15100813469) (lf 927847087293972544) (lf 990900776652734534) (lf 15100813469)) (node (lf 119310502125765) (lf 7896071253637961613364) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 105015306289202) (lf 7449944167) (lf 7449944167)) (node (lf 3408175) (lf 1062926485121990668) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 990889780730806308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 981894683016511560) (lf 14496366680) (lf 10847144912192639614982)) (node (lf 129206509478091) (lf 927840484922605620) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 108864469516344) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3228003) (lf 11140923430) (lf 5033271307)) (node (lf 100617462112403) (lf 8855220860888101011472) (lf 100617462112403) (lf 100617462112403)) (node (lf 102157552558725185994768402) (lf 7896125303430559924288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986913395) (lf 1099000918181838922) (lf 7986913395) (lf 7986913395))) (node (node (lf 1728659) (lf 981874338628845584) (lf 882808885621522488) (lf 1728659)) (node (lf 138001260109979) (lf 810733700471226396) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 1080987063388209236) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1098953083654176776) (lf 2056315) (lf 2056315))) (node (node (lf 10805813389) (lf 107214463991860) (lf 8707836083671761879100) (lf 10805813389)) (node (lf 97926681115943860034904130) (lf 8264979110216524578862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345474265) (lf 108864469516324) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952545) (lf 846753699786588172) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3260743) (lf 103361072824356) (lf 1089541)) (node (lf 1053944579064422562) (lf 963883583041880142) (lf 1062968266563846232) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 9150566944242804670516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 882810542942093372) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 3539313) (lf 103365502009386) (lf 42333143965709)) (node (lf 64324987412517) (lf 8855256889685120040976) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076869) (lf 7600977402648716738632) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306159701) (lf 15839518828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 972886377069330488) (lf 5838921751)) (node (lf 4362575925) (lf 7527136358968959959068) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956933029609626) (lf 105012487716872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7852630077) (lf 108860778528776) (lf 7852630077) (lf 7852630077))) (node (node (lf 778263) (lf 927848737836482614) (lf 120959433146436) (lf 778263)) (node (lf 98531217785703672605851654) (lf 9150503890549486485550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 134155384815652) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7748515293456293724172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 13556596772) (lf 4765048839)) (node (lf 1433647) (lf 981902379597906006) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1116992771199762486) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302051044) (lf 909834883244310596) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1171471) (lf 3441021) (lf 8117540263416377835562) (lf 1171471)) (node (lf 65424633159703) (lf 900799095949033488) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 8265105225299742343240) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 1098999268176199772) (lf 2023543) (lf 2023543))) (node (node (lf 14563942537) (lf 810743601377476654) (lf 1098999263142838328) (lf 14563942537)) (node (lf 103916332548252) (lf 8265060165114212745244) (lf 103916332548252) (lf 103916332548252)) (node (lf 6510321741) (lf 1098983321566609416) (lf 6510321741) (lf 6510321741)) (node (lf 974959) (lf 990866691792273416) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 102265520816186) (lf 1098986069003403332) (lf 1564815)) (node (lf 8486466157489704943750) (lf 8855256909476329340980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258149) (lf 882810541734133802) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 118756651761676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989885118226438) (lf 3391835) (lf 1062970465587003428) (lf 1188989885118226438)) (node (lf 1581231) (lf 6420169578360718196752) (lf 1581231) (lf 1581231)) (node (lf 12322920488879339913230) (lf 9150485882748046737466) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 945864786217418822) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 8707709977384637136946) (lf 10035172900632860393480)) (node (lf 11511308769138242404404) (lf 9150593946049359642640) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526426865737) (lf 8855446073854818779212) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926621122617) (lf 882780298319003656) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 891816087292264508) (lf 14698111115)) (node (lf 12953559201) (lf 6862999539014284247086) (lf 12953559201) (lf 12953559201)) (node (lf 121510666272924) (lf 122604942589964) (lf 121510666272924) (lf 121510666272924)) (node (lf 1958079) (lf 8707610877302113878028) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 963875884313002048) (lf 118760812511306) (lf 12953329809)) (node (lf 118760746303684) (lf 9150449850652492824628) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986798631) (lf 882810542271004722) (lf 7986798631) (lf 7986798631)) (node (lf 3522863) (lf 11140382756) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 103358120001572) (lf 1335429)) (node (lf 12282290311) (lf 1117002666804314179) (lf 129757136912476) (lf 12282290311)) (node (lf 129206375243915) (lf 9150512901047276126260) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255266891) (lf 1564728) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3178857) (lf 801734195918815274) (lf 11476770955)) (node (lf 133603213598867) (lf 7084360451406527102992) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361377491) (lf 927847081992372288) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 14496235583) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 1080953530431176720) (lf 103361072824376) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 8855247889082935050268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 8117414143935113560072) (lf 1007675) (lf 1007675))) (node (node (lf 14832345229) (lf 981891933230809140) (lf 9003002003250161090620) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564941984) (lf 1564708) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 76972793724940) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 13153894436) (lf 2483134469)) (node (lf 4093992997) (lf 1008919579315667022) (lf 1099008059235991656) (lf 4093992997)) (node (lf 59929625468997) (lf 7379562420672666271798) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742797) (lf 1004413780195098684) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321394720907) (lf 3342709) (lf 9002857878166480322602) (lf 86321394720907)) (node (lf 64325524299813) (lf 8855274904083629555728) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544308438262711230546) (lf 8265060189303468556360) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8121131061) (lf 16376389748) (lf 8121131061) (lf 8121131061))) (node (node (lf 1761431) (lf 927848736091652124) (lf 14093533240) (lf 1761431)) (node (lf 4094074909) (lf 7527172387765978988572) (lf 4094074909) (lf 4094074909)) (node (lf 53332555817037) (lf 891817738707189768) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102023849557459004) (lf 9002902895471056437256) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 1319067) (lf 981891933365026870) (lf 7969939303522319876164) (lf 1319067)) (node (lf 127007486189767) (lf 1008901980485746734) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 1004413778718703654) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 8707745985290935238668) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 14764703780) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 1117010368419266646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464516) (lf 9150593966940080570422) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957302001868) (lf 14966882372) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 9731956875) (lf 3359103) (lf 9003001993354556440618) (lf 9731956875)) (node (lf 135801968418967) (lf 9150485859658302554128) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 8855419050058031251528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 630578717038575624) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 7305793462074738245692) (lf 3959660571)) (node (lf 516151) (lf 963856087936303132) (lf 516151) (lf 516151)) (node (lf 51132995575837) (lf 860280996711710732) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105591) (lf 801717702841630732) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 1008908582051905594) (lf 118760544075846) (lf 4362346525)) (node (lf 40136939708425) (lf 837768492375031860) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 12819185706) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 134149814779916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122439) (lf 3178845) (lf 1099008059235991588) (lf 1122439)) (node (lf 16174817455) (lf 7526974222785304559632) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998051014) (lf 1116994970223018042) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 108864469794886) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971768328) (lf 810737552788455440) (lf 108863597101106) (lf 1224996691971768328)) (node (lf 33539064487979) (lf 7379481341585722294300) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691900407449987498056) (lf 1008919572671791182) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66527500640313) (lf 1062924286098178056) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129505521677) (lf 1080971124630487086) (lf 8117477222917199183932) (lf 51129505521677)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 778327) (lf 122606686879780) (lf 778327) (lf 778327)) (node (lf 1056881) (lf 7305676342096147333132) (lf 1056881) (lf 1056881))) (node (node (lf 303139) (lf 1008911876090232867) (lf 134153975529546) (lf 303139)) (node (lf 118760746303624) (lf 7896107282434980642868) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781959) (lf 1004413779524010034) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 846770192460890148) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 990885382684229668) (lf 155653)) (node (lf 1400995) (lf 1080971125838446656) (lf 9003074068540780544074) (lf 1400995)) (node (lf 58829979639883) (lf 7600977391653600460852) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 1062954527366152242) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490004101) (lf 3440993) (lf 8117414160427787976742) (lf 13490004101)) (node (lf 16174817425) (lf 6641611572038928285712) (lf 16174817425) (lf 16174817425)) (node (lf 1728595) (lf 7896107289032050409536) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 14966931530) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1204243) (lf 900827137522073616) (lf 11946229810) (lf 1204243)) (node (lf 103916399648923) (lf 9150368772665060474908) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 9150593980134220103758) (lf 14564384969) (lf 14564384969)) (node (lf 141303956283609) (lf 93467615510536) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280076) (lf 878304193998700596) (lf 12617318460) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 9150404811357684154414) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 12818251812) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 9002776796880513089548) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597575) (lf 3195205) (lf 6979780644) (lf 1597575)) (node (lf 1360008) (lf 981896882039767116) (lf 8117540285406610391122) (lf 1360008)) (node (lf 8043708269824413548682) (lf 1116991671688134708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726059) (lf 122610042732600) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3285391) (lf 846770192461004842) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 8043591143241168617488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 1080969471202066496) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 14967079004) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286277) (lf 878297595318222876) (lf 945863679390810168) (lf 1286277)) (node (lf 35738222026781) (lf 819740899725983772) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139083) (lf 1004379691844468744) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 107761266884616) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 837769597188259894) (lf 8117459212916736180292) (lf 270359)) (node (lf 8412634141899923931268) (lf 7600959373956556062766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 118760074313764) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 8117414146134136815628) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 1062957271447273508) (lf 13221568645)) (node (lf 7315218445) (lf 119857706909780) (lf 7315218445) (lf 7315218445)) (node (lf 12249124504285601103884) (lf 900819986669961270) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 925805) (lf 105015977771068) (lf 925805) (lf 925805))) (node (node (lf 112710479093893) (lf 3473785) (lf 9002920928561263624234) (lf 112710479093893)) (node (lf 16443220149) (lf 864770298930003984) (lf 16443220149) (lf 16443220149)) (node (lf 47834326425623) (lf 8855365006862502707272) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205941) (lf 1098993765584617535) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 16375513144) (lf 14429905047)) (node (lf 106115557187741) (lf 8265042150715703230492) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398294557) (lf 9127583752) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 129751499767816) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 864793393975787578) (lf 972885278631592004) (lf 1269911)) (node (lf 118211393151111) (lf 9150593962542034059310) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 8707754992490189996044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 990907372917112868) (lf 13356032135)) (node (lf 11745419407) (lf 1117012565295038554) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097415308) (lf 8043645209526441345082) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 107759119622212) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3506559) (lf 972875381952938034) (lf 13892706443)) (node (lf 1107989974220062870) (lf 963849490866536464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106603593) (lf 927853679062138956) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880247) (lf 76974940848136) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 918841538044854318) (lf 8117450201319434911804) (lf 10537361555)) (node (lf 1564847) (lf 8265105201110486532124) (lf 1564847) (lf 1564847)) (node (lf 123709890977949) (lf 909832137485139980) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 9395535884) (lf 2056431) (lf 2056431))) (node (node (lf 1319069) (lf 1116999922454822970) (lf 9002956972751445442630) (lf 1319069)) (node (lf 48933166948361) (lf 7527136372163099492404) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 105014769811498) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 8707836057283482812428) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 846774590507466788) (lf 155655)) (node (lf 1368103) (lf 927851487487967304) (lf 129756465823826) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 8265060178308352278580) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196222757368004680) (lf 122608163455032) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1646729) (lf 3539297) (lf 115459861659686) (lf 1646729)) (node (lf 92487031301390908245950482) (lf 783705505637187600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026200147) (lf 9150485886046581620800) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 111063493050442) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237139) (lf 89619862028304) (lf 9003001997752602951730) (lf 1237139)) (node (lf 138001394393243) (lf 7379508363183486566428) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950553) (lf 1008926169741606996) (lf 16711950553) (lf 16711950553)) (node (lf 136905708437720) (lf 9127264264) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12684861595) (lf 918833285130780707) (lf 9002956967253887303740) (lf 12684861595)) (node (lf 46734412161093) (lf 7600896323561772761134) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194929471084095537184) (lf 122608163455012) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 801717706465624076) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3162439) (lf 12616957988) (lf 1335443)) (node (lf 102816082649227) (lf 1117004870861127756) (lf 9003002015344788996178) (lf 102816082649227)) (node (lf 1679437) (lf 9150548929844295155764) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 129757338239032) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 3457393) (lf 1098971775351849002) (lf 15944059559947)) (node (lf 64325255864371) (lf 7084369458605781860368) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 8265123235300205346880) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 1826920) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966516678788) (lf 878301993364799516) (lf 1062957271447273528) (lf 98966516678788)) (node (lf 499771) (lf 8264979100320919928860) (lf 499771) (lf 499771)) (node (lf 9224371956933029675210) (lf 860280996443275272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255283261) (lf 8707745983091911983112) (lf 8255283261) (lf 8255283261))) (node (node (lf 221199) (lf 900819991971561526) (lf 8707773037675025088580) (lf 221199)) (node (lf 47834058006599) (lf 8855337970971087274030) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 129755190755364) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 7305793435686459179020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3457359) (lf 108858631045156) (lf 1105927)) (node (lf 7315365901) (lf 131952334995540) (lf 7315365901) (lf 7315365901)) (node (lf 130306960629963) (lf 963870381587464246) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873101) (lf 1099000917242314812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918820095555379338) (lf 3375485) (lf 11409358890) (lf 918820095555379338)) (node (lf 31339772698647) (lf 9150449830861283524624) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1008916274136907848) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117027414004498612) (lf 1098997069152944216) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1319049) (lf 1080971123422527516) (lf 118754235842616) (lf 1319049)) (node (lf 105565801365684) (lf 918820091528314908) (lf 105565801365684) (lf 105565801365684)) (node (lf 53332555767885) (lf 74773770788872) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007727) (lf 9002956938666584981512) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 918841538850160698) (lf 8707854102468317904964) (lf 1237135)) (node (lf 7896134315035445444742) (lf 7379517383576880857140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315726437) (lf 860285396771553322) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 8707773006888699510796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 1062968266563715108) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 1117015865977405536) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 7896107285733515526202) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449731119) (lf 13289119814) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 107215269134371) (lf 103366038880306) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 8265105194513416765456) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 1080976068271833164) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150697582724241866934) (lf 765686706262540296) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 107214061338670) (lf 108864268189756) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 9150593952646429409308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1008927827197264028) (lf 14966423564) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023647) (lf 1098955282677268492) (lf 2023647) (lf 2023647))) (node (node (lf 1319057) (lf 927848738507571264) (lf 9003002008747719229510) (lf 1319057)) (node (lf 110514274869385) (lf 8043645206227906461748) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 122607492333618) (lf 7986815079) (lf 7986815079)) (node (lf 3440943) (lf 1098955282677825548) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 97863514603556) (lf 1106053)) (node (lf 12282355879) (lf 1008916280780783688) (lf 129756868477016) (lf 12282355879)) (node (lf 113813212455051) (lf 8043708256622689763380) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 122608834625592) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3260771) (lf 129753513033766) (lf 5033517067)) (node (lf 133602945179827) (lf 9150368766067990708240) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438002440724053245970) (lf 8265060184905422045248) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 14094426194) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 981891930814890000) (lf 12616958008) (lf 12013723795)) (node (lf 138001260044443) (lf 7896017197248293535772) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 1117015860944044116) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007731) (lf 7231970428395444469768) (lf 1007731) (lf 1007731))) (node (node (lf 12684894365) (lf 963877534721294388) (lf 9002983988851651575868) (lf 12684894365)) (node (lf 97926090784102505085681668) (lf 8855274920576303972398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 122608834625572) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952513) (lf 882782497342423052) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3293511) (lf 1062952873400696868) (lf 872488965)) (node (lf 1053937981793255562) (lf 981897979403911246) (lf 1098997064119681112) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 8855446060660679245876) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194667) (lf 1004410481660166204) (lf 7584194667) (lf 7584194667))) (node (node (lf 5167521805) (lf 3178869) (lf 7969840210036866383914) (lf 5167521805)) (node (lf 33538930286629) (lf 9150404794865009737744) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672078421) (lf 918844280784126024) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679253) (lf 16375513151) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237139) (lf 900827138327379996) (lf 108858631045176) (lf 1237139)) (node (lf 4362575901) (lf 864776895999770652) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956382669815962) (lf 122604673761288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7852499005) (lf 7969885227341442498568) (lf 7852499005) (lf 7852499005))) (node (node (lf 516111) (lf 107214598209590) (lf 13154189380) (lf 516111)) (node (lf 98531217821732469624815622) (lf 927837186387722286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1004400584578973734) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 7969876222341210996748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 972888576092618788) (lf 9597689991)) (node (lf 61026049810471) (lf 1008923975214694486) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 8265105215404137693238) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 1004413780731969604) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3154255887) (lf 3473789) (lf 8707836073776157229098) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 7896107262643771342864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 8855401035659521736776) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 129755190755432) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757994446984) (lf 878300895061114926) (lf 129749620686904) (lf 118757994446984)) (node (lf 105565801316508) (lf 8855355975473992138780) (lf 105565801316508) (lf 105565801316508)) (node (lf 53332555702301) (lf 105012755988492) (lf 53332555702301) (lf 53332555702301)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407))) (node (node (lf 1826959) (lf 107214866645050) (lf 9003074065242245660740) (lf 1826959)) (node (lf 1646665) (lf 7084387492795500675124) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 120955675049996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989885118226436) (lf 3440987) (lf 1098999263142838308) (lf 1188989885118226436)) (node (lf 1433745) (lf 6641530507245635469328) (lf 1433745) (lf 1433745)) (node (lf 131405532717255) (lf 918836584202731578) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 1004418178912763974) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 878287698908119056) (lf 9002857882564526833714) (lf 10035172900632860393480)) (node (lf 1405189058262908980) (lf 9150666003643397701648) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526963769417) (lf 9150593979034708475980) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 9127100424) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698373275) (lf 1008901984982138926) (lf 8707755018878469062716) (lf 14698373275)) (node (lf 17248559293) (lf 7084360467899201519662) (lf 17248559293) (lf 17248559293)) (node (lf 123160135041180) (lf 1062954524816015372) (lf 123160135041180) (lf 123160135041180)) (node (lf 9445859000902036996286) (lf 765688906225369100) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813457) (lf 963877535526600768) (lf 120959835799626) (lf 15100813457)) (node (lf 972888033719779464) (lf 7527172400960118521908) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1062940778772611108) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 107756703383588) (lf 1597573)) (node (lf 15503646887) (lf 1117002671837872200) (lf 134155183489116) (lf 15503646887)) (node (lf 129207314800843) (lf 963869282075836468) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 778296) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3211625) (lf 6936777505910978658346) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 7379508356586416799760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410953375891) (lf 8265069192104676802624) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 14497079384) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 1080971122617221136) (lf 1062952873400696888) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 9150395794262824747036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 9150593984532266614870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 846751503716155400) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832607389) (lf 1008905283517022260) (lf 1062952873401057340) (lf 14832607389)) (node (lf 125907840344261) (lf 864786791604420654) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909216) (lf 778276) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 1062926485121597452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 945863679390810148) (lf 4630618117)) (node (lf 2885984269) (lf 1080977171206242382) (lf 2885984269) (lf 2885984269)) (node (lf 51132458639373) (lf 864791189650931766) (lf 51132458639373) (lf 51132458639373)) (node (lf 893035) (lf 12617244732) (lf 893035) (lf 893035))) (node (node (lf 112709673787531) (lf 3252619) (lf 107763548586026) (lf 112709673787531)) (node (lf 11363716799950966136882) (lf 9150422809263519252496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230532) (lf 8855355999663247949896) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528305913909) (lf 972892981051457618) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 89620667334684) (lf 14496235576) (lf 12282159251)) (node (lf 499765) (lf 7600959364060951412764) (lf 499765) (lf 499765)) (node (lf 6510321755) (lf 1004411577682149384) (lf 6510321755) (lf 6510321755)) (node (lf 14020102023849557327932) (lf 115457848393736) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 1319063) (lf 1008906383028650038) (lf 8117513256112264724548) (lf 1319063)) (node (lf 113812943986823) (lf 1080959575597416494) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 11140587558) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 9002893890470824935436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 852004) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 1008926174237950042) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990904631520952460) (lf 9150666024534118629430) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3383707) (lf 1062942977796407338) (lf 9731956871)) (node (lf 135801968320663) (lf 918813494458548240) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 9150566955237920948296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 878304193596047406) (lf 7453367414664683094076) (lf 6107144219)) (node (lf 516143) (lf 981870486714220572) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 122604942196748) (lf 6241820701) (lf 6241820701)) (node (lf 2105583) (lf 76969572335628) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 1008913531397734458) (lf 120959567364166) (lf 6509830173)) (node (lf 57730333745223) (lf 8264979113515059462196) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 11409285162) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 7969939272735994298380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490004103) (lf 3277149) (lf 6936741474914936373286) (lf 13490004103)) (node (lf 16174669969) (lf 702640712344371216) (lf 16174669969) (lf 16174669969)) (node (lf 999912930287337614) (lf 8855446063959214129210) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 1062958376529264710) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 819744752043212816) (lf 8707755013380910923826) (lf 9731956877)) (node (lf 94902964506261946789871642) (lf 7527055294175667142684) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709622509769) (lf 1080977167783460942) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445950943320) (lf 1098953083654012936) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569869) (lf 1116988376039227438) (lf 9002920938456868274236) (lf 51131384569869)) (node (lf 581699) (lf 8855247898978539700270) (lf 581699) (lf 581699)) (node (lf 778319) (lf 105014769303588) (lf 778319) (lf 778319)) (node (lf 1056865) (lf 93467883945996) (lf 1056865) (lf 1056865))) (node (node (lf 319523) (lf 1008911880586788928) (lf 9002956974950468698186) (lf 319523)) (node (lf 118760746287240) (lf 8043681235024925491252) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577781927) (lf 12819251250) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 882798990016725028) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3326265) (lf 93465468026916) (lf 286725)) (node (lf 1466531) (lf 1116998271643877440) (lf 118761349382226) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 918833285667848244) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642313) (lf 1062972119552196658) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13490004101) (lf 3473761) (lf 8707709970787567370278) (lf 13490004101)) (node (lf 131954281660560) (lf 6862972500923845558288) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033618231379) (lf 8043681241621995257920) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723048) (lf 1004418179181199434) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 918823943845543952) (lf 129754318340146) (lf 3422773267)) (node (lf 138001394393267) (lf 6715425576528734748700) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885015) (lf 981902372551442516) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284696) (lf 8707628889501600137224) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478164998020038606860) (lf 864790095440904244) (lf 129754989428796) (lf 10478164998020038606860)) (node (lf 1663171) (lf 7084387489496965791790) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 14965735460) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 801717703244398604) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3260741) (lf 129749620293668) (lf 1204363)) (node (lf 1400875) (lf 1008918479804039244) (lf 8707836095766389784658) (lf 1400875)) (node (lf 8634004080183119200394) (lf 8043744285419708792884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 122610311200824) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3375473) (lf 882798990016839722) (lf 13624500363)) (node (lf 1482805) (lf 8264952072126085890064) (lf 1482805) (lf 1482805)) (node (lf 51133264076883) (lf 1116998268757901376) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 852031) (lf 16846315731) (lf 16846315731))) (node (node (lf 1482909) (lf 810737553593761820) (lf 972885277557686328) (lf 1482909)) (node (lf 4362575931) (lf 7084387479601361141788) (lf 4362575931) (lf 4362575931)) (node (lf 121510733373595) (lf 105012487553032) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 7748515291257270468616) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 878304194132918326) (lf 111063828348996) (lf 270351)) (node (lf 1026930679425286276) (lf 900815588623450158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942187) (lf 120959097602084) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 846753702739410956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 3359055) (lf 1098986069003108388) (lf 1155205)) (node (lf 4093943821) (lf 119859854393428) (lf 4093943821) (lf 4093943821)) (node (lf 121509793849541) (lf 8855337975369133785142) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 1062954528037240892) (lf 7584194637) (lf 7584194637))) (node (node (lf 702640716170477700) (lf 3539321) (lf 115460130095146) (lf 702640716170477700)) (node (lf 134153036538034) (lf 7896071233846752313360) (lf 134153036538034) (lf 134153036538034)) (node (lf 103367511432038939215151126) (lf 9150512912042392404040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136355885498596) (lf 1098993770618060882) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237129) (lf 1008895937198424092) (lf 972892974139195448) (lf 1237129)) (node (lf 103916399665309) (lf 8855337961075482624028) (lf 103916399665309) (lf 103916399665309)) (node (lf 6241869901) (lf 14966390792) (lf 6241869901) (lf 6241869901)) (node (lf 1056879) (lf 134149546344456) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 878307492936286266) (lf 8707836088069808390212) (lf 1269903)) (node (lf 127007486173319) (lf 9150666020136072118318) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 1004421475300212774) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 9002902897670079692812) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 1098993765584617508) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 1117012567442522202) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 1098986074036666436) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222791) (lf 3539327) (lf 990889780730855474) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1008885487811330064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 963882476215369804) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 630578721601978376) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 927837191689322542) (lf 882808888037507132) (lf 10537361547)) (node (lf 1581121) (lf 8265123215508996046876) (lf 1581121) (lf 1581121)) (node (lf 121510733389981) (lf 1004413776973873164) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 972854491231846412) (lf 2056415) (lf 2056415))) (node (node (lf 10805813393) (lf 900827140743299136) (lf 972886378143219782) (lf 10805813393)) (node (lf 57729259970569) (lf 7600923348458071916596) (lf 57729259970569) (lf 57729259970569)) (node (lf 134156258156740) (lf 1062954526829281322) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457325) (lf 9002983962463372509196) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 11945787428) (lf 286727)) (node (lf 30239724199943) (lf 109964249694280) (lf 134154512400466) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 8855355988668131672116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044872) (lf 107764957872184) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1138699) (lf 3162467) (lf 118758396592166) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 7895990169053459496976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63227757748243) (lf 7600977398250670227520) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663541484) (lf 1062960575552520266) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1269907) (lf 107212048072720) (lf 1062947375842918450) (lf 1269907)) (node (lf 102816351084699) (lf 7527082315773431414812) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 1080983764853276756) (lf 16711885001) (lf 16711885001)) (node (lf 140754200477912) (lf 972852292208754696) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14832345243) (lf 918833285130903604) (lf 8117540273311982485564) (lf 14832345243)) (node (lf 55531042086981) (lf 837765193840148526) (lf 55531042086981) (lf 55531042086981)) (node (lf 12987084341976450695200) (lf 107764957872164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 8707664920497642422284) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3211591) (lf 972880879511109668) (lf 1597587)) (node (lf 129204361715851) (lf 113260637093966) (lf 9003074072938827055186) (lf 129204361715851)) (node (lf 51132458688581) (lf 8265123228703135580212) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 134153237332024) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3482023) (lf 7231970447087142141994) (lf 15944059559941)) (node (lf 33538661834789) (lf 7379517363785671557136) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045651) (lf 9150593972437638709312) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 15839256684) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 837759151358033948) (lf 1098986069003108408) (lf 1237015)) (node (lf 4094124061) (lf 9150422815860589019164) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 860285394489851912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658002013) (lf 9002893888271801679880) (lf 8658002013) (lf 8658002013))) (node (node (lf 778267) (lf 900827140072210486) (lf 115461874925636) (lf 778267)) (node (lf 98531217821735768226848834) (lf 9150485876150976970798) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925349) (lf 129757338239012) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 7453367388276404027404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 1062958370958917668) (lf 2617319431)) (node (lf 1351139265865924644) (lf 131954482479188) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 121509793849485) (lf 1008906378532257846) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823949) (lf 891820491177246788) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918820095354028164) (lf 3391869) (lf 129753781469226) (lf 918820095354028164)) (node (lf 30239992635415) (lf 7527172381168909221904) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1117002666804412488) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 1099000919121363032) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1777825) (lf 1116982328255512604) (lf 1062968266563715128) (lf 1777825)) (node (lf 864795044787683484) (lf 7896125283639350624284) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 6510321749) (lf 1062954524547579912) (lf 6510321749) (lf 6510321749)) (node (lf 1007711) (lf 972852293282758664) (lf 1007711) (lf 1007711))) (node (node (lf 1564823) (lf 927843788759089210) (lf 9003002007648207601732) (lf 1564823)) (node (lf 8486430125394151096454) (lf 819754093865517108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 105014769418282) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 9002920912068589207564) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205138888510980100) (lf 3293529) (lf 1098997064119549988) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 1117024659922944112) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 8265042167208377647162) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194347) (lf 13288333382) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 13086916643) (lf 7969840214434912895026) (lf 1187857)) (node (lf 66524816023605) (lf 9150548910053085855760) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332425) (lf 1117004865827668044) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 74770549080072) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 963877534318641198) (lf 7969885255928744820796) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 9150666010240467468316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123160135155868) (lf 945860934504169484) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023615) (lf 6936723446222775697420) (lf 2023615) (lf 2023615))) (node (node (lf 1581217) (lf 105564055699520) (lf 1098987168515031110) (lf 1581217)) (node (lf 119310502125705) (lf 8265006135112823734324) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 860290894866645042) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 9003074034455920082956) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1062947375842476068) (lf 1138821)) (node (lf 11745419399) (lf 1080973874818842696) (lf 134154915053656) (lf 11745419399)) (node (lf 129207314784459) (lf 8265069185507607035956) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 122609103093816) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3309923) (lf 134151559610406) (lf 9597722763)) (node (lf 133603213615283) (lf 6715425569931664982032) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020455122562727954) (lf 8855355995265201438784) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 14093639762) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 972880879511109688) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 8043591149838238384156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 1117024657037197396) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007723) (lf 7305757404690416893960) (lf 1007723) (lf 1007723))) (node (node (lf 14832378013) (lf 981883680853491747) (lf 990895279094595644) (lf 14832378013)) (node (lf 97926681079912863791333380) (lf 9150422825756193669166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 111063492804644) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248821441) (lf 9395699724) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 1098981670956531748) (lf 2483101701)) (node (lf 1053944578863022218) (lf 981897981551394894) (lf 9003074076237361938520) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 9150593965840568942644) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722712141) (lf 891817742196850748) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5167620109) (lf 3195253) (lf 8117414162626811232298) (lf 5167620109)) (node (lf 64325524332597) (lf 7084387473004291375120) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610181) (lf 7896125307828606435400) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121131109) (lf 16376127604) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237127) (lf 918823944650850332) (lf 1098987168514752568) (lf 1237127)) (node (lf 532541) (lf 8265006121918684200988) (lf 532541) (lf 532541)) (node (lf 1810525) (lf 846751503112175624) (lf 1810525) (lf 1810525)) (node (lf 7315628093) (lf 8117459179931387346952) (lf 7315628093) (lf 7315628093))) (node (node (lf 778255) (lf 963877534855512118) (lf 129755526299716) (lf 778255)) (node (lf 98531217821735768159698950) (lf 963865983540953134) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 122606687027238) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 8117450174931155845132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 14093533220) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 1008923977362178134) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 9150548930943806783542) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957302051020) (lf 13154902084) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 5301739535) (lf 3506557) (lf 9002983978956046925866) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 8265042144118633463824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 9150548940839411433544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 134153237332072) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 819750800632234030) (lf 134148204068920) (lf 1269787)) (node (lf 532543) (lf 9150503880653881835548) (lf 532543) (lf 532543)) (node (lf 6510321693) (lf 122604942032908) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 1098953083654569992) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 111063962566726) (lf 8191210140627507527822)) (node (lf 48933166964805) (lf 7379535397975390371892) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 891817740988891178) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 9396092940) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 129749620686884) (lf 9731907719)) (node (lf 1974447) (lf 7084252365015470014480) (lf 1974447) (lf 1974447)) (node (lf 113813078204559) (lf 1008908577555513402) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 1004421477447696454) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784716) (lf 783715955024183312) (lf 107764085456946) (lf 1224996691971784716)) (node (lf 1405189058732695604) (lf 6641611578635998052380) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 103972048137830297584173128) (lf 963883575726997582) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528306077753) (lf 972852292208590856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 1008913530592428078) (lf 9002902924058358759484) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 7379508373079091216430) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 794719) (lf 1098983321835044876) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 6936741460621285212172) (lf 2105473) (lf 2105473))) (node (node (lf 15101075617) (lf 981890282822516800) (lf 13556842570) (lf 15101075617)) (node (lf 110514207752328) (lf 7600959377255090946100) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911047) (lf 891817741525762098) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 801734195516096548) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 458788) (lf 1138823)) (node (lf 15503515783) (lf 927853686511222860) (lf 15838576744) (lf 15503515783)) (node (lf 120410416439435) (lf 981883680853753908) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 1826872) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3260777) (lf 97867943788586) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 7527082309176361648144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970954113218) (lf 963875879145603136) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 14496292952) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286291) (lf 1116982327450206224) (lf 1098981670956531768) (lf 1286291)) (node (lf 9224227823600260169882) (lf 7084369465202851627036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 9150593986731289870426) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 8707709954294892953608) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 1008913530995081268) (lf 1098981670956892220) (lf 121508719730829)) (node (lf 112713432342661) (lf 8265006131814288850990) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1826852) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1098955282677432332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 972885277557686308) (lf 4630814725)) (node (lf 7315218469) (lf 1080977173353726030) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 8265006136212335362102) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 14966816828) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093899) (lf 3375481) (lf 7969876238833885413418) (lf 112710479093899)) (node (lf 12685058227) (lf 7379562399781945344016) (lf 12685058227) (lf 12685058227)) (node (lf 1761367) (lf 9150503904843137646664) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1004421478253002834) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 107212853379100) (lf 14764703800) (lf 14429642899)) (node (lf 4094074909) (lf 900805693018800156) (lf 4094074909) (lf 4094074909)) (node (lf 53332555816989) (lf 909832137216704520) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102023849020457020) (lf 118756383326216) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 1319055) (lf 1008913531129298998) (lf 8707809066472044118084) (lf 1319055)) (node (lf 127008023060679) (lf 1116988373153251374) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 12819152934) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 108861046964236) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 15838576676) (lf 13355835527)) (node (lf 11745452199) (lf 1008926176385433690) (lf 11745452199) (lf 11745452199)) (node (lf 1062962225558880396) (lf 7379562422871689527354) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211051) (lf 1004418178778546244) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 3408255) (lf 9003074050948594499626) (lf 11745239183)) (node (lf 855784546461073558) (lf 9150503874056812068880) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 8855446071655795523656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 6936606350433440595976) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127827) (lf 864786796906020910) (lf 107764756545596) (lf 6107127827)) (node (lf 1581247) (lf 1008892084881096732) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 860290892316508172) (lf 6241755165) (lf 6241755165)) (node (lf 2105567) (lf 846753699786424332) (lf 2105567) (lf 2105567))) (node (node (lf 4362346513) (lf 1080966176089964602) (lf 13288407110) (lf 4362346513)) (node (lf 48933166964745) (lf 8855274923874838855732) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 14966669354) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 9002956940865608237068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004103) (lf 3318163) (lf 97867675353126) (lf 13490004103)) (node (lf 1581201) (lf 8264843985735028801552) (lf 1581201) (lf 1581201)) (node (lf 1071978770998050958) (lf 7527172407557188288576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 1098987173548294214) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 837759150552727568) (lf 115460666966066) (lf 9731940489)) (node (lf 94905178124558541550665754) (lf 783712102706954268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930391) (lf 1117005965339295822) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950812216) (lf 91268592222216) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478020867438799962124) (lf 1116999921649516590) (lf 115461338054716) (lf 10478020867438799962124)) (node (lf 614467) (lf 9150395804158429397038) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 122606955348004) (lf 1843423) (lf 1843423)) (node (lf 1056833) (lf 7969759128750899150860) (lf 1056833) (lf 1056833))) (node (node (lf 352291) (lf 1008911876090257472) (lf 9002983996548232970314) (lf 352291)) (node (lf 1663051) (lf 8265042163909842763828) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 11946156082) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 891806189405683748) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160429a45318b0214c2297c5810a5d14ce2c08532a49b0e1c92645978afe165a2cac57f0b29166e2bf859aa6a30e149a853458a0a4d12996c38926594c661029318a51f160c94752b1840e4ac294dc36325354d8e0259266a6c306b40bf47cf8f9e06e29afc4e10a16309461b935d8a9e4cd29adc18d03ad4d662a18c2490d3222c43447ff91861ffa9abc261013e08d29aac5fd0e114d4e0f8850b02a909be3ba826f03ad4d4603285ff07a54d3e07380e300610e661bd8398a69b0d8c370813905c54d2e2bb878b0b194d26337868e89470e242515347866a154499a534582764cda97ec15b030506963c1857b2682121c438887311ba2344440886325fa0694263534383ba22340c187cb90421f2a99ac1e326694d060b1871d090e146a0c0c0b1259606022c8c5770b210e9e02283a6a67f160c2bf85108cdf19c433785c8a67b0d8c09c82dea6772214460c8c311814ce62bb81dd0aa21632634c25f0465128e35584a2967331a459c8323165d4cde2c186e7077e1372251c11d09454cd62bb878b0b1a4af40405333870e18bc2e45331808e4a2a949c04925250c6e1b0831a8753111c1d4532f82261292996c5810b06127a995c5fd0bf21dd2146c201051931a6195833518d14ca65b18c7b064a329a993c3890226128a992c38909454c8e2f780510c1a4c86038931f91421ece43f87b2a4ff07b40aa47e9a4fe1fa298ec0d504b50c761b0831ca63705a40d053198c5e029c11b53178ef21aec39e53158ba2183297ac67b0cee17221cac37b072916763c9859ca3cf2b3c0588b3a9fd33fa48e283e123453fa61f383db23cd3f2e61c92f518653ebe7d78fcb1f6e10c47f44fcb9f5e3f2c2178fba9f9b0f9c2e883989f9710d47d7cfcd1f9610ec7d753138ec61d6438753118ef61cf2987c13b09b54c361b0869d0d420c7a985c43708664732984c03d260f175c1cd482990fe20a2982c1bb038a05527aac5e10d913d2e7a58f5509623caa981c5b70b721ca2980c5af0b621ca297fc7650ece0ee423d52fd89e2163297dc35f0f2e07dc1bb48678af6211c42688dd115e1ee443380f7034a132297cc7970b354bde332835d01aa096297ac77b0e32190c2a3873f0d0a4bce46788d111510dbe3be835703c60cdc1b752f18cca191434252ef8aee1e1c2c752ed870a16142c183d2a5d71e5c97547f591921fd2975c57f03ee1672974c1ed25cf038408142d586b60b52972c039072e01b4971c7af10494aee1ab92baa5c300e41cb52df813a109296ec81525b723743f452d98382074c08152d78aee163c0c092d591061f1646887c4a5a707bc968c13b02a9034693f8846819b033400b80d0a59f027421352c7a59a46dc96391a6a59b4b3421984311fb14b368fc843f1f914b2e0d680f6a593057428e52c7887210c47d8447f8b0a03ac23f52c5813a10a2961d2c3236e10f47ec52c3887611047d852c19faa486c21f91b2a57f15dc0f192bb0b1e4af640e88899116222295dc1e306e14ae609c81ef02a94ade38e816305fd4ad61b087250cde1dd2959c58106c21c9c3ba52b18d56047415052af8ba6082a956c5f500a60ed2955c06f25531f543d7c8cb0f5d4a9e08892a5808e066409652a380a201c2388c1fb0fa6208c44d820b07321af4306470d8e221d6c38652a18f3a208a94fc04101fe032a94ec0c70316064c0eb529b8dd605141714837906e23244115299906e23243e95297829a051c0eb52958b8a16c4949c45507514a46354872705454a3e375814509b54a360ee81b90b1a1f3446e8880a517026c06352838afe16723d3c3870c5e029c21347a18b9e1ebc3d987a10f4e22dc45086c10b4a1832003c007000a4a0a93bc09b04be08d2086c10f021a075a3eec5f124f6183493b87dc88ff19f423f5289a002090c81652878b0a19f42415285848640121d1c3830745494610382c324a14a0e34b828c8fc7161423f47ab8f561f8a41ac87f10694a063ab868711b649fe46e88a6a4fb232441b482d87060ea23cec79d105949ee00380010be2084293cc82d24ef232444d52678706499a93ac13b03ad201e3d5880690b3200417a47a38f462162939c009000249c62f783b2a4df183444ec7a1113920be3d0882ea4db20ec45e8856a4d70e0c1d347df8fbe232c3fb526991961f7a933c5e507514996088812c907f1e9c41f526391921f72930c5f10c19497e089812c8f7b03ec32dc887028722bc3de413f827e050c01846578cb616bc32b525d828204f4018525b826e04d4018525981aa03e292bc64b016a110a92ac581082211fa0dac1b5035a1c6c180873f0da3202446e88cc81030d5c1b7407980f2020401846cb8da216c43655253840609a41184ae595d62b9c2758ae4a4a3044435082a0a49f079409c8154a49b059c0b58428a497080c01285bb0441491e0df81c70341491625c84ad22953cd61ec83e707c63cd2870c2030b720a64110500da48e403487050f5a48a43d415482b5201d43d687682ab205940368069037055643d2923d247056e0aa415a9018a4931d843ac81690635403615682b9201946361c48387070645ac8be918d233610bc28a8a24a1c34384923d24705620aec8055247a0520abc87550e1a0364384159911ea48b438c80f82af2229490e02e806103ad48fe024923ea483011c096523f88960ea291ec1e306d9) (ReplayFast.packedGroup 6 0x14ca9ffc6d9026613229fec13905c54e663319398a7f7035c23983e10d0d4fe606a93f4a7ef011c06453f581024e8c07b429b8e4205b414d831ea5634ac418f53f3a7121a129f8c1750a651f3e3e287cea7df1cfc9f6c7cb11b14fae1258f7ca7d3058c38e8300a7cf3dfc12590d4a7cb06149f1d37301ed4f860b1851ca7bf047c01853dd882230ca9edc13905c94f663be85530c964f5e9a0858ea5974b2c0c253d58bc60e829e9d3a301014f463bf8080a79f07ac2b4859aa79b14dc2b18c33279705740c153c982d614ca9e3c66308e14f162ff83d0a787071c08153c182ba152c9dfc7190a394e0e0408817103622e445686850e9a4e0c39f53bd882214ca9ddc1f50b354e7e0ee939ea7734b849cd53918ef60d3432287270d0a14cc3319390a76f105405453b5882211fa9d9c1e101ae198c34288b111121efc427859101f211cc270806907560fd29d4c77b27524bba9c0c71b1f9a199411488a725b620249c08258836b1c6c39f81b5119a4b6c12c53b188224ebe0ba87270a654eae1dc847c8d1308a49d546838d121d1c34153ad83b64e9a9d5c27916fd4ea64418887117222b49d253a78f1202029d2c73f0e9a1a129d1c7bf10394e863c58080a73f4bbc96ad2d503094e7644487f0a7371e2c04092bd0b1d4e6606b8470a72f03849b25395915a1a1a9c9c15b03094e462088c1aa71f0274067538d850a30e29c5c663075a11ca9c4c81f11654e1e0f8850b25054e169bd8590a70715646125381835a0c029bfc15d0e32121c28d537d8b1e4dee44488b08f831f0407c53798aba30929bbc66d04b54dd63e08686a6e7050c3e353718f46209a9b7c7190a354db6219903aa6d74bcc39f5369839a05529a0c73f264722e4441531d8cb603e2985c89511014c2604f80a70fc51ef60f080b50f7a163a983c05500ae075a3d2c7a50f994be60dc8898a5e303dc34287c18f8222ca972c67309014b862a78c24a5af19cc34752c98772137245ec71911794b0e06b80f8a583204444652bf823a1aac151424f8fca093a957c015004204b294ec73d0baa1cfa388c5db0e2109be1b2826e830307640c0528d808e4a7293bc5772519069636a81a4a4e30f84991525983ba4b5a91ec37b25c93f363bd92f098d30d5c95f48e7a5864b02472c5792681238e21c930a91c310fc98448dd80723f32468c20318d10ea61c383a8919f0d7498e48cb8afe4be2464c37b260d230e1bd92e0917b15e496448af86fa49c2445c1fb255d21fe102927686e30d5c1b8425986ba0962207c37f081d21de0ef92588b1f15dc2c743af86fa0eba1dac37d07690b5e1ad82d6842707f4109421183fa084212dc35d04b5095e1ae825688170dfc205425d86ba0972105c1fb04150a3e100828e90430d5c91e436d86ae0db21b5c35706d50da61ab8368872f0dec1cb439386f60e4a1cdc37b073512561c0849487630df41d843b386fa0eca1dbc37d076d12461c0849089330e0424c44938702124a28ec5790a3911c62be84708a3315e428c481f9042207a408c82110211fce41087f28f8320843e041b9911606e23e4c88b0f9121164458844909f222c4274813911621da3dfc88b0f7d004e40980128fb7204c3ed47b590261ed23fcc8130ff11e9643f87a490df21fc437485b90fe216a456c8af11592136457884c8fdf22bc3f747e7915e1f9a430c8c310c12196461886491732344467487391a221ca42fc8d110bd210e46888429017234440547e591a21f9244ac8dd11291ea646e87a890e32374438484791ba211a404c8dd10111ff646e87fc914b229445c487d914a21f2436c8a510d920164528804907722f441d47b7917a1eda435c8cb10d5200e4658802911f2324447479b91921e6a429c8c910a51d5e471875691bf239c3ab48db91be1d5a44cc8e50ead225e4708756912b236c3ab45ab912a16aa449c8930b55224644885aa911f223c2d547d1913216aa3e6c8970b5506e63e881b88f531f340dc40138f52004a3d2c7a500251e7e3cf80128f371e6c0095367809620b217ec35905f90bfe1ac82fe86030d64180451b8af2146a263c57b098d13262bd84c888df15f423744738afa11ca204c37f081110361bf840c880f0dfc20344978702125a2c6c5770b1916262bb85888b1715dc2c55357840a4d5a9a5c1e326950e9e1c183a68b3b15fc2ce529387064a4a987c583261d4cce1029332a65f0e2499752ef83c24bba95dc78b25754b7e1c392dea58b0e1c9625291840e4a4295bc359256d4b3e1c392cea55b0df4956529580924a52138c36504e1120e2c28482846308141184235840a08d2119c205046548fe1c3923e874b0e0c1d2452d8b0214b21d0c383074110ae1c3842a884b0e1c2124423870e108a23ec58508f911ee2c2847a8903161424042e186c60b82172c36305c90b9e1b182e6893f0e2424f431f86c20c7a18cc36106310c5e1b083168443080c1104237840a08da929c09f24a50a76103829c8543081c15044a1871212821e8c38507a1137e2c184de89bb160c26e44db8b06136a16fc36305bd0b8e1b182e2854b081c152429f840e0a7a151c207054508e6102823887a70e141e943cf870a0f3a1e5c38507950f361c283cc884f0e1c2134429870e10a2252c3890949135e2c184d689b3160c26c437786be0dda2ccc57f0b314d9633992548a6b)) (q (ReplayFast.packedGroup 6 0x52c635086cca95f054411254758e3a51d2a29c89528a54b2e0ec87bf0f924b2aa56c0d703b252aea1894a98cb603daa2ec78703c25172a53c041018d52960278212a94718b411b54a18e321cfaa4fd49f16da157c67a549f8aae154c5ab549d8ec61b9437593270a61526e3b1929105c5523e2a7948ea93303543e08fcca92f11c4426c84d110d525614592b6a927044414e5491828a1372a47d31126464bbaa46c13b09b9522e2a793a8a9131634a43d3230e7906d611481b4a7af1df49eb548587120e1c297547584524bdca3a8300a9071a847aa5481883205cc299547d882251f2a3fc77b03b21914425c0b125e11a26344884aa8fb1d643ae947b8a66071c3f15479a7da0612a3bc7c9101d51d640587eaa7df056c38d93ef03094ea632293a8a8e7011c0635471913a224241fc47308e217bc41f840ca8df1834a35c89d1049511e0f59428a7e3142c2cb53b986c2511a61cc043260e00c261bd3230b1930ce06c82272889304602283a297e70cd4a324be18c5e1f8a58ec793270d21161de847c8887142c9754279908a09e45f080c318222c745f98443066e30ca5f0c84517c20a0c61c4be1a77230dc58e8bf3066e09e422186810c8a461c5f08656a7732c745f981e327714f362d785bf0d994de611a82310c5e4fc258ec27f108909e658e827926f14e36389831ca6f330444228443068230ce325918716ff0a0c32b427984f22c74221834126f109e658e8279088607740ed8c3725f62fca13cc537163a21149c69431186e158c619871906824f345f98279050a2dfca358c38a79b50d440e87c9279951ae322877b28c34dac7e6538d908a221c44688ad103e50d45f9827916fe3f349c6542590ca22129eec3bd09014b8611f90b29837091c82d4aab844e0c72422d4611556110c9708bf303be1dfc19b942501564fe49fa8b7f01ae306c23f93dd186e07ac422859b0f2630e4322918724af114432b4845a5c22fcc55581df066e1dfca1280ab27ea035c60d93f916fe11fc9ee8c3707fe020440e884528c214dc2b4925718214f769cd85530a7a4f746085425a5c22fcc19b8aab03be518422193b91f4230dc05a8be118214b86a3081e9284a4b8461b87970336166aa12d46103d22aac9708c370f2e166c2b48c11016a192c7ec82810cad4b86a358aab25c25092a36c7650d1d51a60dd8376a8c32aac58e80b1088651841a08bf31f420334a34946b850230e2a34c443155602c41a08fa128c22fcca038645186e461c3cb81f708b2166aa33c87311054d660f5856928512f860f584430ad2068498d816b17c230cc19393592305519604081850f922072a31c0d701ed518655581d9286a20743e487bf067250cc07b92cb16fe035c2af854b183630449da8c32a6f34de48c1545fa8360e62a2ec66301ae4bc2a2dc13b09bd50ae0ad942aa8b31fa4342416582ca059c018542b865e50aaa2bc51b09561ce2a2ac69f264d21264398848a8a7229c3425451875611ca970c78703c2510497092eea883199406a8881110e4b6c0a188ad25ee510407b544f8efe0cdc974544d8dc61dd2a25c401289319b423854478e420c6c352c6a50ee951163368258a88707a498d5441848a1a129dcc337277150fe306943d913a1f52a1dc81d1112164241fc83f0f9950e6392831ca86f035433292f0a86b0ce49e8543381aa03daa18c5570efa163aa17c339280950b60ad942b8e360c02a14c7930b35509e3128232a81f0e348d34c038bca49aa221c4430506300a93ac58324e930963bf93de98072aac221940f064230943c981eb18062fcc0ef859b0a6e15a42b28c1118661dfc38c864b27bf02049c1c73f26bf22e440b52e983be02d49fa4c259556309461b4fcb824a4f7a616c229060130966018bf303c20c849dc4c038502110a344c8650991110e61c942917e61e249748aab185a3044a07868903d60c84321938326be3f2c342816b116221142cd87590a66300c61283ff0156156422153918a024b429afcc3925d24d7c5555383a5d22aac6168c11281e1a2461c83210aca3f2c9afc66504ea2dfa974cc2d182230e4190877b0c8650a45f981df270530b6a0786890ad207ac9c88aab0186232c5f98c03a81e1a240f5827516fe165c61c83211f9a22c4459884f103e4e9c0d3808926be4ba42808c0318364e2c61653919872503c190939103be509c5f9539198721deca0786890ad20c84322942917e60d349d38169102e206c45c88ad0d0a4e443a68c3326b21cfaa14d42918714ef60b593bc8d1330dc61c8321285630442a9868917e64d060f1939a8d13190c2a98787281e0c841a28be10e364f649a0873f03462aac46688090d120c02a15cc371872503c190942b04fe2fcc0f1942d0a6e14f4619816b274e4e249c8542d97e6078c190939aa70b4e14342542b987230dc1908aab03c250a49dc8bf2a853503c1909427868a2f849c0942584e62dfa9a0c78726824bbaa11c1f10b3550861ff8470a82f02c4a0b541f80920e8aa0ec1ad27e9506e3ed882aa833196c2c8541781aa08a407b92f7282b4b6c3dc54138e3a100428e541181b211caa07cb1d06aa09fc139828115562dfc61c940d83b202c4a05c0d50cca1deca04c64525e1501e2ab939ea80b076c2ab939aa8071c9c29a415982b2060a9cfc1dd01624bbc9cf8887035a050c07b54018aea) (q (ReplayFast.packedGroup 6 0xd346c44de5854e373415782ab2a82382a6e6ce8d06c20d7caa58dcd04760d346f74d3f8faa2274a9c86ef0d9518de69f86371b360a9c74682b3057237aa31bcd3f2aee18dc7278e631b1e17bc1118d3907c200dc10587d5113a18346bec6f71c1d1acea1e86088c6f34fc3598e6d1bca18dc6d6803f1c56082c37b8d2f8faa2274a9c46379bca18dc6cd46b39a7e3aa41bd95770d66364c6fb8e7d03f600fcaac8e730d2a12c410587d30fb220a446e88c92b2e18ec44746b387b234bcaac86b31b5a3b0c01f84b10e23517c10546b3aab20d841b183650c6e368434a84b11daa0f641bd836106c60d94026801f004201641528d270b7e237411c88231afa07fcac64637807e07ec1ec85ef06f6082c38887d90faa20a444e8399072e54e430586b30c6e223a69fd57706c20d8c69f8ea91c0a0a9c697957b0042016415286a11cce39fc6a98db100723b64105557b9c0a0a9c697836106c60d9476ac2210b7237ce08882a49a5f55dc6f98df71b0200fc697888a9c0b0d841b28e8d1b02381476a85b7047e55ea697ced9044634ba76ac36106c60d94110801f047e55f2746c36106c60d9414f829d0b7200841104e299c52393c1f095889c5355dc1ec83e72b2934fe69f8e631bcb36ac76a82231a9655dc73d83db007e37947468431118620ac3ed820b055638a26f3c09b047137966f3823f1bc9356e2db85e9259e119c1d94d3f9ab634fcac75589844634e269fcd3f1a9f088c6a74d3fab3256241118d3eab13379c1119588ab330ffcac95597aaee0d8c1b285e90bde088402c8d3aab271da41b0877306c60d94ac985b70c62088400f8230ab2b088c69d559386c20d9411f82331a5b088c696558f9ab6562e1118d269ab7356c736d5771cd9356e6ad8d9aab0316dc1104ed980723b626adce571aca0f846ad88c29acb00dc2f783e100a20d941af882b104a1ed444e806f0c1603bc34082869ab700dc1b0835f1aca3abc21f8ed911160a9c157823f1ba2551c6ad4ed987c23a3e02895809bd30d841af888b047a0a9c1578d752a8e391a6b2cd651bce3a3c219954d1ae9379e1b083650c5e029c11c4d65887e10c46f3809b014e35926f3c36106ca08c26ecc82b0f6a01c2457cdbf2aee0d841b1836526ce16b42e585af0b6217942f18221009a007c01080590472562cac788af1b623b6411f8de8915f0d841b182a506ca08e44578d811b9a08fc70248af9cda3aa41be869704020f541b08365047217bcac9879d111e56344578de708ce18542138dd8ab271f4c6cd9591806e0acc445558d8bde0df4ac6558f9b7e4d9c1b283630b5a088400a83a2ab1b1e7444788af0c3a185c23384271d1d562e6a78d272b1308fc6965471a8e21832ac3c019105956163d18832a87f174ca1f888aab071774159820aab034aa4038557f8afa03640dc557d84623732abdc2331b9955e642d87d8aaef0d8c1b295758bfe01941104e2f9c5e55d476686f71d9555d637d86f91dad38be7118e290dea38baab9c5b7003e0882ab8c623258955be1f683a6aadb1f6c105556b808e066c9c755698bde0ebaab3c51f25895596265956380b60f42ab0c0950c3a1032aafc5e52525557622b882caab71a7c363555986c20d8caabc11d0d560a92aaac6230ca10e9602283a4aaa70124416555188ae0e92aa7c7f311bd55361b083652a7d552e1b08365284d55260a8870aaa8f06641a5554583364902aa1c69f0d9d2c265858327161155061b0835f069954fe04d8230aa7b0f842f78051076954ee2f283a6aa730f642f79314aa6f1a3ca9ac36506be0a1aa99c4cb264d54c634c810b092954be3b0876f0e1d54b62f2952b87e20e9aa94c6c1114a1f5aa93c6970d81549634f932eaa470ccc1b4552186b21c6c44a551faa3e2f8c1938bd6aa3f0ca41998c5eaa3b0c9c09986d905160ba416a83690ffa2052a8dc78927eb077c9fa5519903e237aa8bcb0d065e2f5aa8ac1e303c22b0a352c6a90d49544e38d873eaa231e4c9dd550f83e204ec2cc875b09b9543636a84ed0df9542e3328686aa1307d42ce544981b25122a83c53d0e321df40ee9431067e521aa4bc1e101ae525c2c855058186079c0d0550387c64c52a80c0370bba0ae4a7fc07129fb4aa410554fb809e00e40388395a5c60e52a7cc1750e4e14c2a44c77d291153de06d80dd006153d69d18370a9e7056c38d82fea9e307dc46554ef8efa14f42c754ed8a7610048fa54eb8f165392a74c1e128c5539e2f18652a9cb07842c854e38db204cc16b542d868208a4a1654e18aae0612a6fc80b11b553762ef8398a7df0cbc9f754dba4ba00c414982e2a9b307740ae853f25ab4b542c64cf38c8a192c67954d7a9ae455437c923aa9af1bd437d9158a9ab19143a154d3828a137aa68c71927ad480636a86fea3573ebc47191ab087e4802a67c11b022e075a988c7190a864c42a66c77f0e32151c9ef54cb86c205a40eb53dd81d219cc9ee54c982d20c7203cc0210046009400f81e7018601e406e8102882f05ac20b8532a98f08541384be1846a19d45f053a183c620549d054c58cfa03ac24053b782ce03949db54c386464fa611493e8a9830a9ca49900ca97f0c04a5d8080a97b078c11483230e3a058c9d083012977202c40b54b9813652daa37d46f072d52de3128234a96b078c9d054b390120c0255ac2e91569) (ReplayFast.packedGroup 6 0x5292727c5ef07c21832725d23b20f2092c7f64e458276136271bc43f072d38ce37594d29c570f2c1e9805b07f938a601d80371dc1386e16194b09c271a7c707c51f265d38162ef8dfd807e082a6fbc5dd0d2e082c14687f50fa51ea6a1a87a9102937be0ed94649bd3042c34c84969bcf55fc44c4de58bc21b3a6f0c5e12a85231e40f88c68ff3113cab347d1851e1fe43e84dd98f0a1bfc463881f06e1375e3c283709aa716fc36346379b3618dc6a94dab803e032a6bbc019004e03226b7c4c9075612026a9cdab1cc60d8c1b09493054e00fc6a9956d1175354e01f836306c2524c15f82a71aa616c42df92512ab2375c6b78d771abe12c4399820b1aea1f64414839b085a19626ebc36306c2524c15f8d530b7e49446e98dd71bb23b5c6f28dcf0df205446f04de5847639126edc5b11bdd37661b083651bcd375eaac836324a2375c01f836129260afc1538d530b7e1a443b481c904161f64414839b0d8210b47258dd90a623b4c962842f1d2137660cd83610ec21dbc1af95492651375e6eb8ec7095205447664dd7896e12c40a88ebc9ba7100c6dfc20d044936c602780709b5755641b083631cae00fc9288d5329261a44153888b0fae229474a8eb71c3612c46d3c6f70d81350e03482249a5b1144ab84d238a2a1032201cd9b1b7e100c01f80371a465622201cdbf17ae369c6968d9b1d52174c201842d1d5e37f46ed8e8d047a0a9c6b4888b08ae088c3ec8e571a8620a41f383969b4f366c6df823f17ae376a6a7c3e1254534b66cd8dbf17ae34b46b48d39847a376a696cd9b1a7236fc5eb840308ae3abc11f8dda9a47366c2018dbf1a5a348c22b844b2b26353a696cdbf17ae366c11e8d2c9b4b1bec3064d399b7e088c69c4d65a836222a69ccda51cae36fc6cd8ea90ba6100c21695771a720e5c6a1882b0fb636fc5eb8da51b363aa42e995771aca222c6eb8de5047e37a2691cdbf0446348a6d2cdbf0446366c01b8d429b430fec9354d978ee61d84a9b4d938bde182a6c7c01524d5360634f93249afb082ca0d83969ab71a7c2e44d558b7e08e26a5c2b9041534ee01c8dd89a730f641f38d3a9a6716dc32c4bd786c20d8c1b288dd846655cc11848af8f664a8a201c8af080618de31b85d30ba2363a31bce630bbe36aa201cea91b7e22bc20186371bca55dc3b083630ede0d9446e86ef0e1217846998e4f1b022f5c1f085b71a7201641104d33807e082c69787d5113a34cc1f38d5b0c2134ceabb836306ca565c69d860900b21a046a548dd9b7e22bc20186371bca23746aa803f04161f5444e8d3307ce55dc1b183651afa17a42f782211c260134a804d7d87ce4c5437b8e1a9a6718dc6f28403007e082c3ea889d2aee0d8c1b295971a66016411085ad0b6e35f434086549afb182430586f707b2384a699c6af2aee34ec6998d2e9aab36fc4578d7d1aaa082a6becdbf2aee22bc72785ef0faa22746c98d7d0c11364e3ea889d1b7e55dc4578e4f0bde0d8c1b286811afa18341f08d3900b2349c1104bd7aaee393c2f78bd70ca21f54340889d0c1123766df88af2aee38a446e4d819b7e55dc4578e4f0bde2f5c3ea889d0c16356e340865697af0d8c1b2820b006e34e432c80592b0123766df88af08062f5c31b8de511ba228c3ed820b007e399caa582c51ba608ec71948dd9b7e22bcabb88dd1c9e17bc3058dbf115e18dc73386810bc21b1c2df86509aab00dcac448dd9b7e22bc31b95771aaa237473f4d278b5a349a6aacdbf115e18dc6f28403007e082c3ec87b32546088c6a14d5386c20d8c6f94d4b8442349e2db8650880718dc6c78d531b56100cabb8d931b0a23746d886f72a71100eabb8d931b560f6444d88a10f3a20a42018da71a4e36c425c8399072600f4939842f1aaa119c6cb8623259d349eabb8d9306c60d9492582030bc2349c1cc8397095a10bc21e8da11b2e355434f81130c46027402385c9006201346ad4d278072562a201cdab114220a444d84031b6223762f08df688071e74abb8d9307b217bc1bd876903920d8c1b2840311ba0e641c98d27000200f49398059076a35541108d85097e16e46ad86f7264e365c29a84011a21100e3ce837b096212dc6d08da52ab236041008697111e100c4618d4a880755dc6c9836306ca381411085b9264e4cbc25f851f075e100c6cb4e058c26013400f83b308ce100c2138d969bef1b1c6f7c5bf0cb137ae2f086c69aa71bbcabb8d931b56562c01c92709a7f147c24f4bd78c6e3794abb87610ede2f5c6c78dab1b260f6469f86cb0dde1c3c2878bf517f20e449388d4b82a2349a69fcdab1b62373413c86f71b092f5e31b8de52aee1d843b78bd71a7e39ec73f87092aee09e437b8e129a7f34fc6a98ed7007e082c3ec87b3105237ac1ed83d71a9605447654deb873212dc76581512546352a6e6c7610ede1c22697c03f1a5e082a6a9c3d9007e1d843b7870904f2088c6f58d339aa61bdc6994d3f8ec21dbc7318e671c1e1c2437b827897af18dc6f28def1a7e2f5c1ed8051007e53fa5ebc0691b9a3794abb8e7b07ce552c6eb95771c262f5caa08e3697af0d841b1835f05f62f545e48bd705da0fe428782789a7f55dc6fb8d3f2b2937de1118d4a9a7f37bc01f8d3f041537beabb8e4f1cc6562401b83e11bd70144a7f4de5854e3a346f28d811b0a0a9c1b0835f0552)))) (q (q (ReplayFast.packedGroup 6 0xf2a695c04b1b4103c62f785f11a56371c6b18d591ae6371469e84a7095212ac6e480f12abe372a69ec5f10bde35cc6e28db71b2a358c6ac80471a56371c2cf85a50afe160438880f125be36ec70a8dcb1a7a22d445d88530fb6082c00284970a2a55246e44e17833615b270ac1d1038617949358dfb811a0552388c03f07c61c426e2c5830b0a37149a88e749a7b167c2d28da69a5717c42f7859f0bd236540a88d2b006e082c3ec87b31ce2160c2c283cb25da0f5402680709a57160c2c28d3d26a234aa6dbc5830b0a38549a88db69ab3160c2c28d589be300fc3884d958b0616146ca4d259ac63ab42c08d731a4a368c6ab8d2d29be54dc6cc8d911b52174421784ad0726208c42995711d12360a6b8c09b0469349669282a71be235c4a9b8e2705560ad470192a71c8535c66b1958d1ae137c66928ead0ba6358c2c095992b3634b47008df11caa00fc2568399104a227470b8dbb054e174c155860d1bf61bbca414e01854e35cc71082ab056a38049538e409be31454acc8d250b0616042c28df11cc23a54668959f26a24f0c72d8dc31a8e10bca7d559f9d42130473853c38b0616149944e95854e160c2c283f31c5616e43af876d0e1e3d52730c4ad1cc137c6acc85811d2a332c2568e5a9bdb37b415582b51be13a562c1858502a23a1e1fb8e0da6a208926f6ce0d055e37b2730c4a71cc13586256842f1d29349675685d31ae6358c2c08d61007e34941058d2d0fb220a41cb8399085a4f0c74384ad1d4953fe01b804f29fd35866b1959f2b323582acfd4df1cb5567604683f69d8305441fb4e879d8210bc743559b9a4a3582acccd6329be35b2aa8c5e300925542acbc5810b0a02742155595809249aa96fc5810b0a112c96f559387ba0f64730558f9ac635b2ac6cd252962358269dcd3b1185562e150831e8fa3042c34c87d0aafb0a0c3294d639ac6367aa81c54b28d7155c68654198f96237a937d46b26293afe1f1950328d60e5a757c03524e139ae34a86c09ac7358c262823d1bbd1ec62f087b09c6b042c1474d7f87ce230a6b1cd631afe3aca6f1c2b904f136e60278db89aff092c6cf4d639bc652c46b1803b1d5d358e2bf85811ac638d49378d731b463ab4a588ebf1b1a09046bf94191cd636cc41384b10d2a2294abe833d0d8155f637b8d86a83318943b381cb0bc23a24329831b04ee08ca937c57f0b02091c2b7819d1c7d3b462f8860a9d9f15fc2c08d629c6b52c42bf85811b22091c6b18e349d7f174c2e88d909d5f00f46c84e938c4a08da735ceaf1cd63a1c2588e929cd73ab43af876d0e1239aa757d4651d0936562f885ef1af735ec9a88d949d131a841618de49cd710cc74483971cd60f5499f4e8988660f8c1cb4e6b9cc23a247678ebf096251926f1cd731d32378c7528e6b095e3aea73bc75f0eda1c2499f4e6b9bc63a9474285151cee378c7568ebb0dee387a6ddc5830b0a17c42f78dbb26a239aa6a4c1511a9139466b98e989b730f9c69d417ba83203e2078c5830b0a17c42f78db926a23942036c17b01e201b2740d26f116d39de3af876d0e1239da72fcd731cbd39de2c08d109b8f160c2c28dc726a239da6e5c5830b0a372c9a88e809d1714546884e7982220a8a6e4c5830b0a17c42f78dc926a239e26f1c0ab2afa3a2c22e8da9049608f47688de30bc23a42745ce8b259e1d9cac5958d1d3212b4757558d886e4b3c3b3857f0b02397c28a8eaf0a9e33c2ac5c0ab08b956263128652ab034dec3424e8ba59e02ac7438e8b1caa10f4256845d0afe1604674853d19d555f6abe8e851d4a4b3c74c9581094e3a82ac0c5150afe160468685831a0e1d7c3b68ea109d61c3c688557daafa367c1238e3eaafb1794025926b2af70b14ab9c50f0d9555c628a8de8aadb1a8408882c30545225e37e88c1112d0ece02985f50765557602485e32ab9559e99d8700800710c430a88570f4620ec413840d00062322aacc57f0b02552622a856aaa83185421a8515080d534e2c1858529a534ce2d68d32aa6f15fc2c084590ad5537e22b9362a9a7016c1f683cca963114ca52c5e326cd5196219839a898b16042c284c3814e18bc215446b898a130c235846925f1517e00f80c6a88b0c0c1a6541d887a0e6a3dbc2e305ca0a5410e85c88f631a8436740b981b25112036c06d01721edc3d853dfa6f61a1a9e2c71d29be52529cad39510354cb63da92a29ae7160c2c08d669a4b34946b952cf8d3e4cb26b3c1130941358e0ce856e9a4b359c9e28d250ba20e5c41588250fb622749678d5d0dde1bdc6bc86cb054e082c6ab4d599ac64d446ac53c5807e355a6b3c42d278a359c9e18d70a78b16042c2862308454f0e2bf85810ad534962c1858507aa0f9c1ec8d251ac64ca602d83cca59f17442c185852a72358c9a88d590be218341ea83e7079a016c6924d67885e10f46b352c58efa1d0a939c55f016607643bd8339283a51925aec53d16b9492e393817506393b5e3bf871927bd3b5603293c49da71e343874ecda8d6182a765c1bb2785084602982109a47024c21b8d229d8f08f478345a78b4e125a761c5bf046d3af61258ef49d6f1dac3474eaf890a14dc2968515086e33a274ac51519d13a4631286589d1b097ca5b4e7f8c5e10a273ec56b02d615d273dc16b0a6939ce12f82349cdb17c402782109ccf0c0c1514e638be2) (q (ReplayFast.packedGroup 6 0x1aecaf84689875a1b64344560382d6159c2995601901250b29e2c579278957fe19d87790d76192c2af818727da1d0aafec7bf101d57ee3c18590abf30a4494d42e7a19a0f9c85e4145828a0b9a962cc37258957de09984c6abeb1d743b58708a78b0d6c9e255f3a686163aaf8c73b0e961bfaaf7cfd70dee3f6aaf6cee51fae0f9c7d855eb8efa153c2c646898d1211caaf4c33522c5389e71391b88f3f0714173406f80de1ebc3cf55e783ba4e4e1959392abcb14cc296816f2649578e3c38590abc31e1c2c455dfa6a20fda16bc7ff05ad3fa60d884729e6b3fa479a54fd9dea40ec1f3905c80d753f403555dd8bde50faaedc03f0735573eae78f44988f311c64582ed19c557660ba816d0949575e0a282e4abab13fc38755d39e8a487c1f091e0aba312c486355cfa36e0f6c8f055cd83c213d42c8865b01e908462fa8210ab97049ca3955c9a2463c341ed9130ab8f0f7c8ef55b3823256caae2c873102d06260ae94792941061e0c381a3031150662bb941927f1570e29a856eab832ab41758a9a98a3345c65282ed18a156fe3fe94e29ccf0b0473355bd88aa0e8a0c8c099032156ee02b84deab73191467655678f06559aadbc175063d552697180749e9f55241104f359e9e3cd479455b582ea05ac1a944d180c613441e855b3860a0a8aa2fc01528bd56c683082ad201d06460c880c6906b1f8441a92ac88e310e423855af90321ffca7155ad8a025232ad5c75d0ed61b1438455a9861208daad3c3ad0991569608882a0ab47067c06655a1a6964af4410559f8dee48daacdc027018d559e27a95670b21566610a82e4ab2f08549ed55938dae1c0299dd33b0b21563635d82ef223d09ae135867eab0f026c065557f8082032aab8c05b079d3b367668396aa93007c11a5537814608d2a70c26b04651f461c087d09d7f174475f4da78b9e369a6a8c5391aa11c462e887109bef0acc6fb54d18a7a5342697c5d11a5d53563bd94d4a7f30774a705381865a4e02703c1df27f1069627581a49c07381c7014e01823238026dbc1e11b6d543e07f94a6a9f717843295465807a5192a0ec03d283953ce1ae957ea8970364a25541382c6504aa48c1df2865501e1a09406a73707849cd537f8a8a4dfa9e1c5df278539060a08e40a9070cd49d64e29807e38a2a1ac5012a1d50c619794f2882f159c20b53fb83b650d29dec1dd28614e460f8939091c3159c9de48cb86f623820f9c1f3119520863c58820a5cb038497253c3807e0e5a99fc5ef0be2422a976d2ed064e0ce449752ed938a0cbc49852df840e0814953c34d06aa45ee0b4831e9aff17446bf515d8092112c9c74f238a3e10a276cc10d02593b0602185e507da49aa6fec5d11bf93af6375949085ab1b5c16a4eb38aca511a74ac58f109a11ca742c16b0a6139d60f585969cab1c7c72a4e6180c60f3272ac16b0936159c2984e498bee0f3a721c05f03ad390610d82e483cf079c06e81d69c7338e47208e0707c246d2720ce031e4938e671c8e031e4538e670391a09c5b0f648244e27a3c60f649104e159dca3af47a24e0787ce0f6c8ef4e039e860f647994e01839607246fcc6a50545377e2c280e103ad34c62758d309b97372c21d843122f5372e8b2843522b90af614582bc9b8f198c06b881d10361efc42788ad27f603e26e1c6750b9136ee2b1841128fa166c0dd81bf0a661d943f14db781aa52a49774bf383ba1e2c5f94c698f1631a26d7c6450ef61a126d4c0d70cc611ca6ccc1f70f2e16626b6c09b046d07a60f483769aa3138c47294670b1535260ee81829a830784a774d318f064802683c4a10b62561a5aec6970519003eac78b5d259e003c6db955f25be3a946838e990a2a3a12683ce990b06160426084a71a0d003e0078ea096bb36dc1d5800f1ae6370c5ae822307f12d763b6875f0e1e564c75085831c3e1bec6e38cd6801f003c5ae8e5a9a4b06649984b5d9b6e2d741f08d251d66358c6e18d9f1ada1794025926b047e09246ef8e3f10fe0b142df850f0d992d76a968d46932f2d745af400f801e563a244cd631ab90ed62f09588801f36dc00785d11ae6368c01f8e0104163b646a4400f9b6e0f6400784891a4a36bc71683b505560ad470392a71c9112362f08f550b7e194a244c00f1b6e0a9c1dac3d90ba234946d7803f04161f643d9815125463542007cdb7001e367c1ec85d107160eac078803f0732209444e860d0dde3b0499f400f9b6e12b402383b5001e0a9c244848d1c4e0aac15a8e031b76390a246c2a7008e3b3c0cd92651bd9122615380471b0e36a4767819b1b1a04b415481111b050ed601c803f02a234a2007c4ad07b217441be80f10b0235046cc879d0912223c00781fb04020ed46c184870586265a244c3d901e2160c2c08489091a1a641da8c2700a20b0c0a88d309b3315fc2c087d31046082c1cb8da9085a385a6a0c5d10c261854acb8d9904163b640a88d408b4f14542d38d229b9300041cc4dc789823a626e2c6ef24e135ee2c185851af536ee0cc92649b6f16142c18dc326a239c26c7cd8f079936d604d80ff1b430664a394d9587aa49aa6acc1d103860552078c5ef0be203c40e885830eda16146db8da11b9636541558d5926a20b949288db49ab303c415385ef0be2358c6ac8d9505560ad46fc92a71c71368607882b91b2934f62c1858507d6) (ReplayFast.packedGroup 6 0x78c95d84f52875069e19182290f1219949d38259034e06b4a5f53a78fd64b6c40588150602068c9d356ff909e1fc2007c00f1d595bf60f8850d2df71e3c94153f38f124fcc1b556f9a46a0f848f456f7a2460f8c8a041a58a720692135c62904d55b462ef96d0a82319b4a0854e18c525382b70c03711150a563728294abaf1bacaeb44178e46105a235c57d08d501b601a806cab77016cadd4cd3adc2334c67084e319ad5bd68a18f97087e448ab79c24b1ff15bc67cb90a9047a407ab60cf592d81334eb7084f119a55b866668ccf09d633229c7d3eb2dc23f6411e905e9ef3113c9c74f5f9ebe092c1228ffc9ebf3de411f8f6094b329645318487149d3d667ac8f5ea1bb41dc86e8fea9eb3093412182491eb13d7eb6b8f5f047e3ddab6bc24b2dad5bbeb7791a107ba46d2724c05b1c915bbe1eb83e323bd5bb61dc8ebcadd74c6422e56e98bc60e9a217c42f1f9115262a485551a195b9e11e90b29afb177c01f8d7cadcb2e3c5ce832515fd5b8e648833516995ac604e8451019d4f9e9f396b0adbf5b7cb6d56e1a7d6433aac0c7872b0257829bec78726fa1a129c4d3892d6509ae2fc826aadbf3fe41228f5ca7d75b7c11f93eaadbf3d941229000adbb174c1f0805125555b6e8138f9d047a42aab6bc245049a3fea76ed6d71db94f9e9f39003048a3d9ab6cc24504964002b6bc24504963bb2b58d0d51fca08f48364ee7a7124e9a771cee307b23b9a9c4d3892d613d367d1902f047a42d23d2c4b9095a3d32029c0530f495b562549066ada7176c83c56d18bae174483b51d18ba617642ef91d0ad9f417c2189052ad9b014c0fe80950f49334e2738cd2ad8b516c28855c1864a5b12782d1231e1a0f9c8a042e785ce3c12aa4cf19230a0f9c8af4edd9dba08fc76d50dd847a4372763cee91d8e3bea9f3c23f27cd4aae01b92ab041548de82290c1047645a2917d25b02a9489e46180392a91471e11d9192a37f489c8e391d5095646fa913d227095212dc9175227a46e12c491346ab8d565702780c5d90415359678f919d206a45a401c8d651afd3bbe780823f1ddd4eb6853823f20394e563c4939527595b2e28292d0ad9314fc67456c789e22d32b62c15b1bdd5b0e2889304a2ab455412590249f4f3e9c1259032ad833ea485c823d20695afe7ec91870482433ab5ec32b18c15aee00d8029019d5ae6af1860727bd5ade3038686ad6b057429f8d48ad671e241b856b18f121a129bdd37b0d055abea1d92baad5b0f6c7e156ab840608929c2c78727095aa60f196a78f16164495e94b4ad4b17c4a1f56a3817a030492e47b7ac721edab50c1bd039a040a388c4b70e215a7e1c2838307e95a7638c815d0a96146a99dc16f280146b62199138a3571afca444d318f0613ac99d8d3085ff07140e680a924b50b5616a81ab05fd3ebe35c84f10a9e5222471cfaf2356238c220843d23595a6e1948c60ad33014c1095379a6f250aa9e4c56527915a5e35d92018ef2077c1779523118f231c9005695a2821bd48a25693a27a485c37b921298cb1c64632569183c61642b47c8b90e7103d69b980f4ab8304742524b85a372478c1ed8f4696e30bbc1768b70956b0ba45c24a97952e57045664a97956a0bbc1768a96956b2ad413c568d8ade116ab2ac2912caa0c6aab3c1e12acd5a2e0f59282ad130ef4033568786522ca271ac6971c695a1606c825cad070f646c9514da26645341ec9126986f155c61b56818b7a170c33f567f8f0a0db28bccfa322f210cc8b1567d8bee0f4ab3dc6a1054159e6070847cacef3cfc8ed83e12425536e72094daaceb2ffc29e8bfcace73cfc8d883e7242559c62fb83caacdf008c00f801504364974033562589ae5892624c2ef1891597e3c2878919c55976b2e965f09da139c6414ba989ea13ac5d4566d89ea13ac642565b933e5636199958c8ee31dcc3b287710eba596a8f5d1eb07b6472ab35c099012e075ab34c015002e03b2b33c05f079d3fa636a83ad1fd21322b32c6290469598e1fb83fd0a0a0f4ab30c0a303ad597e64684e5194d59766558c8509e6327ab2dd32b044159660908030acaf062c0675655838a0b8ab29c6bb0d722c4ab28c205040e27dcadb89c4a6f31b44a8952b1a9f24de495852d58aae4b52b27c629046557fe20091f8a58302dcaff42fd83ba056caf192c105f9593671583f2ac971434a845649909e2072b23c3ad0b222134a085645811204e493f564382225512b20c1db06720da4463962eac7f1de435c9636ac7b15f4a09871d2c6154de18c95370635582e2ae960aa62f1de40ee9316ac77187c32956398406081c1705317867e155c35d93170b1958dea90871b065e58d6466873cac6715ec9bf87192c6321cc46d4dc38cf2370ab17c7790d721bfab16c01d0056033ab15c569277558a6ad69571272156fe10b8066917f56fc45f56278eba1dac287870e89af0e241c284d6852b0a549fe5625827e1372b11c4f3194558862868ed2ac3f05ac25256158efa5852b0ec3270e36586e35c873cac3303b40eb4a7783ba29dab0bc6bf097558562a98588a62f221444188c111721bfc3a59316ac27027c11a5611a64a14d2b07d21323620f648ed48499092512a344c0d902661a22b06c71902ba582e39e93ed03055826b028bbf2c0f1afc13c56058d761ae45bc4c37986e544aaf8c8c11172))) (q (ReplayFast.packedGroup 6 0x37eac03c6e127b503ee0ef8335016203eab87c6d509da5c3ac02c33f0d761d0a0c4c54b0311600e3c897bcb00316bc2df86ce96132c241998329164d507625c941caa8f0d841af9546a8432074427866301ae508406b881d10361efc45680f72e8a02ac3198460a89b160ca2657ff8aa64f5abfec6a505495dfe8068278a6b70434096814926b55cee021977e8e031e0440c881b118222b4b9d8700aff7071418d57f98b1a12f442f8882afef1dfc0ae854b1bdd5fd606b951aafe71914b8157f18a6e53c2bf7c5ad0b721b3abf6c0ab28b94dee9bd92ee857b0ca415e57eb8f2207a2bc6c4512f195fa63c1858eacc308c404f9660afcf1b8438753df8cca1e1c9ef973cafcb1e1ca20973ca82f0764a0b57e38a42127ababd6072ead5f863558e32afbf372c8c357dd885a0e0cb8392c6aedf042cbb7536da6da414abedc62308515f662e185b50cb146b68d69122ae671174b998464afaf09347ae57d58d56549416356d38ba25b4a21fc43f20bd3f7e25484b71fbd5c1e2e085b30ca1430610297069f771b84171429385260b7a7afcf5f2182411411e8fbaabe3073c0e08154aaab010c76c818f252d1a263368688a58b2d342ab8cea80a707f402947fd8efe0bbc1b488192be2205a3fdc77d2589125e34a849685ab178caaa42bd8d761c6c14582eb05aa1fec15e42d58ffa202416a57d3ae7a4af4b5948738a862392431c87310c55f461a492fa82df05cc0b757cf84460fda1fac08d07e95f36bdd873aa8f351e439e57cb811a0ff2b3fc73d26be59fabe4c47b2f6e1f8a20ec71f0b92107429957c7918258bab20c2ed2c815f1634e869f1d095efe0ba872309465efabe1c82d258d5f060ba97bf8e4e0c6abdec1ef06ed5eee46c881f01014b2636f850325915e9ebd383f2af7316d42e386c6af430e1c2f097a0ae871d743ad9742af4f5e9c416416f82de00c2bdbc1c708ee14d2bdac1f10b394e0e9c1836caf6707c494144df88f611f43b581cd09bd5ec63b187590e11500e061845c8e4705d4a01471f8e3e1c8c2e457af8ce61f8abd6c0e109015eae025926aaf53132c28f8f230b7e127abd3c04507f55e963c78594af471884311852c99ff1bd467f57a18c461722bcfc03d2f0220dc1cb579d8d161dd2ab2c3ef2ac902562be8579012a1874207579b84a655d2bccc6732f2f1e3434757958f1a5e4e36f8706af2311dcb33578f87da0e8a435c86b09f15dd60239774af1b0274bc5c04701955e2604e80caaf0315f42bc9780af0f15e42bd869509214dc604c9296919315e42bd84b10d2a23249b88490af0b025c04e87e2880f15f42bc8615080d55a62be857b2ad15e0e43684f8af03024c2044d9580963652bbfc11300615df63ce953caef71e4c96b577980a20ec2bbbc04b0bc61124416577583325ac2bb8c0472ee15dce34c8498aee3066c7bc576f8d320a32bb6c6fb07d21842bb5c02104360a7293fc523094a1284371948c80ef01dc93f55e38c2a1032a12c50700e91326af1942509914c263399309296d5bfe06c96feaed30d8c37087749cff029c73f575f80ca5d7abb3c1f10b2d5d9636f8708aec71e4c339859b037e1202bb0c01b0052032a921d24304413f067da8fc107b23f8abafc5ff079d528e18594a2aebb581c5fc86bb199d5d6eb038a510d76264ab03c6b92c0d1a8e35386a30ee95d66257903ca0cb12c48325757980e1aec67746d18da20c02baac7790e3650ac368873caea71a7434d8774918f077c3c288c706e15d460ec834101620612ba7c7190a861ce2ba6c1df066e0202425c1d910955ad60ef83230101521e3be854f0d7e1c6ca438588a6ef03649bb4e2586725ad2711ce251c46075ab57c1e32d5d5d2e36e86db0b915d263128d6cae8f1e44a5f57458cc61a12ba0c1df2e81451e8a391510962449aba1c3b9259207342405741a9ea03e2b9fc6e12b2d5c9614380eb0cfa5c92b9ec78729c95cee3a986869c5f38bc13c573989aa018c1e840758dbe1372039c075000201cab9bc34729915cd63c785090b295cce311842aae6317ec3ba572f88c21174b96c5e324d55cae2769712ae5319f4b3845998f1e14342cc5727824a047c1b2934f03ae059c7e55707840609c20f9c56903d6166c3ae970d03e64d64b889706ae4b11fc98c8270ae0f142c280836503d615fc08f8149024a0544b55934f2996075c0b38031042e56fc1389707263211fab91c1df1dcd56fe03d95beae33017c1e65717a9024cbab15c6652d6d07ceb8b856926b207acb90962b03e61d64093971900f2022476581030342036c96f8fcaae4315a49ac94f1050d5c7e0ef8080ae3b077c3c48dc701011fa6332825b0fd25ade3c096b6adff19b4a2496ff04b55c6e2a184872459553e2be835d0cda553c12d5719870e0e0c2e085b30ca6118ab8bc56929e25c5ab89c6630f02181c34388ab11622194b895717ae1a030c05f93590afe0a1c1b2814902a24a34b8ac26504495c4e4278fe89aa717846a98652ae230e1c1c185c10b66194c22d570f8c0e1c02b86c5691ce95c2e19e833717c5569e3318ee6a7a71b5427695a681f74f4c07d57098b5a16dc3295707ace23b541e58e61079a16dc02f94cb046e09c2b82c3cb07a2017c3f1570383b20d040588188ae03012c1d144238c56108ab5cc6210ca552fe1a481e8a8771e04b5c53a78f0a) (q (ReplayFast.packedGroup 6 0xe242bb81dd0aae22f42c6888111122264a90985a93cf04c44b08385070e1974336847b13d922f6c3584eb13ce61b44fa448badfa28042ab81dd0efa0e1c1c489f1117a1c8c4e3815b065e122c4fa84e32686163245ec9f12dfa28041c489f9117a4e2c4fa48bd8aae07743be84e326fe519c2c64849b11a5c1c45e93e312062124b258a0890936234b83988b13da21244f88389070e1c8c4e3813112c219b42be89e90abe26acb1f53e387120e1cc469707311627b44248723138e04c44b080d913d2157c0ec80b327c522f6c469707070a0e1cc308a0103ba1df44f4855f026225841c3838913da163c4408883108e1f1445c944b289227e439189c7272610e4c32484993f227a42af813112c2100442488bcb11b27a40bc8383070e58b6b1692c6b1170e141c39860b113022c1fb540f93d20e0c1c3940f13cd04c613a813080a718540295887870a0e242bb857b0afa28ec51985011c8962161c283890a021362509c387071227243918a12afe729ac52f877b2fe5620e4df8e3314ad620671989b0b0ff1914a8948f591ea463448a587db0fa29b43c38a70b0fb1e043c18a6a826309cc098587b925a38cc4a05013a0ea404c1569022b0f3198c9c24945928a152c2ab8a5e928b252429e8944b0ef61dc2ae8557149561de49f854f12914f8e9f180b3272561d62d985c10cb21a3a4d5c38507121b5c36a89ab1c6627d2c39d18d13f161c614882c6b0df159c4fc89f10d725d3ac35c4ef13e104c613b8130a7674d640158383003a0e1c063845c91db1afcb054131826227a447689e727660e344f848ed91da60fe1c18385011a142c1fc54978aca46329d9c9e9140a16cc2e083830caa191c8db48ed826227a4481848313da28141c18a010f0e23b432393b291db240c0f0866313ce23b4504943b89ea50ea476c90313ce21344fa848b87124e2a098ca05090627b44818383070a60fc034986b026238e44f3413180d204c4287969e82630f54500878703c2198c4768379141261b44fa86d509d61644a4b88851102221c4328847028636a4a748051012600d403887ad13e21e6c098848b098d61b61c283890276141426c586b890627b4502866301ae07cca3f8932b0cf07c42cc583f890627b450286631206035cc1f8a0130ce03e43df9869916236bac33c1d903e624cac32c32f2a25618e2b3918cb0bb190c34244838cfa120ac2dc9c70e321c8c4fc583f81ae078407c8143110e4bbc6a093bd0a6e27e48c6893289070e141c380eb09055f7e1c1838924494a160a8870ca44b48948e184b1246146661c484ef09e61394536938b14ad43668399199216e08fc8185073a1b24a1483950d98476092486c56b58f1653ac95e96b4a31b05aca424dcb87c2469213dc93f1b96292ca23827b2fbe0e0c1c3845d2e0d372e13d8dcb02d6291c8c6890f07060e1c22e8a210a7602d47ea57df87060e1c23188e31441463613d8dcb02d6291c0b489d5231a09fc4f8518d87060e1ca5e896d04fa11742d985c107060e1cc1f8a2084f7372c0b58a4702d227540e397df149609ec4f8918d121e030c510853b0646460a8c6c78b0156463419193f484f75f7c52580ab1b9605a44ea8385070e616c487985d04f625b4114985f14626186339847ab0bf53a4a0a80b8b0bb372c0e3985b121e4634bef8a4b03c202ac0b58a4707060e141c38a4f0f0e11f451894ed0cc6288422d863325e1616ebef8a4b1b9605ac52385b30b820a140618a4f14421954323853b24355f7e6e5816913aa16cc2e0985b2a22030c51086552fbe53c44f857df87060e1c19197deb0b7372c055816913aa071c48794f113e24634a238a4f064e546a8c6c385070e035406b918cb0b34d64b884dcb9b96049c4c9528781d64a1ac2bc31d0eb252fac2ac63308b561464da8e3314854636518928712d9372e19e85c5054e16cc36794851b96292c0f581f30b325d6c8c64dcb8b8a0a9c2d986cf290a291c01585c107060e1c29e919b2eb661448cc8dcb144254144879031275208fc52790b730a709dc11a58518efa14f438c86330e7e40c446c82b9103e2084c0189f0ac6b1c649bf87790d7221c4b1a57958a065e52c27c1e5299561362ae8b52b0970c9c7d75849a28a418415a9188b08f13d42778ca6ac47588c6575845889a1f8ac21c6c50e19610609c82e50bf61bacab1583f8caa238ac1ec50125d557ce0ee853f2be560ee1939512b073155c0ee93d6b05319cc7244d5b870a0efc6ad9828b06f187c3108774ac3359acb0c411d823a4a3ac1ac43122715a2e3c7968aada31dac3ae870e8843039421051d1a3a25b4482285cd208560ce83586f720dd567eacf9232b0631e44bf3572783ca5c9ac17d125095644ba7eecfdf1fba12c47f3582d833a04b2c15c5fb0dbe0f4ac14c6df09b5609e99d8570b04b32542788c90b04717442f88ecca04b409437a9028a3e747cc2198fd2884310843f14df18bbe37c2c10d2bf253559f6339967cb03f0384bd7538b82761b7c28384da909b035c274938b109a5cf2c0ec1dd0a7e163ac0dd6e7205957ee0f095fab033121498741458dd60512937c3e724de35fac0bc5f11b49123e02883810f3a1e6c247953cb02b17fc94d8220b02718ac29284288c5f029c3178234b0231a8c252580f85f20d42c06c5e50d9d602e34f98098a3e12926fdc1f10272) (ReplayFast.packedGroup 6 0xe141c489b31c6628ca0afc15f26dd592e1408652ac8b0e141c489591c6625bab1fc38507121b5436b987aac670c5c18c81bb0eb20dda6f3c66d1bcd58865298e33137557feb478882abd3035c9fa51c586725fda8a5d82f096e12a48a551998efe5d02893d1c509c20e0c1c2912707e6466450a51f386ae0d740988976a24f449c27484e323e554061d69410a923297c39189dca333466452551ff8cc6199451d848312ed471627091c5224e524427284ed23fd524650784e72dfa28729f9c3872fb9449e270912727e5500e3ad9282a7e74fcc52b8a4309c2471450884f32dfa296a9f9ca4309c213bc8e28a10a2fb10cc8be53cb92a215a45165343824e581a8f9d1f3141d47feb7e8a50a3e713848e2c383070a0fca8d4c665147d468e81490ad047a3e7a8b7c9d70e46294a8a8c1db2795453e38c877f0e7944ce06a947ea24f0e141c48e44a1f352eca1850e58ca6117a85fc0b11bdd41560e587749f6b092c8174981930238cc4ca4f299fba3ed2787c2c506a93bde37082e09b6f0b2c6db976e9b7304c44b64db78fee49a44e34a1f82d20c5a504d16f07b24642502c57b0af2126207ac18703b203d2328c459019d103ec4586508027004c420840e93eb0e0c1c389f5239126ae87282b322a10ac63be92d484130e0c1c28f35070a082415382b11e7e41648ed85df1afa10b4015801d070e014495580ef1355280614882e105be1d8cbfd49af8bde49ba4d5c0cb23e5262e6dc8d7e85630e0c104912707120e0c8dd838723525a7c01585c1056204c42458963050209fc11a8a17120a42fc1148a13139214541a192fb22c628541208db685630e0c81f83831e520e148d180512d3e54048e48127058a57a449a4209ad3e0e0c1c2898b0562468c794903f006e26ac10491271dee0bbc93891c493570e0c4c585c5005e0a8487c82b3143e4722158d69f1316171401783870712280482a9063135626bc15090110516284c28a9069056240bc017801d30590ac680882b1143e41ba4d5d69f070a28048258a09140a262c8108ef705de26ac8354ef7ad3e04c4245828104fe3c3c4824a01ad3e28244c58ef71402440415582b3055e177c01585c1003a0e1488b913322a201448ff8a1729f6453c323824b247a3e6407792318332031a8ffc385071238cc50882810506122c48288c7143a3d263708ed294035a7c77b898b1e9209dc140828312c6122c4828331140247fc336988b14192806140848b050624140ef94b506d2285450082ef05b2588450e51ff81aa122c40e88150f7e4b6c12c823d29213d26b4f8ef71316285c7a48483026209d410a8a0d0662241450097f50cc6092c9f94f49ad3e3bdc787964512093c3e07792b9050d3c2e9758a149def171401782a1220226bc4c5828b14260abc159802f003a0e1c1c48a1f232a47fc9148515305a48c250fc5c50b661b3a504cef71e1e0e247a4969f13161714017838505563c2c15082a31c660be45088a13090e283a502c039007e3bda500c2e905de26bcc038a1c93f312c46f849f59fce10cc8ff49f18cca198c4b28483143d27b633286631482120c4bf49e9a5420e624f3c7630eb21c2a4e3c5f52d3126ae2e8927092c3090405c4933a66a23d629b85570a7a23d2481c35b06ba2562424c2810915146e1c283872cf1135e0f080f68917135c4248a01091624cc29b853d30e5135e4248a010efa04c44b0851b120603540f0858f110e050c26b80ab01ed146e4d584d789ae18cc1c1838708be146a4d5c4d7091624cc061851b8c9627a226bc9f1109228042458933138e46344fc853d13ce1df42bb9343026225841ae84d7113222544448813119a163c2c48739034612ac28d44d7909228042458933138e46344fc853d280628143be93430da626ac26b8a090b12220c45c87390d5e57fa4e3c9c713ce500c502884914021df42bb848b12664d0c098896106ba14dc4f6986f0e72282435789f511022254affc6d329db1e3438449f58a6e4d0c4248a010efa27b439c89f107060e242c484b7095646ba4f6c9f10a6e279c4248a010efa15dc9a1813112c20d7446b88cd111222542c486d309af138427184d713e9271e4248a0113d2500c502848b1266271c8c689f9070e622ca7689ec938f21244e385130ad552a60f094a90b1d271e4e389f8a8af196496349c7826225842458933070e0e2473d8765070a11ec4f6866d0e46271c0988849140227a42a9877d12c2503e19681b4a8072124500813112c20e141c383890d02500c29b940f2cf227b4a2b89e92e0e57fc4fc87232702271aa2bc8491402500c29b813112c219943be848b12664d0c2b389f913e21a149be9581116222a40d188131172515aa01c681109228042458933231a27e429e940f07060e1c90d94032e0d503e09889610cca240c9f1c1e126f922f62b498589093122c499949713f207cc4f489f11092622c4f68401163a503a424c48b126607cc4f889e9292e27e41c2838707122814b8386432bfe27b426f89f5090e4832245d343026225841ae8849091628244d5877913ce22f450093e32c66236c405942cac6715e42be89f91b7627b29f1c8bd14024f8c4fa9467827662129f1c48b14121de44f3813112c20d744d58389070e271c39189f92c6627c29a1c38707121c6cc2d48bd93ce122c5048779135604c44b0835d070e))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc2b381a512420e141c48995143a1b4ca2d4a1d8a6e29c42bb87790e360d648938a1c94e3299c0988385070e0e2453884df12d325fc8d4896894e32124533c71b03c6612a529c32705da56824cac9210d720694410871b0b8a16cc36383852d32297c4df857902c60af44cf8995277e294c535988b1476299c23491e294cf1de438d8359112a2334b0e969e94a71ae43bc97dd30da28524cac6b90ef21c6c43888cd065a1cf20d2c8211242449c52981a514ae5a6452f89bf10c727b44318872834b24844108a53034a26dc15e81271329294eb3c89210ef21c6c1ac912713ca292c4da81b38a3628c4529881d113219b44b68131064e06ca410c9210ef21c6c1ac9127070a0e24719967910422794525851b1462294c44c866d12da04c4193933494a722242c4451ba24e120c28d988b12da243c527973d0cca4c2a410c385071238ccb3c89210ef21c6c2e285b30d8e0d641c386b91042295cb4c8a5f10e6121c40991fd23ca226423491ff1476622c535482192421ae41c283891c660b243bc871b034a294c0b1832d1f5e1cf40f188cd026220246169644834b59e4490832d034a1b5435c87790e363ebc39e81e103c6233448a81312a42146c4b9866d146d204646f8811185906ce176882080df05e41c3838900de14dcc3b854b0aba291ca42852d03761d642cd406f80de248489381b31462299c0ee81db03b2292c245890f28ce1e5c9c382851486283cb898a4e94cf06ccc43806f14622794490877914ce29c44b68d410cc601bc5278131065e24843bc815b04fa42fc4874d418ef21c6c1ac8d4094e30cbc38d815b06b20e0c1c3866d11be236c3e588b9030a4734c3241b380de279449087790e36299c0ad83590906146cc45896d121e293c0ec80d50cca29c40d98d4191be1f2c97e4a71a24e0e141c3838924ee292c6dd84df08f659e432e92f894db15f46f344bd818e4392037c5c50b661b1c0ad871b12421de419786b92eaa1cf446688092862235c3e488d310c2449cb0584bd0976061c0ec810b224e01bc0a88091847a41ba037c03d012207fc1bc8385047a3bf482883db00a201ba533c71b14ce157c2ae8a2094cf24845288a210ef20cbc35c873d119a2364404881f27f604c4a16896494a305e4b1648e58daa58c447249e592420e141c489e492770e141c3865d0cc611ec49d4a419f624f2c7e849f18f020e141c489f111321b5436b9881144528b629c853b1441287644a88810b1127b624395f693cb1b5436b985092170e0c1c2988891f3198c332890b090623e24bfc6630cda25ea4a8c38507121b5436b96209243449c50e8a6d12a228b44908a7114a21534af08887115a27b4c3e985c9243248450e8a6d14a22544516854d224e0e1c1c4897f14ce1c8c4f2877d2c2a220c45c8a4130765fea520c9510c9628b24bfca1d14da2544516838512424b945208a510a9a449c142848b26962204423944b27a524864908a1d14da25445168a510a9a449c0f0858b110e050c05a943312fe120ca748a40986f0e1c1c485351cfa14b252dd2791c9d254650e895114b661f453889ed110e22b43428a5b0c8a29c24a8ca1d14da29444a88a670a72296cc3e91270b11254661b986312a130de50e8a6d07120e1c39189e514b661f48938383186d296e50e8a6d224e0e0c1c3838914b61c8c4f2877d1a82159c4a88c3783ba0cbc0ad8c3725aa473631991cc9a8328745368a5b0efa0e241c3872313ca449c1c1918d12a207741979855186d296ec458a1d14da2944893802b07060e1c533853914b61df438c8d410262122cb99845b0c6652e49a188d711124ce4a728951018624829a1ca1d14da1df4528873f0e720c841a0832d2c0e25444f2816930ad350652d8a1d14da29445338539224e0e0c1c398551a814736055845e94b72874533856f14b628745368a510a72449c1c183870186117c31997fb1a831df419b934b2646528252dc921143a29b46a0888311721c643be8a510a720e0c1c3819b08be18cc9a18738943b4734b478a2d2766158c5339467143a296a9d9d511276528765288487239a622c5208793070a0e249c38a1d075a4762b47d1cd14a25a3cb888a67292e58b2b88d1cd311629041c183870802469ab47c38d163a28729e5c4b11fb547368e68a2d14e22944915c5c50b660e0c1c486430d8e5c1c91191b7096248328e6d1cd085a4f2c1a0922b026225fc1ae91cd0ac6299c38c85792d1e10b49e5853714e227b452883850c8a528446b88cd102622549bf86d32b5a296a915d1cd0ac6299c38c842d279614dc538833903b6191461251cdae2217142d986c7145a29c4528838307125c1c2ac86432456473425892389ea73cac79b83d91ea54f4e13e897e88df2204423888510ca4f4c1d681b108dd61ce1ac835d12b961be1a28a1eafcb0784bf2549186660bbc410499b870e0e2444a95210e3252424c2c38707121c6c38c89850e46266a4c0c38507121b5436b8980b0d71aec8d1585ba9925fce3ac81e8928b251448c97f312914af63be974d257a5392c2cc38707122254a90871912ba1c8c4b956478cda591ac17c6d7136d5fee142848aafbb5a648f9912723fe181c44b569f89161e54a5f5699870a0e2436a86d731055a3e3bd877914e159e62bd857914a558b621685b30b820e0c1c386592c594bf619792fc9367) (ReplayFast.packedGroup 6 0x2254335866711de01bc1bc85470d6e1ac444787cd1046216c1c9846f0929151e2e285b30d8e09ea200ca4b224e24841c48387004a27543918a470a7a06cc2bc877911021c644f2838d112a19b44b6866b0cce17142d986c7070a11a4236840123c624843bc806f11de0de435b86b1111e208c1c9839b28ca00e4ae68275121d10061c1838523410e361ab835d1b710af60378025070e0e242b3872313990a165088487142506ce3c1858880df06cc03785c50b660e1c14286c723f50a161c183870712469c25891f084f70e1c8fd41b384f601bc2168025124217142d9802b070600740d982bd0a26525c36386b9050a0324a8491b9071a142c50942bd836609ec037842d124217142d986c70d720a14015801d057a5444a2380c8857b066c2b9428587060af414241b380de1564490802507120e1c200872313ba1e0c893806f085a17142d983830d8e30dc38986b9036646e2207c487241d1006037842d124217142d986c70ad61ae490e427b80de00941c3838904f627843918a63081e29641c18385070e0e2426f8a3f0802469c1c6986d142d103e490806f0d7217142d986c70712483a1c8c6b9241d0af621991b8850b0e0c1c48a4084f701bc216922a833f0e141c489d71c66269a067d1650962462a037c389070e00944ea8723148e2794216892100560e0c00e87790c96294403780cf033e122c14282bd01964b1a0cfc389070e00944ea8723148e279449087790c96294403780cf311628c40cf890f0473035ca27419f86ae622c5188389070e1c8c52385470e3215e413e896d0cda225446683372941033e49f842d2e0e4fcc0cf80cf034b0cdc8c340cf949e1c642bc813112da0d741c8406f8b8a16cc3638389070e00944ea8723148e151c49f827b019e0d1cbad4025834a192c0d2802500de08e44f289210ef224fca4b8a470a8e1c6c20793e110e2233419694a0881f24fca4b8a470af21c6c1ac84011462120cc45896d149e0e46332945284730094037893f034a10b449087790b8a16cc36391271496154c11c975b0c960e3c245834904f615acbf98c36871f60ec991934a8473292c21683830472192c15e91d4847310b438d91270366192c1c382bd240906ce2a984312bfe5852067c42d0b6617041c18387122900960d285c50b661b1c17c8921005e009401585c106f20e0c2dd8385070e0e2435c8559019e0a940d9840f026208e4110838f124206942ac80cf0366103c245842d0ad615d461b8759297e0e42207ca672d321de48938a672c3a26fc46982ed2f8d0e462c981a4857b16cc2e08658836724840d280cf2c5a525c17c802f0b8a0a942ac86b90b661b1c012802b0b820de41c185bb070a0e1c1c4840f03660af409882390442164c1c7d203245a473c8f6910d21b6426434c810b071e0e442fa861d2d99164e21685b30b820e0c1c39457005e5512207c6b907061b5436b840e857b525c0d997d1091506ce2ac86b90ef2449cb0e88d3118258bc17689bb28ce0af44db40cf834a156449086b900de17142d986c7224e0e0c36880cf231a473cbef9485071a07140a881b326a624d2067c9250da20e141c48e33034a156449086b9085a1de438d806f0b8a16cc3638359224e00ac00e8949292e25042bd8873112a164c06789f48b2719742168593127661d44a649498da20694216802f0aea30dc09c8127293524963688389124201bc01783872c7e525c73d969914ce122c3ac8a1c8da30b240d289210d7217142d986c707061b4436a840f92a246e41c391fb085a16cc2e08401086226cc20792228da306942ac89210d7210b42e285b30d8e17041c183870da2245690191cf0862196491c46d1870a0e247198921034a10b42e285b30d8e15cc2b586d103364fca368d6790ab21de438d835931161b4451b8873112a19b44b9813104fa0c9c48a80d725d121ce35c87790e362334b0e873d0916208619092fa8da3156435c877906b20af451994132c7a19b4438896f119a587409842bd8ab21c6c1c183870712121c43991c123fa21c421888cd0e71069649087790e3617142d986c706b2449c1c28389034a0af4a4b86d11442289435c85790a8620847198a230daa5c6c2438873245221c44098593119a27c444c873914561974431c6330d1d20863688a21034a0af4a4b8a251242449c4d886d710c6519c51146d1834a22f415ec1a5057a122c193892100de24fc35c85c50b661b1c368912707060e148ca917722d605442858f2107b624d2368d80f057b2484037893f0d7217142d986c707060e143cb93871c4e24d20d2c1a5036701bc4908949127e1ae4c3b87790e3606cc1968faf0e7a068e0d186d0836701bc4908949127e299c0988229124906960d2918d0366292c52f8543132906ce0d2918d00de248489381b312ca09ec523853d104226d415e8a5313260d242454965a31a24842e285b30d8e0be4017802b0b820e0c1c386b90a9e299c4108131054a08e488690db05f6466c0cc845c836746342e285b30d8e0be4490802b0b8228845128a2d0d72299c098823912ca08a486d41a5870e0e240d2856b1cf61d644908a21144e299c245802f0366287609c94bf293506ce1c38389034a15ac73d8759124228845138a67091626c415e94bf1321069629b89210ef21c6c1ac91270ace20840d289e5149626d42bb81b2834b)) (q (ReplayFast.packedGroup 6 0x6ce1ab815d0f51067e37082e481eb03543e7975080df0d140f4402f8d7a4802015c4bb10be1faa012c383070a567200ec01d004a03d449086b90b8a16cc36382f128ce00ba00ec921050a15f43bc87190b8a16cc36380f50d7200942a18eb500de5d3c46682f104f611a444a86d70daa00740cf9467136d009603780f512421ae43bc802b050a15f42e285b30d8e00941c28387071227748f996990e46297cba791e3119a266c23491fa80df0e1c1c1806f0a6e18cc07a854308b60e4a037c1b3003b17142d986c701ea248435c82bd1d6a09ec14282f108d21de42be9467005e1c6439e801d119a225436a982e805f0a14012802f075a09f2017c387071245ba00ec2bd0b8a16cc36380f512421ae475a827b050a0bc423487790afa1cf4466889528ce01bc0128921005e007436986d527fa275c511829103e604b2178c38523c50af607a89210d721de401582850afa00948938387071227748f996990e46297c38c873d11a62334460899b2c5e19b44bb813105de0bb44cf89bf0522085499e41b381ea248435c802b0b8a16cc363872d071a067c0d989bf06420af419b848a857b00ac1c48387004a27743918a5f12425a648f98779050a15f407a9127070a0d9c0f7813112ee19b444c886913da295c1bb986d0eb65b120d9c321057a519c19c80f512421ae414285c50b661b1c1c283910365067e19080f512421ae414285c50b661b1c1c283891c66067c17892fb09160ce41c8d1e304fa0eb4093894085e30c840d982bda5f6122a0d9c06f06660ce44c888bd1251067e1c283891c6603d449086b9005617142d986c7004a0e1c4ee8a570e46103c52f402b805604c4893892101ea153c0d9888311720e443c1819f066e1d0a0cfc19f005604c489380f50a9e1cb499a419f924200ac098912701ea153c0d987830722220c45c83370e7900ae20282bd224e248407a854f036622043c182850afa0bc41ab846f005626144aa866d112900ae4908783224e03d42a781b3110a23041c885c50b661b1c2c382bd080a11bc37e82f106ae220496d8889050a009401585c1070e0e240cf820d092a1c8c14885190ade05a41a38235062d14662be8383070a0e1c1c491cf23da48b4901910d0ba217bc23482010fa2186c44c4495a6ee25720cfc9210f06449c0f182c9004a12540cf895d2c8e272426fc08d04491256148933c85e3101415e9127124203d42a781b3110a2304178846f2c5d0bc615e840508de122c14082f088df0e141c48e33004a248436986d51302275c1bcc29127f90bc620282c9057a0bc44908783224e03d42a781b3110a23041c886fd050a119c4b484050592220442392db111215f42e285b30d8e01bc1c383891002200c931927d06f21c8c237985911320364a2494110e3255844e3825c88df0e241ae8ec512e6121cb224379804a24841bc88eb30e6278444c86050c0611b638b871511211016893892101ea153c0d98887115a22144608025080a269c36b962f05da04c4245895d05023f344f04405a24e248407a854f0366221c4568885118222243c182850afa0e1c1c48723080a0d6c36b962f05da04c4245846d11321c641408daf14c511b6140897e880b0e241c38723224e248407a854f0366220c45c83910f0626ec38c873d080a0cdc09844058b8a16cc363839112421e0c07a91270a9e06cc44188b92e9e1c6439e838d1112161c142857d070a0e2448189590cda226436986d52d8a61b44db42bda24e248407a854f0366223440f888125b622144608391050a00942e2802f070e0e2415394910262122c15e82a1080225644d387231376541c4968c3330dd100636b82eb2c5d0af6153802f003a0e1c1c481390802526c29682bd02591006893892101ea153c0d9888d103e52442458131110e22b444188b911020e443c182850afa10043a5874d0ea21c64c2c82811f9a298a200c33d0e790e4e0378025070e0e244e6872314490e36893824920dd06ae24384c703564dba142c28501ea17142d986c7004a24848938383070e0e241c683912372483c256921d0ef20e4c4e88a3b0e4606cc51b856f1106066c45c845f0c665d3a1c9c38d0b8a16cc3638921224e0e0c1c283870712622c23e847b09be071c32e875d0eca14d42b78a59024e066c0ce845f03d218cc24595812cb50e4607a86b912410e3607a85c50b661b1c037802512420e1c1c489cd144e1c8c35c854f0ad64872142c285224e0e0c1c28e3902a2583a142d46704fb03d42e285b30d8e00944908389307e0a141c840f5804a24841c3838913ca27543918779148e15e438c838d01ea28c4241988b0a3625b45278a4b0cca4a04303827c81eb0e4c07a827db07e283a07ac495070e0e1407a91d707b247da07ac49512421de41c48387004a27543918a470e320e4c1c6857913ca01bc51088ef0b8a16cc3638379070a101428c86b70d6211bc8ec851523ba15a449f84010cc619ac336846d149e223c4b6827d104604c4487839b28ca0ce401c80f488030e341c48387004a27543918a470e3215e4490877913ca449c44c8869109e3fa42004519a24e0e148f1846907b2225a24ac39307060e148d0983f141e11be1d68401a8ce290a1c9c387070610048d38401224e24841c48387004a27543918a47149614f40d9888110e24efc38c8519021215e43bc89e5071a) (q (ReplayFast.packedGroup 6 0x81c102917a912f226452e8897128d226644c89430a7224f244cc53f0aa2291244bc545149112f60c18275097921ce322894b2fee29821c2c1df0f120e12358c1df2d6512f635881f3097921a619689c49093280c19189de897b12f4014801b018d12f64248207097a1d64102820303061d7413881c7063e1e5c358827710d24bb42da85c3040a194cb6048698ad2491a424c6b103e6212242fc3f10449212610384bd0eb2081410181830eba09c40e3831f0f2e0d4225ec1830d624e1c25e47e1948a24f44f780b12fed1f361038205062e0c640e38765218112f60f8866b279e09dc2da80290b86006c2cd856324d610ac2da80290b86006c25e46b78b8600a421385b50d6d1ea60ef95a68e83244c20788fe8d6f006cbe146b1830609d40c1976104ee16d42e182050caa4e3a335c0eb0cfa43020c1c6b1030619acb5d46b183060814192d7d9271d060e0c183250d621adc4b8840f024e0d3235bc6b70a8625aa35bc6b112be1dfc3d486b70102205c45c881d1026060c1928ed7229e19144bc935912ea4cd43e6895b068e1d044a947cd82c64dbc255896a83070c94358892306a2103c358895f0f5225c40ae854b0d6e4fec40e87c903051ade358895f03c6076c4ba81f3124519ae0cc83258052006c3f08849018e5aec335832512e919ae358895f0fc2248c0ed87cd0c661ea42da85c30cd6194c76b95110ac625c2192c7a90d62257ca5a881711721e2c3f089230f9a18cc10382050d6e155c1c983250e260c623f0c7e10f9a16d42e1884901860a0c32a48498f520814c0d884890b7198c0f18ee690931ea47d047e18f5208143f0902d10035b9c7d047e18d62257c3bf88f72e9a20743df82870f9a5f649ac89750d161ea4055845129d2259c3f180d327e91f363d487cd20591f3e14180c68d6f1ea4358895f0efe5fdc4b8840f0d6e256a3e6c7a90f9a08fc8c347cd8f52081485947a98d620cdc4af4751815657023a0c6bf12d51b462e385b50d9d1ac610382030d624cf44ab46b183de1ea436886b112b61d043e68953024e248c38d815b04fe23dc3e787c911ae1d443e8c77b0c8a1cea3e7c0b12ea24fe429b859912e91f363a098030d62256c14586d1040e170c140827f12f21f3480c94fb0c8a405a3e6c9790b6a170c3228653040e00a410290a1047a36847c747418da21ac44ad85c7040e08144be874112a60a2c17590eb2136402c7aa823f21d11d0609389230d62256c38d897d050225e43c087a90da216d42e182030ca6191439d88cd101250c43a08ff50596409a3a0c7a912fa0a044bc87810da21ac44ad871b0c8a1cec46688090b6a170c32981270f9a1ac44ad80290406006c491943128560b2c11e87411ee51f36bdc91588f530c84358895b040e1ea44a982c7065e248cba397b88f531ac4194895a8da3081c35786d10642403416389528da31b444a986bb12fa1ac44ad82070b6a170c1018ef712ae0a2c14089790ca6191487482b9202d1b4636889230d5e081c1a482c68e8309fc06346d18da21ac44ad815b12d615743a087c911ae1d0c3a8c28112f11d0e3bd987e8e833524b7e89748da325f435c896a8d63081c10286b1068658ca358c207040a61bc016801b0259103e0ba840e864b256c49193fb102a20240ed83250e361ac4a1546b783b60c9404088151012056c38d942b0cd637bc358c245184919ae2ae896a8ccf19dc138461d8f0a5d02301c01d03da04947e594f70176040a2fac7430e8a1d022e2c7630eb60d0ca34831a84fb09f4a7545c1938e22bc3f045bb89963b522d9c31b062e18b46b84593803a1e349a445898e061c143ba4547833602749fb451b968a152c66c44958dba1802245cf35092a122c1eb8f328a33155c63444959e4a122e1ef83e52341120e25b84ab237911be25a84b3094e4702234c1dd03b60764565440f840e0814393831e880b076c0ec89008727155c39f43918aea14ba1c6c01d039a0394074973b02a90e26199833916250e1e1c38f1507c2459a1c3c3db07b23c721c2cdc72d650e0e2ed839884130784a1b41318f165aba012ceef1e21007609880250b6617041c18385070e00743298209066e0e2453580890c8a573a1c4c131224e5aa2104c01d02620e1c3bf8131224e0cdc1048131224e5d3440e881b111222b4a758a6b23fe36ba00ec283070e04c48938337003a08264998918803b00741c4938b02620e1c3bf8025224e5d3440e8889109e53ac52b988b14760eb4a08827712ed04c6245827f026208241c3891911f2449c47a86452b0104c6245813104fe212448e8a4f070e29ac0f0897b003a600c1908791224e57ac4438143286602c44a694bf00de268ca4389e08413212400e848b300604c41c3832104fe449c10497e5291625b21c3d6fd0039082600e848b0f2204c41c38389071a1c8c0378944804b00944858025003a09fc2459127011208242868a1502f7078c1c84025803a0094482817b0a1a28541c991270262122c4b182812fca285a1c9c01d02f6143450a9127257a24121c8c3372d4d05ee0bd9127120a04c424589630502285cbf28f0a82f7449c1048069003a05ecb7e8a1482f724140ef91270f1616440bd8887141a050c241887712c50e364ee8977270229aa0bdc0d702f50bc676e8ec6857b200c3ea42858f221e34143427d8cb621da13dc6af2911) (ReplayFast.packedGroup 6 0x81c01481f9040a006c0f4886901ea068c0d382cf04aa031c7ac8393112e0b441b585130efe24ec11486c90e36205440b909d1ff63ddc96d8809117200ec05c942d06021cec4748939035a041c0b08df70822096410790b10cd2004a1c9c1e904aa006c01481a7018e0b3c4348183040a0e4c1148f770a3a24c405889008a3b060c114893b102a4b6c40480b9298650b44a18dbb12710e4e0d381a301ea147212ac1a7034614dc07a818304aa54441c982290a3b24b449743938b6a170c32981a701ea21a40f48205217219144ef894b140650aca5d93fa84ab069c0d180f503060dac114828304a90dae497855713b50b46498855713f90b3e0d38869040a5aec4244255834e03d443481e90b6a170c1028653217219143a88a68834f060c1028869034e068c07a8255139615644e9425581ea068c2da85c3059e095432942cf830607a407a81a310d2094c10296c101860a1c12ad35913b6153c4e941a381ea21a40f481a304aa271416786450c96277c4e593592682276a167c869059e5f648c342cf83d203d412a89c5034621a48c185690ace276c4ec81e31dad09564348183040a069e11490b2834703d443481e9030600a4102801b04aa24c449782290e36069c4a581a30f9e3d620d1c71b0efe60ec0d18c2484ab095407a886903d2060c10282d1138a08a40ad942d216e203c40688090f921fbc46697510e862404501836b059d0b46434818327f6207440a88170f924b6c40487e5285a0b441c98245030d0e4e0c193fb102a4b6c40b87e5101250b416888b9103a1f2407a88690bea14741c98915030d14764349031047a061a1c9c869040e16d42e182050506194cb60903521e65aec07f82b3085a11546b2436b90d2081400d80e1303e4d947bc884885a3095407a8869030616d42e18205216e02e44e782d12172094432997d9272e2452168c0f50052081400d86451eb2277c0638f79303d09560f4886901ea09540c18931128624bc38c82292986058c0d3880f101a20244a588130fde205428e80b912760ffcc0f893884ab03d443481e90306081412a89f713b21dfc11493792b82092c7fd425581ea21a40f481830e32057412a89c5045250b4407880d10121f2440987ef119a5d4428e874312020ffc501981f059f02e44f5425582ba21a4102877f03b60b3c6f740f590d2081c102840f062e1e7c0b480f504aa26e449581db0a965fdc167d6d71dad095612a8207040a0c643ac831702d2103c16785372776225a167c207040a0c5c0b482cf0156095407a877f02ae0c64389840f10d237bc168828310e50b463bf8c250e7e078c46c8947103e5bf41b582ed129d0b3e4a2825581ea1dfc1038205062e06ec18c87590e2605a420788690052006c063893b1eb2205c45c873f0a6e166c12a89430a7a251a12ac73f0726152c52e40f5840e081418b815702d21e7c207886903d2060c1ae80290406006c4fb89a9126215e42a582551202031c20280b101ea3dbc1678f8884ab07a41038205062e05a4498840f13ee152c2bc879f13520c64389886904062514168892310d207a41028255217219141418a0284ab07a40c1886906ba081c12a828314061dec322873f21e624d446642d1840e081418b81692d7602ac0f48931081e27dc2a5879f135206ec0ab83190eb21c4c434818306ba080c22c859b21e242dc84289fd05a209543be9418928b21a42da85c3040a55f4b60486983d2081c1028337068221a450f89309283269449989e2927f1c4c38c871b2ca124f6a5a971f122d0b4e40a92db103a0d7406a81df119e0b4c0dc493b8efe5c7c9fd88f28b3307ac2b48598926b0b4444a4933840e080c77b492d8aba274a494c84f289124962a1893c8f3f081c101820506320c5c3b1879e924741f47f8823f210d1b260c18203040a08a4196907c83d309fc10381e9058e600cbdc41e985021b240f489a08d93171c10385b5201a600c36441e98306081c10288fb03d21d6418c9381130507a697d899d03d2501c4934919837a0dda48ac92f016223fa424d7d92d811f361038203267912f609d942488831e1c331937529d1060e25e8183088209d4139890104ee246c42488ff081e1f3448983210a7a4d02424c66b1212198c0f183230c8a3b9a220c441097a060c335827704e627ac50185b50b860814329938f0c8a5fb2220c4bd030611044248915296a206c456891901a6430432e8dae92331a042da85c3040a2464a8d491586461102424c2f906ce245413b884901ae1e2c2da85c3040a4fd448cc0ab123124862708154888312f40c1844112420c843e6827713bd24860c184bd0882245406b878b27ea02ac13b891d8b6a170c10289198ca64e3a48ac66b04ee28f2220c78b03c219ac48a9341296a5a9c2708441139e103c29e8a348883207442787bf0a6e5fd4b8e95a728424b0c6d4844100d20eac1fd8a0a922b19ac19087cd139e081448a945d048609248004915840a09041239000897b12f40c1866b147209dc534827304ea27f448b891506420c8c3e689da922b077c33182052fea5b64773490fa436416c11f90ca921722f42c749058a9e2432481d83b1dae1d0247cc90d11ef13c4af548f58efe5d32477c0d72e8123ae2a8890c917b153c4f748afa682153c526475194061e2c4ef85b50b86194c102835112965b042ab87509133)))) (q (q (ReplayFast.packedGroup 6 0x4e043228fcd125e22a420788b912862494a5041858306041c02941598026060c1a289a6820f1a04083414580a605140ac88ff2702060a0acc05303b202c44cf414580a6103c0c1866522661dec00983210306244c38c854b0c8a5182029c2d302b205140298013064206e40c28517126224bc9a0840f112d145e0f0818301621016a198143110e4ef20c2c18300260c844ed89470162103c0ec943314ba1eec0ae87c5112e0612192c7c52ea10b4e0ac814500a6004c19088f3122e23fc207891302ba1df4af9415982b2051402980130642060c4798909122e07740ad822901721fc43f58889101630b43a288eb0b1d05660a280530306056451c89470452076405880b9282a50ca0acc18301aa05140ac801306420a04169893913d61e2c4bf42d380260c840c1822930be02e405892db274224c20a2c14503730a040ac414580a6004c1908145122e24040d9c905268105160c181b9028a15dc3be82d313d624fc4d4866d03650b4e0098321296a4d0440e88150aa6153c29e884f25b628bc0c19449282202e49bb956110821eac4e3414580260c840c189fd14721dfc703971f103a20543df884f25b621dca089377006a080c10389bd028a29541d685c08373004c190818306ba06e44fe8a390efe15f43368e072e3e207440a8817109e4b6c45c944901720c944ed8899081e1c4c52e8245112a528428b82d2864b08a40c141b98306004c190877d03725aa4a5a93411c0e207440a85530a9e14f43df884f25b621dc01a8a2f2892504405c83df2ac24cb442041b983c2004c190818313d606e44e2840f13ee53bca688881110e4b6c0a180b9048a53a20dcc77d03c2242c0c1888125b608a405c41b383060d741038203028a24cc4f98a0709d61b5498595fa82b3014c0ac894b030628f4534801306421df40d98a03068a0d244ef89a10e3608a405c87eb1172248c52641b394d2004c19088ae82b3246c0298a69147a02c4a5640538052060c129802301da0c942029681147a246c4a581d9030619b42be80130642014c0ac8a61081e277c38d815b016230b4afe943282b3246c4a581d903060354009832106ba16d42e1815d0e32152c0ac8a030efe24ec0d98815025e225436982d30f6e27020acc0130642060c1a189df016230b4965880e80a7246c4a581d90afa060c06a857f06ba171c01680290b862684029835f03ee1e5c0ac89df0e36056c2f980b314521a4c53081770e52075c3ba812f0da606e4536880f0ef224d4537976913811a4e0fb835f0afe004c00d856326b636622f9c15b03b2060c06a8013064203dc3dd87c502fd05660ec8183081e29840ae854b01625d449b9943280a7246c4a581d9030619b42be88f100260c841ae834f1406103c3bf893b14c2381c40e8815102e1c642a580ad015e1f24409884f25b622e444a873d0e7e056494e93c128224ddc2f9869300a51016192828111d223cc202890100260c8401482050036031c1a8840f12261c642a593eb184923a619289b5002600a400d8281018e0d442078929137208149f588e912721dfc4c849298306035449889f703b202c40ae854b01ee4dccba848e9840a4fac00983210306077c4dc88e912763b5c40e8517125126e60c180d500260c844a1877f12fd23a60ef81830cda15f4009832106ba16d42e1877f12761c6440e881529e64b6c44a812f01721b4c16987b711d126de05891c4936b0a041aa801293670f5c7e149b185020d52192c20513625d8419249b18306094cb9049a58026060c1a289a5134f4e0447f49a580260d140c1899f03c207cc4d1d38113b5267ea05818293371e5c9e749958ace02fc20c845c9327018c72149918a965c0a4c2c0b3259526062878ed292ff02c49fa497d8eb251b24bdc0e9006125e619a934092ef07847d74975837e015496849738cda5a124b8cb7517c62f9c5e5868917d525be04c965692db1c6429e88951102162a301c11f0c0520d627196a88f831f04b5b4611906a271a307c6110b3e183a2fbc5f72e61007600e972692d70074b9d441d803a107238fc01d0e3d05be00e816e82cb00740b24969803a5d2a4b3c01d245d259600e96a285ff007417f47b7803a1eda4b1c01d2cdd257e00e94da92bb0074b2c495b803a370a4acc01d29ed255e00e8fca92ab007497a4953803a30e2337c01d0cdd254600e925c929f007492d413f803a04fa018c01d0061172600e85c8929b07c49f849498c0e54324a2d743270d24d61949494925b081c101933d135124ae36f8507058a1c2a491c6bf0a9e1cf2474c0130642060c11489a5068e103c1a1892b137223a44d449158a7e2fca474c1db0a9647141228ed690e70814b6f4869807a3da2424c1c920a90e3e3bf838e856307741584483896a120a406c06530291f3e3c0970e8f3f10ccbcf475183c65f4a3a1c5d31a951cee07395be8d934b7c00946758f165a42334c6a72fc515262858dfa8a3b176ca0e42938bbe5b4a03bc13700ed04f609e829285ab112416a451388b2568a210c09b29450e4e33a842086d700741298183269d0c062a5960c85af13a4b2342d18ab61522167c0e92d11095616b8818841f060c11489828413058ca3a40e181c21f8a0fcc0b50c8e4bc20f4c7870411069e0f885010b39068ea5a92dd04b505860c1810784a60a1a07ac6650f0e516497b40138306) (q (ReplayFast.packedGroup 6 0x5e720b0c64d0c9e17220a2c6c50d86172207cce1b300e494207aca5b2a79014e12c874d1859006e07a801b0306094c143801b00a6241c48d86450ef6060c332814511f6004c1908343069223fc0b081b480a7246c322877b030619940a288fb00260c84129828706860d2447f88f30abe06d200dc05300360da400d8907050224043bf80130642245c49e855303c6205c45c864b1205006e140890100a6004c2e3801b01f202ac0d982091226103c208936506a2071c2b388e10a5e5cbc97f93268413004c190877f127a20743e48917028a23ec0c194bd11fe0d1c71288f283670a04480877f00a6004c19093591b761e4c479893b1226205c38c854b11721a4a07cc2811202014c07c891726b236ec47991c5122503e6140890100a6004c19081830efa0dbc0f1881d102e22243f288b901f2247c3c692d70c66094448182290a7a1d0207cc1e311f103d6170814500a6004c190818301f20a040d98349068a26844c1820f0c8a082407a89991b7626720d9c28105c205140298013030605840d98343049e1dec4a589df03b202c4a1694772725093e0c18509049e36ec28b894b13be29a4058942d28ee579a28bc0130642060c3328645275206d44ed4509830614244c8815d0c8a5d444ef96010f85142600983210306252c104892e849f004c190818314c227643328645036906ce00989a106a6249c3bd8645081e26444cc41618052006c06380530b6a170c29b94f1112e1044b25846081f305840d9824f0a121dfc0ef80130642020440e87bf030603541018d4301f1142645e89fc849f05840d982e1028a014c0c182050a12093c207856728fa23843898517138a08a4865451780a6004c19081df0a2e3092127c18300260c842e0824f130e24fc4fe89f7068e1df44e28163185a17ce40788890b1d170600983210b824d0452e45c183be1dfc00983211dae004c1908183040a5b6470345098366014c00983210a1224c49a089468a13004c1a88321040e081428487450e2624fc18f8157217d14260098351081e24a428480130642081c102877f184a42fc3198157063e1d6496b41b385c2014c6dd93590ce6004c19080230b7a170449f893113ee0764058815d0a965d443e1887127820ffc0d98a070ef251e435c89ee8b83004c1a887930642081c10281df0efe020440b88b90b82250c2f990bf0d26055c389831e8d27145c39f45f380260c842ae87e08b83077c3bf801306421e4c28b8ed71322249228bc63325ad0da6bec977a85c35f64bb08205271d06e632581e12ffd056605894aa828b05640dc82070406051414082e106d224b4177933d13850da616482eb10210b861018185a50a08920a2c159054e05143ca8516828b0564140815900a64b5c0a282e102b20a9c00983210c665f64364834d26b21d8c389840f030a27f452e81df184a150c52441858c6606e4009832103c206144fb877d0a7a1cfc46b88890b1a13843838a0712ee27ba0c2c63303c2004c1908369102e22e43c58185124629120c2c1e100260c841b4881711721e2c29e873e828b0b840ac82a70502145c0c282a702b2145c48080132fb20d349ac840f122e244c0f181448a2f1d64364418592020564029818503c65dec48b418580a6056433982a700260d3420781851225051602981590ce614f40a242e1854e004c4d8815982b206e417085f30a2d0b862f985b50b86194c1704517840a468a170c1590a2e21ca127c1e103e627f20acc5c102b2014c00983210306081c0148203040a006c34982c91dee0b8416f8a6f0ec6071418f89410412093c532976111c2031a349c1b90306081c10287ab0d26270414582290d6e0ae47fb46938f560be4405424f82b206e40098321030608a434992f70d6e18cc3f582b9049d202e0c18253050e0a9c00985b50b86202c1a9481193860ba450347ab8306094c00985b50b860a1c1ba87ab00de277c405c6530d2602ac4d297608f5716d401485c30036031c3298693840e081434982b9055a3d6c7fb8245202d1a4e0dc86b70d2608f4368c24520f51a4e0dc82070da23e422e0c6bb0b820bac0dc87cd13820bac10182250d26023430389ac8da306e415585f31ed91ade103820521460aac8044693840e444415590788be7004c014801b246117060dc80130052081400d86bb2462468a28bc1b90a2e004c1038029003608f415992311f0d145e103820521363fe415990ac82b3004c190818306ba081c1018205123619940ac891f0f02145c48985790b8223f417082df0da61d8c0e2831f11fe1c740b188108b83145c489891b02b2247c3c081830cca06e4009832104a600a4102801b05d61b5c9e288ff050e0d14063986a8a2f056448f8183040e080c102840f11fe4cf447e82eb051608a484d415980260c8428b850d0a0e245c4868911106a056228bc1b90e1914260f081d9128d0b4e36f870e82b3056448d41b9854e1b420d9c78f0fc611ec0df92830a1213fc1e84185828a14dc29e9447122d0516480877f00260c8404088171172218c481405380a605140098321030a06cc0acc1831202056447993bd110e22b47e64185828a0784029878703061914a1b80ab0d0224720a2c185028a014c0dc80130306251c1a289a28373014c0a28681002616d42e181b9068a194c4cd97610d6e060c9c089ca83731dec00983210306) (ReplayFast.packedGroup 6 0x27ac8c249f192d21c224f7c0b7016a29e24f6c0b1166127460a4814f03ad0e1e1c389d122b527ae1f0916c93cb57bc7cb49e3a23e446c37a911693c31e9c96349df813616cc11849dd8132031a4edc20d08061a9416c88ff0b9115b61c8856c93b3083420181d712a2225a4ebc33706822cc24eac33706822cd24e9c5e10cb127468b983e71e2d273e37b8743287a183a4e6c5ef1385272e02094a71393253c47d49c5868229e24e1c5d11d9927060a5815303ad26fe45780ca937b3b4c38685e112d126ee7b586f71ed926e60b281d6936b044401849b1820203f40eb49ad82ba1c64a3c49a98bca550a4d3caaf15b60bb455f49a585d630fa4d1c2ed04f126860548030933f1c7c296499d8e6e1cd49114999814a028440849878d4a0a824a3c947130e3f1411e90c2930f08fc1258f7a862b0c5411b4893a12a420c39b90908b5744fc88a873722850dfe82f905b0e6e40b2008c5d50c2a0dfc28a8695112616ac41d87a30021070e4c381c2932709244c5c2471fc9261e27a84ed1851260e0b784190151254e3c8870a929705c401849479ec6413c1228ffe9287155c29e8b42928305c449fc16d006124960238147029a22bc49280c903161db249ec0a5085124eeb77960e92732564081493586c604e40eb4933804e05cc9488534926314343c797e6925f492c355492d82760072494c12102520daa0dac291068606d2493d3330c4a117a492c01b115e011c4ab80c8924715742e345f58d7215742fa492186864bea48fc5df2bb524761b582709237097c31747e1855a1f8248cc06100ba075a48bc3e71be1244e2e792609223218c486c18b03ad242e05181d692131b8438449078c8a192c65e4427884e10943158530920b17846f298010d361a740d9865292071b7c281870e801f003c4c945f7801e17da0d9c00f0365162600785889203003cb0c48ff801e60da47ec00f302123ee007984e803b003c00e48f9801e4d6a479c00f2cc123c600797fc91d7003c9b848e9801e555245ec00f1bf122be007966a8d47003c3514899801e5d4a44bc00f248521ce007976890c7003c76c4811801e4a5a0f3c00f03cd1a9600786a49017003ca6547eb801e533a3e1c00f12a51dd600793b88edb003c983426f801e09ba3afc00f25191c1e007932a8d93003c95a410d801e043235bc00f0ee9075e00781d68b8f1de4b0d458582b61c6ca3c458388fe2f822c0c00f13260f3a2bfc5cf1d021b02170c55305c113163c784ff2f25074631793ae80671a84733400f80663a840a8800e80673ab401983e303a2367c3f5803283a300cc1c581d109521ada019c0331d42131472840339cb600cc007875f0afe160c3b683f10b8d13160198e5b1d76003ca698e71098212ac75684e100663aec3af85830eda1bd43838d0a83872ffc2758bfa81e313a468540339cb61314752955f2b1d003e6a3803307aa35640078e7680671314752857f0b0215ac0788033085a35f472d8d59001e161475d80f1006e00cc2ee820b0fb21ecc9518e70801f003c3e1958e801f10b4078800f0d92396a007c04b0bca49ac1ea800e81e33ab469481c301e213147528d631aae55643e18d91085a49bc36486f71b651fae0198df08f871314752857f0b02385a147c699051d122627884e71851075661084eb183907460e88e69095235cc76441d1896e12ac72f41cb806e50fa0e1cd871a6a07540e8857f0b06070c0e587eb1c46202c28883d5091238444088e31001f00cc756800f0f865b82244c4c51d4a556424448119ae638841ea803313f1202e3778037006613147528ead1ac603c46ae943f2ab20f9c70847eb83a2070c49045858b06161469e83eb0b5a363a3d5c03729ba4b8c3d547c3a5521eae01b8db0806700cc70f4741822260b21cac027046d00ce15384c51d4a15fc2c087eb102235cc3d581110f86368c6d98d7b056e36340ce880b02a215b40968d29085a00cc02580511b221d0403884b10729202e40884c51d4a1f0c6d982b71b1a06743d58111054e202a3e1c81105720ad43e18e4c901707440e1880a8f8713147678ea48f571eac3e18e0890231fac007480f808604b2405c12d008605523f5c76d03a2083417287eb0f56131475282a71ac6202c15c8d792c863822405cd63098a3a946ab96431b051fae2628ea524a23b3c6f68d83055236322d3d27d10a6169a3f0c2cb2edd1f0e15c8d828f570ab41558db28ecf130424b95852a611d066bd8d2907b6364224bc4c125590046af18011092d1cfe70285df2836576a364cead1316003a362c3ab07f51ade9678e98898b131435b85430b0215fc2ae854f16cd1ade262857f0b02265c2bf85812a051a4e331878727320344342453f9842307c29f8b128cab035c33194088b8f1c2428845c589da34222e0cd150a7a3442262c4c50332563a28bc66d03451316262854f098a38fc29e875f0b020cf419b8c1f297e3282262ce3f1ca21d9c2bf833d066e0cb42e085150a86145c6108c77098a5cda2e0c75f0afe160461794bf1959145e2bf875f1c760cb419b8c7700de328a284c27715f90da61b48cf10a8633aa1b4c54f06d1103e1708cf10a962d4a1b4c53d19d10b8617085512d910b865a885391699093e2df85b10ca9083e00a8daa841313c499c41ab91ae204c4698865035506d62e2965505c61d6448c41b38d1a))) (q (ReplayFast.packedGroup 6 0xcfc5984ec5848e3faa69ecfe31a7a48ca6c8cfa72339264e2df8f1493173d9c1e8461187c64172194c32918cd13064c58d91132510de2608610885f3b1421784369837306c7ea42d185a22d7a7c0d05d1fae092c90f4d91849a3ed26c7cd911b1e092c126902c9a9335248074f7f8bba48ea7accf592d7d3dee8dc82b321ed3de682b84b120c13ddeb3e868e9ee73dcc8234f6f9ede45aa7bac4ab1f653dce81f84ab20793dbe25b84ab22c13da6085803b1bed3d9e98185f6885f10f42174f63816e09420c4c7790311104e1dd84130b913ade23f9350853705bc29a416d82da0a6a515c71f0a61045608a8eb6941b28ac5064f5b8f1e1b2a79acf3522993d5679185bf301118ae313842887670ecc9e146278c4e18aa250c51f094110de7d88437234d3d361b186e111fd3c7678e862e9e6b3cd489583d722693cd61ee83e3224130963a68c24934305944d04d55861e355415249278b6e16bc2df89269e4305145184f1da98a1e9a356c76b0eca1ab44ad43b3a5420eca78bc4ad24513c562d886529e235e8422e4f0b92b61202783c765090125fe19a897e9e071574b0b402f89ce00ba0d5c54303550e360df838c91d7025c47549498f02252277ec0492b7908263c182089def00fca6e41619dee05822a3c44f0a8d251627e89448e7704dc39d43138d520c4a77bc2830035356e28f84470b5e10a401384a58b621292045c08700fe022c00d80308e0f083438348ed9ab601d22d4c33f11d9123e2d4848e9ddf0d14c2d4eed866a42fa771c5452c693b863bc98049dbb046c93f46018cde180276ccc990d72324276bcea10abe2d7a4f0c42d13c13b3ec1a91429d9b609464c4ec985c658e44a84ec78026255a616cc2d04060b7a762d1f51faa10cc8d94ebb8ef259fa624d3270a6927f64fe82e918913ade08c81d68b8b171468a4171804e05c4ac54ead8efe4e0a754d847191a13c46414ea18b0e154c75040f189de13d40784ea5961a0ce45f14ea18a9e4b1274cc77d2bfe163a740cf4123660f9c90c4e7d915e29ba373c6e70d6d1ff619987fc884b02942124e77824604ac01840c3aa0a030c7654e71a9f2128c52f470788061c1a523c5f7148d39a6025972e9ccf05bc2974e5f9ed209048024e5b848e08ec7c04e51838a02a44a84e0b867a0cdc5854dd1aa963742191c323066a2caa6e7c291062d36167058dcf047636126f6cded13a10c4e18981190549393685b8fa5047a40c2721c7272c2138fe7a68e3f1efe08ec7b34e3f8482091c801449587de125271dc5e11bf137466c48d5f047a3742719c0d92a9d38c62ab8b3e9c4f0a849534e25a19a08f47eb4e239f6208f485e4e21861a0d440b593009c3f3244b548cea9c2f0d541bc83509c23432c11e905a92cb2594b504e09a61252dc6fdc01f07a537e644c86c69bdb25bc7654de787c63aa26e3d36d1ec9370e8538f95047a40726bccd791df5295e023886280d700dc03549438332295c1aa451b9286146a3b9c7610ee61a3a031c06302760f4a6bccd791e0d36e6852901b047e44726d9c75b1d6d36ae01f98229b4708fc1258f82834703640d14d9f9b3e3bb41218ef09b3f08fc1248f0294af0afc52b4d919fb2417c123918693273d9c4c98fa29b1f3d941248fa09b1b16b42dc86c69b0f16bc9354d83808e259a6bdd04920b20f7c77a4d7984763c7a6b9c2b91be135968e390d49ac7433c11d91869abb42ac11d911c9ab304340184d5784963efa593c341066e0cb45934d498d2e41824c5d193131641b26a3c2471f39350e124824b1f2535065ff933517c534f6125906a9a6b3dac12290069a535b6c69482452de534a67ae823f1ee9344609d86ec96130d045844c61866e0cb46304cf1866e0cb462f4c778c42196261cd34119c130de4578da09867188c3f14c2d8dd20b8a5f9c6e927f92f860ce845c9563012cb964aaf814656a2538c4d30d6d1c9605182368e430c7c390872494df04a44ae496f808e25ba536c64529a129ae15c8d7c94631dac3ae870a92bf1bac4af411d823a4a6a364c6c91461280e50188f294d3448c37b91b894cb1784531c8ff0ca529869aa87090dc2088252dc62d14b5297e39395b694bb1bdc80445c38b8616d43294347a516026c1a3823094b70c2c1194a598d464c9252bc31f06a1295620a87e294a72fbc35d8cae94a334cc1e74a4fb0424a3a526cfe30dee3f9a525c0b1163529263c88908948f003c1e840ed804e03b2522c707112d290e36b9640947f579424f4a3d8ec60c1c1714a37946e3b8c1f396ac9477003c1e64a398b724c9251bcfad1f720f847704a358e4615c2519c62114631c842e446e7a89a1b9c2e44a2f8aae2c3a4d2c9a5195d28b63bc8990936726cc7d683dd1f7126ce1f189b2945728ac81c83dd208528ae1f183d7209928a65628aeb05da2ac2513c54f27ad0a6e14d831f0e4b1c942e44a2583de218a511d4d72b3d28867de86f71f711fae3f59324943b3e6437a8f9a942f34542ab8b62942b153c5b64a139e1a45041f091308dd31ba437285c894231c7c507c16f0a6518ae31586b6941b41ac81f83d92095282e31285c8940f0c240518e9294070c240eb49fd98760bac64649f9813e03b24f1c9e313f2467c37c919093f31bdc37d919493ef00f44e149f58dee45aa4f9c9f322ce0f748ad49f387ae0f8c8b949eb9e32) (q (ReplayFast.packedGroup 6 0x467e73c95a5027223ea72dce5b1c99466e10a95d6a32b091c11d8f7ca3273d94800824120592f9611195de97b31bdc489498b93164512193cbe5064e2f6262bc4e318ad0aee0f08a9a856f0aecc2482b7057240b28c8d693231b4634b4a42bbb0920aec80f518d8df21bec9104a7783c229da819c6f72065462e2f183fc9e9728cc18e4a6994d246d2750cea126692c965928b6305da2cd23d2c7a51e9545f611082248f6f04e437487b6a2f7278c13c517985fe05528bbc3f722e755d4112516f877619e423d516b8fc611f433c83d0946b28d41a75161a43a1bd490c495b92b61f8a823c47b08fa01743b84f51adf23d42821d75f08fe0b82504d211242e12bc90349f393e628248b14f179e2e0a4c82385cf2085456e8b2873f206145564bd8480a29b04440454f7b9ef640ea8a5c36105392956018897b14a928ee6ef8a3aa0cb1d349be4d1f8a9e150c68f4f6f83ba164250bca17142b157450a40eda55e218c076812c8a431a8c2904f679ece45aa75bceb707ed15068bc90651edd0b8676a928f2ae90b46170854105a1451e26584a2a26b132c9a846e7a61e1dbc373512dace644b41f183e91e4944b68da83e51e8544aea8b833f2d0d449e6458339168d448619f8b48a23b11d41fb4a7194e21ada4bdc0e512f5446e02e8480a22f48848dc83e71e8d43a60f098789a3b39e480644e589e6139468e50679692139c5a050659fba12a425b843323f9418e83184b120dd3d9e8be8faa832f065c0c781d694e31c1c33f4521a65e148453884829e5f46d490584b124411a9e7b386a68d531aa4a644f17852617742e991d29817302c8338f169e4f2cfc2a58cca89071a8c993446f88de120a78bd759208d302e83a90652081033e067919a8f4b1e9479384af1e5d2d9e29e8c1e8a9b307c29d8c0688df11bc2a684b921d115362378f172391103e2a68c0b0a723032194cb6706660ca2168c2e105a2103a889c53d19954446648832718e93d9e7b384b3096a45aa7b3d1950972458a373c13b09b61d6c3734b679ece2fba18cd24b0d560c62241d2250906473c254922c8d4f463c8cd84b722c90c6618c83170d4e57622a0c40f0a82156c5b3510da412487425891b2a1e705ac29750f18a862d9a76bced725891b9e3b1876b0dcd15362a68541185d43ae87586aa8b8b171466950eba4964afa833c4b9095a419a308c6112075395e01e8f649bcf395c6f38e9c927b188c49e45c581e21712874c4af237524be4979556a1cb4e749bb4e7ba93639ea86dc29106f21d8c18c50d5832626fa660c34330050c560518314872b18b4188839511e130f638f8534979f30f45e782ef05d2314a11ccc83196a2b4c11c8cc0a1875a5c6844c3d979e30f41758ca6a18342dc5ff50bf98fe32fc1778bf486470c8cb5e8b32a17336cc9ed50b799c20bbc6444aed809e17c4576498ba24612c489d41779316007c0108176a16b2c841768b48a1671be437d8feca1630cdc1a08b3682b307840ac50ad9d426132855cca3189e0bb468a4e559b0214d25e8c4171caa17224d2c9a504f22fbc1768bd095972a9c56582ef15e52f3e13c8be905da2f3a853c09f13a1315e62b82e91955429600781d70b0203940184c5b813e00c24d2c9a505d20bbc62d4c43988631fc1768cbea1471ba49ed50a183be1ff284ecc7f196a2b3c65f8cb7005e2fd284dc351057e297a84cd0bd2ba243425e6c9fd1799242e04f890a979b2f3413c5083925209c27c3ce571afa366a5e6cbcd05da2f8a3bac7751f0d41f600c959aa0d7584c5015055818a02fc4a750518292413e4579472a09b044445e504b93de479a6fdc6df2ba90e4e1c98dfaa07f2cd42a58ca0a07b0b2c7c549ed93da2afa81cc77f2f99162e3be95ff0b15367ebe0856a9af3367c6bc4f1583c2162a752cf151d4939460e68e50a03b02840eb501b9be2407a80cd4c92496108a80bc54b1a3d402e8918d7d203d36e69d6912c9abb44a46be90229a8f351c6ae8db89be7406c6be911280cf071c0334aeda642182a064c8af01912b968a5914689132b942448aed09ce2bca577cdf3058d122627884e315dd075613c848903a93b3e7679122857b0bdc15e820aa013402405b80b514f940265a680b115b93e6e8aa8f9aa00b066c0664fcbaebe3f2a7ffc45901993e8e7d190e29ff70b143654ff98096259a3cac1ef0f2a0dda3afc205008e026caa6894f0ebd3fde1ba8a5b0d6d3fd60df93689fe308bc13841d583aa09e27f5c0d526393fa60cc80cc9fc71ba41724fcbabae0f2c73085fb05c93f16a5b8e3e9f8719f47e14f9da0b2485411f90c89acb3e746b28249047e42d27cecf9d20d93f0e07582709f0f50e42e44f6daf56117a368cf6d0da240226aec24304923fe26a3cd5d204d350e6a18f871a8e409a7dcc645192d23761ba837314b62374b2792530d6e0b745014fb59eba09047fc42a5822a0a920bbc177001d350e7c38d432fad0346ba280d11b512646322877b13213ece40d8faf915a3e4a50eca1d1f3d0aee15d9114849f178412786cc9f5b264c6f24fa784c659927d1d1450566407a7ced003048640ba7ccc6df1da53e4619e8f911b5d3e4e32286829f231d343e84f8f867a19143e892f30d05046608c831c9f1304541514f879f26406c125911c9f07256c23d493f86320c6c116893e9ecf0c9c5ee4f158666) (ReplayFast.packedGroup 6 0x515434448f1858e128c344c99f034516068b891971be640c22a2c225041a100c01580fd04ea370c22a80b9073a07b40a488af040609fc06d804922ba14141aa81210062087c2a2909b1acd1516141899f121e068e4cb854b0aba2ee46878cf91a1a40fc33281a281bf47847a2905f2dba487a06ed0d1047e418206dd15d234d02e601581ed0172036c1b18139269a1b8472088af008e081a06dc27f0172141c06e80df054e03bc1128ed501b60ac64eb902d230a3c64b6e916c81b700ac07e827f0172141c06f8225041a100c4e881571daa02ac60689eb2ba64574bd58efd020642c42d897b10efa579406d40df81720374283827504fe00ac07e80ab09c20a0c19082c5044a57d46e68ed513a25eb40ab909b0ade243c28d95d30ade243c4cb82b10c8a1a2206ec02b01fa07b4112820d0806052448840b983da052401580472d56144413f80fd044a08342018911115e26c46e1810d054e29bc4af842d00ca02e406e80df0206275c89741038bca5eaa06fc2c7125e5b143ad876b11e205d44eb851b0ade460a06ec0b9044a07b40a4802b041a100c45796ab01fa244453780651362055c023851112be09fc0558e3913d6574cbd58efd0b62179457790b102ea1df406dc0db132e41ca06dc73724b102e611281ed029200ac1068403115e5aac07e891114de01940268dc3085a26c4023851112be0a9c13f80ef0172036c8e8909b0a3615bc7618ef91afa3caa06dcefd2136146c48740b98642055c05584e11c723bf484d8a13121e265c2ae82b1215500ae27081ed05065a840818ecb25ce036c06e80df0b024e44285850d14762da410282272c2618bca5b8a6f0b6e16bc2df8c492f563db471c89e1167632dc65f8bf5174632cc6728cb90d7a02e42a2848700552da60f685810a165a849c88a3b0a1a3cb45588e3903da040c06e80db04fe5aac53786cb06aa382cbae8b689977004c7a5458183da040c06f80dd01b64b9c76584e1208a0814b09862f296e16dc2d785bf0b021414b318c4926ce15bc2304581844e07b408180df01a64b9c96c8ecb05065eac2c08f6d13c238e465d8ba3167632d465e866504b215449ce95e0a08b09fc0f6810301ba036cb558a6f06aa2002796c1ed0206037406d827f044a080c53783551eb1339665a8ce519da339cb958cee92970524102810d13a2252c4794ef1849a3bc2295c52b1afa4aac796452b9df648f482244298a5610a27c4c2c10e413b0e91392ab2081028e051830f1d863e22060c0bd0182253a606c2251daa38e2517d0f1145e303262ec2e905de31724d1c9a317a5474e1a0832d16510bc61788f5f07b6251a212c527084945f676a82711f8659c251dcecb25b228ea86ec7630eb22992869cd3505e20f844a3507b8b7245f27b5ced50449346e2e985cf0b9a41ea62cd0d3231e08ec83447018c0e1c02344cd03178631643448d1a9b4709347b54d35a1ba368c69a4f638c963d8a6d1cda321b93dfe1058f011efd473e82e921f047e43320b6c1d7022a05b2033c53500ce0a6a8e6c23f1f094726199969aa15f08fc85751c7a75e4cba705c3411c15470635c88c6a297329c5628ca1145a2cd2756c3371d59261e8a58986a1ab033402390d4884f109c2974e239c4640ea8dec1270ae946ee15c82ad1cf2403a8d4d3051fea02a27f8cff121451c1e3838220a34f0fac23e51938be23afe37d8ebe85770aec5f740f383be53d407950f18aa6157c58c5047a322406615b82789fe3276c5f94c07980e30842ac8c0c980f154c2a78c0684d309a44fc4fab84460ff24d0d247024626825b3cb670a9e150c6174011886a004232ac77b0ca9390e94390469aab1e9c80c416d81463552016c02d02d9211607488449bf702fc9db4ded868a510a4dac78f1bf518a60718ff084db18a41364207840e26d2505c2051415312638f8c489b8705446f649cb8036272a512c1d927c925b62bc896c935b152c4d649d984062762008c4af0021276e10389da9223011c48848ed8a0623b24ddc1751c851cd61af8a2486270c4c32b845708b210b41ea82b7225e370c39a89f486270c4c2f195891001265e4cb854f21e10c4e32b831304e626ec22e862f100126ee18981ef13260ddc3ae87590eb609cc32b801b089a26ec04691769377141428593db27fa4c9c0888be52f923c6c092856e8627195c04685050a1610b41ea970913263eac3cc828706ca08948c9825f04ca099c37686b713760b1c18989d0937726ec13c4fab93260a9c8c98e5e96d32da47d54b6796ce30828b3c6e3265d42ee1129037aaea0fea7dac67d1e37396c52a4b69a17608f481b429f853e2db429e8b689cbf56948064e5b877a4552596d3811659370e8dc8d7d20c127d68d98d7d20b526ee4dd8d7d13ea370a726ce5b1cbe3932374c6e914b937ceb6e8f1a98f729541e94a21977e31ec9c08d1693eb27d41238a20937726ec7da8df2a25f457c6be902ca06705940d04219843209c280bd599039a531a803c21512393e9e7d386b6853f155c80b41198542046414f4e5182220a72354d245225d0a76ad286a90539297672882e293eb27d48b349bb937629741209033206d297652e9006a32b12dcb6a4395872a1ada8c9c225203b08541434801a32646544004f95816a29d27aecf951be23d72136c26d2c25153649e901d2fb5103e207854d1841)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252e78b8224920311ec136847c8b671c8c2b544c384be0892215c50f02d20d8403c801b023e04944e8836b12f616cc2b3819b098616cc0cd850f0a0e04940b4836113a2047c1b58079003625ec215812703ca532450f8e51300e24644ab80a12f62040c744845e898705240f284c31296242ca5b85af1ed916ce2878507024a05a41b089d1023e0dac03c801b12f610ac093814903ca4c6c48085b300ba601c72895a50b7e252a215c199033a5cbc050862f1ce210acb9985af2f553f16bf793548edf1dbca7695349f7b07140e48a029f7348647a0905b122e46ca7d3d115230a1bdc8c4471d8cca1914a07435986b21c727bad099048a29027b9c5c912aa18a224ac765092a4c4a472cd531eb11c7638e857911c93d5e3c4835705da1b5ca8c86b09e97066c6e94f2d88b2274e4e98ddb0c3e3cb46f54f3b80f24012796c5e118ee1622795c1cd21a93ca636f93268313321c0c48b309e4f24ecab8912c9e2f3b54a6288f09df311249ea4edd95b62b542758ad69d975ed40784ec3804e005c116891c819301e40a78149019139f62f295949c87203476a4df187ca37c26a5c5dd006e352a6f9c5e32a55374e0a78dd29bdf01e408f907c9ba701e48284dcd80f20a1a5bfc51308b22dfa6e1d31f2545185e30b8615218923f602081911b42025c408462b8c56009c47e4db992f64eaa6a8cbef17aa0aec5f68d5117d5357610b82869a4f5c541434cf983da075a672c97b13a1334ea51826d0d6d17de2fb8f289973558c7b54cb38e7e470a5b6d47f16d9316e81286fb0df241e262bd32508dd312e28d8d5c9893051c00e47018e021ac2623d0db1402089c106825697af1c2434786db0dba0582238d389103a1efc427847101ed2e8e208845d28f645bc1ce871e96d33f142604a57a9463e9a51dd0f927f5284e3eb88a50d82549c34a90fe93c34ebc1a949d983e23fe24cfc2bf24c9171603d930489cb5ecc078c5c519a603c427248fb840a253c47d496f824a047c102803102ca429a4a5c149024a047c0f2820511f6007c04f801d129523ee11b823506d623ea4b1c07900362f5c48c8c5b13a124e656d80b116912446b0987e291e355d488d822090930d6c1ab8c3a8bef3f7c2fb8fbc8fd7192c7dc47778eee0f741f48f3a8eef47bc1ef8f568ee31aec68a4761a2c24842344d7092b1232ea301c3cf09fa0f4a295cb49191a471466e44cda0c2488c1258fda84eb192cadc4213a4363f54125905a83db13343f540898be2084a03cc0891ba601e20f3c24b2129036e4d28bcf03aa13c462b4079811200940f696ab024a047c301893900f204dc4b781e680ef129c25a920e804b022401295f100ed030629590631ee501de0448076817313cc5214077804a07b40aa96a10d1201dca0f95950b6a030203bc0250d1207b40aa96a11fea295c153827504fe01dc023813925a24c14141912d01b6004c6ac80c1013a45ac7308225112e349c14180ef120e275c05c903481b70094896868903da055413a827f2d423fd452b804702724b44982807705060b141128f6b0e1a080c44b877120f635640608d272f5a4c9c04e80db120e46fa344c1ed004a055413a8139217517de7ee8f748a8b1b3c386452ba32a3dca214d4351dba3912187c5f707a10ac6b67903a83470294214884882af024caf1402581120092015d7e12535009601580fd004a55344e88dc304ea54fca5c8d710c5e05d42d781570a1a143caca968c82af00ac012954d01fa274413a953f1ae216fc2d7830f03da05245018a570d8e0b1a05ccf1f233a5b748ba406b989633bc1768c90804b00ac02380b90a1a142c28080fd015607b414180ef04fe5aac012955d2d620ac45bf89931aa6275c05e8459264e166c3bb87590ec2579408689d114ae00c40ab82a7009a068c3d28f1700d6302a158d55d1819037e6418c4505da333a012c0b901be0ac4141850d0a165aac13f81490056011c28080fd03da03bc8e88225041a3b542018dc3021a295c457842d00620a9c02689630a5600943228c4681bf0ac405c850b04ea09fc01580470a0203f405581ed01de4574a0f95951dfa040c11280bd0b5a16c42cd8ed513ae276499387770eb21d840ab852d14ae068c153854501bd0ac605c850b0a02303405c850b0056140477e8103044a3b541584651895e482a2a2c0dd121e12bc82b823f218d0ac6ae980dd0e62243a0d1cc83167e3c9c6f740db99ca320c6228ccf05da3b3a012c025247a36e205cc02b0172557407e81ed04ea0894101820d0806036c1fb917700ca04e473e8a5681b70894106840304fe00ac05c955d01fa07b407780db03460a9c0238149021a22bc2c08e390561068e112820d080607b452b40db844a0834201827504fe00ac05c955d01fa0a0c1908f0f06aa0a9c0d185072bea303476a97ad1b8610b422c80da834700ac07e827f04ea0894106840306aa0a9c19080b92aba07b414185110276011c6e1810d057e5dd44578651085a160494d8e431c72036e84d81a313e902e601580b901b615141fb80fd03da011c0a488af021a08942c0c20300ca00c22a2c36506c645da06dc02b01fa09fc112820d0806370c22a80db216227542a7907281b7089401582750292083420181ed01fa244410188af14de087c1538dc308aa02e41ce827f01b60fac8ae8505050603bc2a2858111e2) (ReplayFast.packedGroup 6 0x53c7fb8479963e3d62182d34d0532601c03c801b060a17e4afa861f0bc21722182cf6d269a0a6423c826f3006601c03c830510e511e66f297b0860b1e3480e426f9eda1b847f7826f03823db44828a4884df4d34137956d204109be0e0904f03de1e44700890f1eda04e4c03934d0dc201e41828a3d03ae09bc4399627050230dc5248103300229c423c845e9c033db4c03934d0606494ca70834d269a1e440f78e011269243e7b6934d20421a84822850d0a0e414411685751ce20b4448750519cf24d32827cf6d069a1b841168e16a08b3db437098311fdd40867b686e114923fbe70b8f89845a0d327b6d34d1eda0afcc014f6d8dc23db49a683792ada53b27b6d8071e4301e480e4e478dc2601c03c94ed203911c60ef866301ae11c435846778cee3c82672c1c1023e04940c78ce48d931d8c3644dd1838205343e14dad816253a2560c079158135660e0890b1ab126e60e081e51371256e3a586fc8827104c4ad4d9b83821d6c3b1876b063a41326cbcf8906a12406a62862f12012f2e22597888ed31da4aba424380f2412a120c24321be09047f74b1f83823db219fcb1f067e0ce45e54b1f963e0ccc5834d89a7f632826bac563129935a61ab835d1739316e62d98332041357e03d80831281047608e85809a735eac2d8953286cb1764a7f41cf811a0fea00cc4470031072603d8083006107060e481cf03820d946b48d5f18ea34e46cd4d5f80f2365a126c5d128dd07260e486331ad202ac6e88d9a83930724055824d1ba236b2126c24d049636220e4cd9b0392357c1248d749ad307246b44dd1848e3744723503f8d3e54ca337c5e1137a19bc2c4503384e23f0c7245031857e56ca815c6f71c9d3fe67fc923688fb25ec23e500589964012121c243049a3e1273fc51f1cfd40961cc8825113a209c45286c10b4a4c52802c4a1004e5ea27fec3e730453fe67fc8249215d3fe67fe82432055358e6b1905e9df7593c1af4ef19b5e19143bd936a93633b6c7788efa92a302ec0c5895113613d56a9585ad2ac9356e22a95a28033356c416801700323d52012c13b115e00927b9c0790199260e03c95a2805300a44c1442b80523dca0e9c1d308553ef60e38fbc9fef07246e94f4b83923d2a3e6c5d12d051ede3e687b6885314042144fdf839243527b1c3411ec5396e093919e8047008c72d475f80f21d7a492c1c9124923ae0e488ea84d301741344fdd8c4a4d5a314c6770c513f1602380c7121b064c0e4890c94ef078c03c8a7694bb58e452e4f87a1360d523bac0130ee90d7e1af8ff69307007c4c1496d8efa25b2012c02527ed396e00a8e5a9eef07248274c37839230da49fc013127d0c9e8e483269eeb3f2c75e4ebb8e323aea7b6c90b04693cf600981e520653b2e58c855d18413b1e025925e945b2a745868a2d17f93846ba496ea98eb1894aa5906a96d34b4c6e6471d8ef61c72488c61f0cfd136626d84d90bf60f3a33cce111fa9037606e92228b3b16743c1878519111676670878b19190f1e1e3905d0ba240ea1e3c5d30bbe46d2070c67908f60f1c07087e301ca16722ded0ad1dad16762de85b90b5a29bc0a8854487872ec4676938118e9038623f89110cf21f8c072847b078e03848b785bd0b6e16b479e83c30b3a16b41d3845e878716dc2d686530b5a45bc1d385bd0cf211ec07083c70fc6039434683c30b3b255ca5343c38cf211ec23f916f078e0f0c3f180e50b3a244414085ad0b6e17ec79e845d1d8e3b2c5b44ec78cf211ec8b783c30b3a14425b4cb69033a3b1a5b4c56f25660d445b44f3da53e19649c74e9d953a02c45864e2f8f263dda2cec67901c21f8c23f81bf02a216746d8d2eb050d244633c85b70c5e24426c2d3132da218c24a1c3e9302e4c7c6d84773855644223b7c55f0aa62d12295c9390a551da694d89db2bad1aa62f080650bfe0f4426783cf2aee080c38288ff0b921a74350944d0cfa203231bced51f865c648be46018c9e18040b0440387ce3cf20a0c14105bd0d8e1b186a922a50d8e1b19149096244a21b1d245095e44921b0d12b0a36463a0e4c1c900f254d20e4c0ab0ee60724aae86368393100c1068225050636143b7836106c60724aa38151298238ba0e4d54d1b0a1da40e4835f12860b1a6f3c19b1ffd36969b183fc9b0b3614201820d09bd3616201820d1b0a52bc74e4d858806083411284e1020636941b181031bce10b4aa6835f2a5e03fc066812703322f346c24de7aa9a3e1c153954706c60d7ca9789fd1b0936962708de69b3f0fa42d285a11b49355610e90a299a70f946be4c49867a258e196833717a910ae04f8cd2845b049408f842b02d20d840f28079003616cc00f8d55189208b437082850e1d08b61b0816903ca10ac08f81250b6608b409389629aab08b40f2836102d210ac08f81250b66049c92789638e1a4c4c9868170845b07941b081690856047c09285b3024e027c116893510221c3411297ef112d16ce03c801b0f86259a215c16906c201e400d850d0a0e10ac08f812513a225ec4b1819d1b3e355425185b292c710ac28680790a1e006c08f816906c22744092836b2e02049c0a481510a0e13840f290d5248e37b41908f6d300e4d343708299147a24644b184a312ae02842178e1f1f8a3dd48868287036646dc256920c9f8b37949c74f6d850e1e341128fc5112d)) (q (ReplayFast.packedGroup 6 0x5060a0832d2dfa2eea196c36f1706050403c8a8d03c20d6c5de8645280e2bfc1168b8f065a1c6c9d494d127b214dc5dc8bb10a322e743c8852509c2141cb9e9879270a2edc4428bb50ea604cc4328411098e12148794525a6261c343878e852f8a3ca228cc079151a0784196871b27b22ec4a038aff0c8a53445dc814110b65ad447084e126250d6e1ad8ba702820a045ce83372d5213842748ed30dbe2eda222c13b03ca26e402192d086df09bc0a0435b80f22a341b78bbd02825bf45dd81e10306501c3228aff045a2e3c196871b29a24f645dc8bb1082e08cc1ad84111bf621144ab435b80f22a340a096fd177607841b78bbd280e2bfc1168b8f065a1c6c9ec8bb1275214dc32287870aee09bc5c1835b0a1e2ed442d86630caa1a4c5ce945301560ffc3c886d308c22994385436f82821e341b796270d1d0dbe58e8bbb0282143c03c8a8d030618cc1b78bb10c9a26f21b7c77d03c2154c05a858f0f7a220c034884307fa0e2c22243319fde0fe20a0c36f0a4a0dbc1988bbb163a0502198c64b0662146457f4331828202345df87850c9601e454681e5024e2de445984e109d62edc634833112b62ec429d92e91772034c0b5905092b705049a2818307fa0e745e8853d177122ce098864b8c962ec41b78141177e2c745dd88b3173a0bbc5bc812715fe24562aa897891670a041b7464b86de050458e8bbb06de14945df878306de01e454682ef16f2049c57f897f0162245406980d717724d945da436f9b9a05042218bbd06de2eea1c2c99912d50dbe03c8a8d06de501c0938afe86df01e45468bbf03de050404696cb176e13acb9e8887115a220c45c8b792c123e420a0c141176a2e9c5df836f1776192c1408b9d00f22a343c184f501ae04c41778b79024e0e12325cbbf174e2eec27a864a870b25fc57f436f86de14045db8ba702822ed45df83852e560a045de438580f22a345ce8141176a035c1c2944f17610e165df877900f22a340a08bb501ae07cc57f838512fe2e721c2c1f315fe0dbc2808bb700f22a340a08bb501ae2e9c5df87972e562ef48279423177214dc058834102ba28921b7c141177e2ed45d3807925d65ed45ce8385177a5cac1768bb71eea2e0a0a0cba7177e01e4546814109c213d42768bbb176e07c4bda8bbd0f02181c1b78b9d03be165cbd985370eb64c3c242895b1762190c939868315fe22a445985651172207c5dc83710e321be439c495b8ad236ec57f8bb927f65714b4e436f977e2e9c0a084e109ea4bac5dd414182820dbc325cbbd177e2e9c5dd860700f22a343c194e51f5e221a1b7c14117760a0403c8a8d177e1e0ca72888d103e0dbc5ce452585022e720a0c141177a0a044db8321173a2ef44ad8bb100f22a340ef86730f26192ca2794cd01a62ee4bd7848103e25ed428094230a4a149c52349b7977e05045de8281173a19cc3c992d7066e38ec7d3495b973a2ef403c8a8d26b236ec57f89b7177105065d38141173a2efc303878114762de47c9960911563e3c460895a94771e5c03c8a8d297e4bec57f834303b22e3c05889910c8a2ee49f78dbb0abe2ec20a0c079151a2e9c5df818306ce1c0417782ed03e22de45c190af024e2bfc094812112f624d4862821b02820a241488a3b171d43160948183024225ec53780a522d542be28095f925360afc09396e52ada278a42dcbb5066e191442d50ad98461aec68b50a78c8a4df2852c267050d3dfe4458f7e8433086414350a39d3a426e54e8be318025fd45fb42198cf608621c2cb9d177a2ed41c28a8c9d1f5b8401b8e8ea0f32a8c6118be92fea304a0e0c0e12ac66182012c1c1004925460e089508cdf070433742a583820a922d9c1c10b6526660e089988193070406448fd838223f2485c1c112153cae0e08f2a9e5b070479649d38382274a46ec1c111b918ae0e0862a94af070452b430f83820c3a4b7c1c112dd028e0e080a283db07040f64e3b838238ea0b6c1c102d915360e0854c872b07041ca44838382120a290c1c10a41065e0e0819681db0704076504d838241320bbc1c102ed26fe0e089bea0d707048524a598382296208ac1c10229298e0e08a62a0c7070486e46278382189a532c1c114c9280e0e08a029bf307046fc4a478382291a4e8c1c113a127060e089c0948b0704522491983822462482c1c11209003e0e0800e836707040d945898382162247fc1c111fd23e60e088f891e7070447948e9838223a245ec1c1117922be0e088ae8d47070435148998382226244bc1c1112d377e0e08dde90c707044315051838249d2408c1c110211a960e086a48f8707043e1476d83821db2086c1c102191ade0e086b683af07040eb491582ba2452827c7930ac6508a822c3e92b8d408656980b1167d33e60e08cf89fdf0fecaca4f6d8382088444b810128bd391e6878ca5238a2d82590c2ed1641380616192649adb15bc227829a846b01e404d95cb0469265e4cb854b0aba51aa11ac07901361b2cc008d6d046a08b4a5384c29ba72d246398ce315b6505c5d7484b81ae212a61bc0b1165129c60588b46860b2a2c0588afa84df09bc9a6956d060a09be13798031c8d0c169a682991eda0c14367490f80864992182c1c1121e0c141379803045a601c9a686e100f240743c68ed310e60c446e98f58921f09bcb68822d300e16bc182813904ce) (q (ReplayFast.packedGroup 6 0x15602b80551219006604e809b0129000e38581b71d723ac46b588430006006472c84b71d3e011c0cd815100f203246a28547085a38746ce8e83080e4a646a540198e1635ac421819b0e1635ac0018843252616d4024845507463ae40fa8e9700324a542be857702264c9c06480251b7207c438691911a0907d625884ab1cb23a7c024845503360322001c8430e1635ac0db8eb11d72000c72c81f51d2e5e1c42a882f10ba1f6c22a804907460f546ce8eab2ad21ccc7378e3d03360fb44cf8d452b2237fa0fac8430e1635ac0018e5908aa01242be85790af615dc00c882d074616d40fa8cfb1a1a342424e8db883eb000c72c88430e1635ac22a80491d560e8c75c857d0af607d467b84fd098a33fc74f41f5a52a115402483a3128a153499285650a46045c0fa8dde8007210c75c81b71d6217543858d6b0af2367401f80031d2e216c1cd882324fa1b8c741844f0865216e0018e97085a10c47418e7f047e3772001c03f0af25e1c4648003085a55ac741484190fa209c42048439d4606dc75887311d7120f671e883783323fda3dec3eb1a711c2e0db85d79d6214761258d9c8867147c67443838e16175a0dbceb9036e10cc28e8e591ad60f542ed879f07063a0a28ec43307aa06dc28e83eb1ad63aac7379569106220eca528753885a1124bc08e828a3b10cc1ea81b71d7215ec2bb8d6b1d3e5294216844908a63a0c7519781096a5e0c41e40959baa025472944339562396428e8eb90bb61ef421984b91d4614743de8eb90bb610cc258879f0ea63a5c4218837132654ca422c3d91d55210e346868b0a4220de75583d91cdd1ef60db8d6a8ea7147455881b71d7235ac72c8e9f0bb612dc219451d9d0606dc75c8d6b07063be472c43839d561474751844d1bb636741c184b11c1e3a5a1c1c03d070639bc3de87d70ea51ef62bd85770f4621b4bc38e97200a3a7c37a83e309ed147601e851d10561f6c3a98d9c886710ccbc0883728c91d562ed9024887b35ac751843d1cb10e0e1ec83830e174a84ab441b7836e1c2c75c87550f7a195c21684591bba3a8c74184b9012a49f44118841923e36723dec65708ae39623aac1b724ad144e1ec9568836f55746ce8e591d561c2c6ee8eb9007e06dc2898e83012a21043ed87538e863872289c2831a5a114475980cc836f39643858ddd05063ae42bb81b7047638f42898ea309722b9a0dbc0ab04ee06dc0d480f70f724b6c72c868d0d02387401f8eb91d56173c3aa857705721bdc11c8d2f0be239bc6e088cf00ca29845e2470ba97209dc31980ab00f21c2c3a9809b0c4a4d5cbc685828ea71d542be81a9036e1d242bb8ae325e2340a385d4b900f202ac31987550afa15e40d481b70e921d4c32b845108fe1c2c57092f11a011d4e13b94b88e175d243938079275e4f247ff45d78bae38da371c431080d159624f93250aca35da359c71b18c905b61198efb11e616dc2df81391a210186030821b02d91536683849e8a835df43d6453bae020234a5281e5271e047c09293670b5a16bc47d8167013e24d411284c3112d1466287870c8847581c5e74387a98a0a1a1acc54306b10c9e383822484731bdc359874283e701e4107400f8472142c28681f303ca049c0a497010d96003c0c7818b02d206340b592fb0a4a5d5c1939188801f07cc11c850b2e02049408f8151024e140428681e500f2006c4e8897b0a3206740cd92fb001e108c29d895712de0284a6483871c721b2cbae951f1ecd14ee48c8224884708e428c819b023e049403c801b13a225ec0f9850b2e021434280812702a2067497d8565084614ec3658e392eba5c2c7b3453b8d965d5c88b909c870f0c9c1c3909c8a4b239c2a6842e8a3301e411c811f024a27441b594f1288e0a1a1b6c6b12c9236a211cd767024a047c1b6819706d601e411c8b1d1b610db61b6819d2ecd0db697d85250472051c3868139039a04940938b1d03e601e4143836d105a16c472d8e5f098609e450f8c4913c50db611c814707f908e61b686e300f2006c02a8957133239d40ce92fb0aca14646b3819b024e14ec0f982390e165c2cb7e86cb0a824272385c36d0dc639d40ce92fb0a32049c2a993290a761c2c62489f28e170db43718055039a39d40ce8079003600742a989f929921d64bd942399cea1b8c0e6819d25f60db402a819b00f2006c00e855313f21464994853b03e608e4b7e89f3066e597471f46e386da39d43258137032d192e03c801b024a051c4dc455380f2006c02a80e512ad14ee1b681f318210db673a856506da04ec29d855286db07ccb80912d06d914960938f5b2f650db6b7e86e30c9614942b2853700f2049c92783672eba2f341b684e715aa2fec66881df06663aea1b6c27919ba2b6c19981df0efe0db49af914e8dc714941b385650a6e07cc664870b249e037c371470b8a4a01e456981df045a24c46358c452a3a049c5fc46e380f22b4c66581df0e325ed44838eac8a4b1494325c64b03e6049cb808519249e3dacb45848b0da72f3489e45258c961492007c00f0799192e0ce92fa8aa713748b38e448a7704ec03c801b03ca065c08f8125031e017c4bd906b09b216e499745258a325bf4b2e45198aca01e400d81e502764b44093811f024a23a44ba897b09b24cbc2dc86e32c51131e40f971e86df3ecc47a435b80d20fea196c0411b05) (ReplayFast.packedGroup 6 0x1586b54897088c3118428ec62f271d146ea1185108a270b6435b44f99c16532462442dd85ba075a27bc217003913160a4814f115e006c7fb8fc500ba255a030c05d00c112760f889348463078427a8feb2bf5045613188bd004e08c408a44998136529a24ac6a105821b32249cca92cda32aa232c22504ee1c1a118c2610461113e1f684c2887b196cb9e4387af5a0e1a219c25303062552131c2632c9d000e0018f568853000c97c43db8006514a1ebc0032c6d0ede00195208763000c3ab43af8006237a1c1c00311b50ace001889483eb028449a41b7824a26e20d7c139137106a68a990230566439a0bec08d2eee0fdc112806505025ddc31183fd07ee34ccb31847713a2493449e8aaf1f0d041656b8b45191203d63bf897f035a3bb2019c033168a157466640338a9e38c2002c0050506006c01989bd0c9a03340939800812b05ac72a4033800a17843c6828300361c0c79688ff0cb2114401981610cde141c04a80f528aa43ca07ac22d2605025602380050bc21e3438188ff0cb2114401981612aba0a0c00d80f5043e3cb43378277012a17fc11191771c72141c83e8d811cce10b436782a70a1a146c4fa40f58506006c3c680050e0623fc337816108a20894300849501c2141c994409582c20a0c00d821d2bae0894300849503824ca2019c0050e06006634e81b2800b1a2c00282770f1a0a0c5308bd7041d0016bd881b30db61b740b0870d044a015c94f4003800a39bc04a801900663a7c6ce8eab1c3a03d472c810500063a5c2568917056a20f2001c0191d3e40fc001410580323a7c07a8e591b3a38740018105207e3a5a082c38305563814abc81b681eb00cc001804907d6300a04acd450032054474f4019812a006407a8e590066026c00194df1d62377411f8d9c81eb00cc0df81bd00f23f1200cc09500f2006c019804709c200644a781051cb213840018ec102a900660198003012e027404c893520a24944a2a817d2abe006472e80f51be905f62bc857b0aee14bc2cb8d18820b0014737409589c200cc00180950d3e4c9c08281f102fa00cc023800303e21a7c99380790036044c01892d10b66016c214417d812e026482841058066000c03c811302fa04140de8193248205340f782a7058a3f7c2bb842d216234dc6698d8a82fb00cc03c801b0226011c00280970062017c7374105806601e408281c501323f12082c0030d3e414499340959d5636741f1857b0aee3a5c2548ef7104e21b427b86fb1c39015e04b80991381001602b80050066000c72c8e97012a16bc2f08eb11d5636741ec851310621e7441d88230dc64f0c741843b0ff23a8a04ac0571cb2211404a879d1136001474b80571cb23aac2f793150dde556c001409580ae05f472c405780ae000c2f295950065015e0198049000617941ea8eab2ad25574933923f10623ac421680951d0500160828e9f0066001402480032a5a300c0d78d4507aa20e44178056800b001472c4105820a129c0d481b7070504160028e59020a215c41d81af800600ccaaf8ea30bca15f4aae923f035e3ac20d4c8571076215441780050066000c2be81a929be557c2f28eb11d4648fc0d7d5411d0506a60fa95691cc9041600280030afa15e42bd8493092200342d283b7106621b408283d5020607d2082c57b0aee13e2002c57d0af215ec0d484a907ae06bc2498491000a04120d7c57d0af621543d1882f104e0ebc1d8859f1b9106a60d784ad070606a40db43838066000c6ff8ea30586590a0d7c1af10461e740be41af8af215ec0d48493092200142d0839907b20f6c74f81511a9906a642a882f02fb144c7554105801a16844f483b081eb49b40db403380663ac428e8d6a806700cc07a8e96806700cc2198eaa81eb00cc0828e3d00063a246ff80f50af215ec0858699093221743ed8eab1c3a0aa46fe8d9c820b000c357874f035e06a43a4857b0aee0c841c18ffb033a4e2cb7e8b652c163422019c0f50716000c2bc857b087a00cc758810502fa38f416283831b3a3a5c48f882310a612443488de482fb041475180f5071610f46b585790aee05f4420856087071a7c1c1410580663ac475180f5000612b474b869f020a0e0e1628de4820b38f46ce82471ad500ce75180f5000600cc25984ad1d3e3a5c34f95331cde0e0c755403381ea0e2c31984651d4610f400185770e6e38f416280331d2e1a7c9938ceb0d961404bd2403381ea35ac465882310a6000c2bc857b092637a40828dff006609146ee43839ad603d401e83d9070510ce07a85d1000617846b5955b08663a0c3cf83d507c60f641f38e9f1cde3514382805b099619a41874433889a188c7918027301503d600180f507aa040c72c4407ac7616246a9439b8b1237aa0fac3dd1cc903d66b5800301ea39649b181031d8210b41f58d451d563a7c01a84071d463674219839b02f207d443d927d0ea6092c75844338af615dc153888b1c3a1f6437d886f09f50e6e2bd85771d8e0e6c74b8855094e21aa203d4b10bad03d673780030af639649b1842d1d5655a441988310f4621f441d87532f023ac474185cd088e3a8c39b8e3d058a0e6c0bc81f51d3e1b2ca9686ef01ea35121cdc04b000615e42bd8ec71c0204b474b8dff020a5dca0fac0030af215dc2b084a713523a5a0dbc6990216281204ac83b080d015e2be857b2ef1)))) (q (q (ReplayFast.packedGroup 6 0x20443e1809f063904d60f783770eb2004c895813502aa020c03d8d5f10220c6c18e809f040d04d60f783770eb2071409c8135063659ec8c8472ba24209e238fc12730061b2c823470b80f224921edc7d5113a183c306872f0e560f6a380c5dd05721be4a948d4a8bdb0ae437b95dc87b717ac2f683da8dc7186c1ed46d9a26a132caba8d3f08fd17e62fc8910810b01f404289408d9b3e5401246c580f20c4a33aca7708d22cda2b5d6f72279109e3009012881f1d6c3b1876b299222f208dd5c9201504060c6819503ad02ee08d961e80933dcc0249267024e02ea07ec6b7060e22f205dc0fd0176507c02495532aba16bc2da8f7303320404207900d0332062c7288d9b12a213149ed440f83324364285840e82034d5c3af40fda83e02ec285856a81773cec02480c926ce16d42d8866f032602ec02489bf0432083c0e681ed1ccd02ee0b580fd020202ec67c8e851e0e109a337c3eb2e0119a61d285ad2ac518ae15f95a48c030ae43b945d78cae5c244c98f108bab02341fe97b50cae114cbb345d1811a4c1203bc077241212ac90e421980922f2a05ec0bd0136025c10c45a18e62460a2cfd07d25162472294c3532b6a1c9ca4092b08a2f581c5f444bd854e24121bcc079003616b42db8d5486e3354c191c68b0d1a38ea174cf8906a9095e01e8039007e3b6a0fad21b0e664872029c15b0452014a012c2e9166607d40998025169e095c5a984eb0261095e1748b3304ae2c7401281f502662d3c36a807914f6077c59d84ed1bb21ae45a6425783ea0ba459981330f0a01e453d81df06e220644608025169e2d543e78b3b0a920234591825709ce2d3212bc025169e07d4099878500f229ec0ef8371103223045aa87cf1676142c43286c527fd07d60fa82e9166507d60128133126e1e1417682ef16462c3c03c813914f60de45a9860103e22cec25e8b5504ee2bf40fa8291267a083410d8ed504ae4b6c40a971f0642436c4858a6e84af0a4403c8a7b01aa4ddc12b8b4b044e5d8c52f857283eb01e453d8b3b097a2d5413b8afd01aa0de45a981df02661e141b38b2b0646020440a92db101207d410685098452095a0fac79303e204e4012893727b60b7c09e87630ed60a2495b8b5114b20894041807b053605bc0fa8030897b01e453d813308cb181c1b7437980f229ec1b38025169e04cc275837916aa5aa4b9e83210646220450090db25b6085411392f715f90de60998025169e13ac03c8a7b03be1e1413b8afd01aa0d9c2c896a911020c8419192db188d00961748b3306f204cc2328b3b004a2d4c17493a7166500961748b33004a04ca232c2e90a2d0f7e294862a85d304cc37785d682672d5c137866916ae04cc599879103de09cc2ea84e105ae168459d42d7811a137c9829313148904ce591866905ae2d5403c8a7b03c2161c5ab84bd169e04cc36c82e916760f7c42684c916960eaca6297e515f90ba6591846505d22c3c5ab82d716aa19a42c384bd169e0d9c046850f0e1a0b14982931324a22d3418d8323106911965ab82d716aa19a42c384bd169e01e453d866f0ea10b5e14082d7166619a419b8ea087bf19a45ab84e90ba22d3a16bc2d716962d5c2708f490f1a19a438793130dbe2d3c2748b3b27ba023423242d796662d5c3c6866907be0b5c4818b4f0cde0a0c53d866916661e2c0f085912d52220444392db028653a44b0850885af19a43c5828314f6078459d827715fa0b5c1bc8b4e87bf0a0c53d866916661e2c95d813111de2074034884f0cea2cec1ef82770b3d19d65ab84e11e922c8c5998669257620643ff878d12062d3c6df94e28cdf138c5a6466996ae5bf45a9465b8e9a3b9a2ebc5d70cb62d4a2ebcb570502175c0f7808d2d962d3c27585d585022d5403c8a7b2fca175232dc28116ae110c2eb460185da1524591433d9b5e0cf497994d48baf175c59d8b550c0e1e0403c827314f62bf406a962b0fd222ac10688c10f9e2d3caeb8b230dae564cab384e125d62d4a2ebcb55167601e41398a7b15fa0354b1587e91156229c10688c125b64bdc2eb82291655175e2eb92fb0c0e1e041a18b0f05d61aec591950d2bae2d3a2ebcb5300f229ec3c184f529ca221c456828116aa181ca8585d584e62bf21bcc3670a2e2cec2e88b57004a0bb41778b5316462c3c27a86eb06f20c8cb5445d18dbe141c76985d08a2f02342828b330a2e2d5c2e88da52f29145e2828b3300f229ec09d802516a6175417682ef16462c3caeb86eb2b325bb41bc820d15fa2d2c19180d50a2d17563c2807914f6077c1b8881d111200945a996c729c9009628097b50049167ea088afc804b14040f88025027624dc9c880430b3e0bb41778b23161e4a6caeb928f043a257c75e808d0d5655c44cc80a981ca05cc48580a88b3f4e440348b5500f229ec2cf8b4b128a2cec38084f3169917465aa96fd097b12f4446881f00f223d453d44bd827601e453d84bd07562d4c2ea8b4b2592174459d45d583be1e2406b86631b52034474a8851103e1cdcb8f45d18cea16862778b4c8b3f077c06b88ef258618743a387b916ae211ca2884bc8323010c07f8da10322025c40844af895e39aa1adc3ab06b515f629897ef0e3d15ee35082c330190c9e43983268af33ba476d82491dbd15de1558db68acb05346ac428baeba31145fc8c6b0516442221dc43b20b5) (q (ReplayFast.packedGroup 6 0x52419682ff2ae90cb600e822484fb07b400e812503ca01e400d924f12ce09f4112811f024a4d44aba847f0cd6027429d427d803a0ff40f6c02b003a049c007851101e2493c369402b803a0f540158167844a3b5409d827c80570f5400e81270d96003c015851101e2493c0f68423227900ae1ea832d2f5616bc2d69701024a5cb400e822503ca04ec96882ff098a00ac44b816702d220f2015c13b023e049c03c801b043600ac4ab949b0ace5202196c01d1c7109f608f812500f2006c032975f036f25ec0db409187aa4b44245401d801e049c0a8808d00f2006c03d832d12ae192c08f812512f6051c00e81e5121609f47e58ebd01e2024427b93e681230544046800f00f2049c03d801b065a255c3258147003a0794485811f024a25ec13e8fcb1d7a03c4365975d1fce024486b427d81a6051c03486cb04fa136424283d92eba2f348d143d987b244f441884ef11921df427a974115d5232668a861d15cd13be27984ef23322bca418cea92c450f6654b8bcf134a13bc3be94e5110a2184b03854f097509f603486cb01e24ca489e8bcd152e2f3c4d2883104fa1df40f089710d7e153c8f4923507b25fe227bcab112750bfe03c801b09ed066e09386cb024a003c03c801b05fe066c0cc9055298207546038c58859f047c0928079003625ec16789b88e7701e400d873b0039033e067915a9167535c511913c915f142c4cb48a7956211ba44ac6f720c121f630089aa801b0ab400644c580f213122a9c5531fe91b263ac86c890f700e47fe486d8b9e40aa313c0791e55135612f88dc8347189c0d14029802e00a208bc11709a920ee00b883a8cd30fb433441bd83763ef2051c1c70145008e0e681bc80430084011486b854e46ea434c0131341217638690468a5f56d4297477787aa3c9a0f6c7771ea1032602380c8814706ec05141bd837a07b2335c66b1f69216e06b8cfc881f0a742078e4085230a4416f4857930e0b6407e45298a52265a395c72b15b5006634d801890ab264c831839a89ab135451c973883430684bc2978a90a302c454f40b7816e1b322b6c0b5016e2a0a2a6cc251dcd0c960ac93bd035a0c944414085810a4c120f4c66503d24f8c05585371bd907761a081dd0aae1914853874d30710e4635c871e809357149fd4045808a01244284045808a52941d183a1002e16bcc29938e808b09dc02281bb038a4d9c2d78b1f0a99011642883f1044a01140f28919294a25bc9c74045808a0e4478e854da94a4e3a1c8c8510a0a210ca52854d072215b416882128a9b25f4a00854c90a30114426c1cf2e01211696e971e90872c74b80466fa3222ce2022c28304ee0a040229575044619bc4208ff5260a24d4927936303e200948c88adf193233d45d980b10f160cd47034045844a0114bc74841a6c61464b80483d846e434a2bcc5791362092c1238f1e9077009c04d891c9073358c944824925c1064e05f81e5031637bc2d94055808212646928055032520d66a386f91ac920ce4d98fc08ad307ac2b4931a905f4cf43728e78905b20b4417483190622dc455a827890632e045ba82eb174120be6208bf105d632c2416cc5d1345209e8868fb88ab3156476b48099aa22fa23ffc1db03be29d23fcc78f1211122e76a848a8fd31d8c51e82e3057e41323e7d66901d91e8e3008fa28f3f1e7c01f803b1f611e7e72b903a8f2b00ec772425784ae38a477980351ec11e0e3c18fb7007641023c1c03f10d11dce2b7845c814b25ec01880a50fc51d9e408864b021e04b22a2c5ad0b721512070c0e908ee03841e8475f933229ba3abc78d17ad109e2f7824c80a74b6c40480528353109c0d447538f1a1b2a3a8cc83167e4714665474f80f23492382c7030e0a298a3a4c1df0e3d029605281d68e5f0f3c28183d2823b575c08e96248e3f1dfcbdd914e8327004c998809b0316064c103803113be09840864533894e1d9a09bc08d026d0d867d38278826f0114b96953b026e0d840a889e30e1a14cc0968147029a004c03d8a6f12163d62299c12102225dfa1b0c13701fe0a960a681471eed04dea9d8151024e278c3869018801b1fd493182cb16ba003404441359b2204d47629076826b09246d1409f83de004c04f8137054a04d404f81ef00f2004c0a38f77065b01e449280bf12ad04d60f78013013e04dc4b3809b026a4bec969872e826f005c196409f813e04dc021804b225904de3ca8361013e07bc00982a5026d027e38f809e86c3195c6c742a5803e01ec4b34137826e361c3ca94e71b1d04de0f78013100224ec493935704e63564317813b22d6398209ad18120b208ec864409f813e04d40f783770eb21e5497d807904e61d247fa930502aa4ae409b913d20f640bc3a7831d054a43bc1558e3f008e031c066809d085a35f48b1810308aa0b1c29983608e9f4cc4112874f112d1d26139809f03de0ddc3ac808300f61d223a7d70909811d2603c8013028e3ddc71f88f31216250418d8a6f24c9027e09a81ef06ee1d6c3ca980300f2004c3a4930f02764b4426e8f77044601ec4b598410226242c04f955711ca4034163917a8e934bec397d80301e11cae6708b49280e338a09ac72f300604d4395472f84e607bc1bb875923a6048404f81c5063a18bc09d92fb300601e4998803301e25efc2b79069048e3f8204fc1ef06ee1d6400981551abe) (ReplayFast.packedGroup 6 0x3c0f2808e8057003c0938bef0efe00aca57800f024e2fbc3bf801d045a2f7438d832900f22a9c08f812503ca1c3498986af2e3e205c45c873d011f14dc5b38c0702d652042d9402b824e0074116800f06522fbc08f812503ca00ac38685452ada4d3402f836b042e192c1a684c3120a359202fc8970b8a0882015c20d001e08b40938bdd00f22a9c0a482ff16f60354b8f881525b6142200ec11f024a049c00781e500f2006c00e802b00be0cb4106808f01b613840a4873b036e1de40978131031e2ffc5538bef16f6581cb658c290daa231c4d2821b035e05944ab896f12f6028460b8e330e261c6438d8c2f17ba297c14c9610826313841068127001e01e40988be915360aec5ba96070a9e57ac06a87fb0b16220419087130e9a1c6438d92db17da2f5412e816b155504c6270813103c61de4270820d023e0494093807900360bb40b381c712f601744fc81d5059e581c2a78a670ff6162c54c8321271907560ea814106ae304a0eac1e32c0e153c53395eb0ff6162c44083210e261d3496d94c9119e2dca0b3c14909c20494093800f03ca01e400d89d11372202c0b5821b17922d9c1c7412f83ca007403c800f024e00ac196820d011e036c27084c500be052439d81b703aa5b2c36586bb025e059c177958d22b231d48d14167803a00ac06d84e1031e003c0db877900be052439d808f065a083408f8125024e01e400d8b9f19521b540b3821b035e05944ab896f12f6028464e866d03da2334ba78cad1cf6526cb0884a30b7e16c45f941ed973e0d7415983b70e32319c6568a5f21c226ea0b3c6d5134a30fc45f962e825f06dc35d81e5003a01e4007812700560cb4106808f01b6138402f81490e760754b65877903da059c2a7812f158e1b540ff8aad152e22fc20041ff80f22a241ae811f024a006c10d81af02ca255c4b7897b01422b0c33681ff0e7222e41c141ff8e261c6438d8ac903fe2ada097c1e5003a01e4007812700560cb4106808f01b6138402f81490e7606dc0ea96cb03da059c2a786bb0ef21b2c08f81250036078478a87fb0b162214190874b0e26218446086ff09760aa42429109025e0a7420794c9035e255c35980a11265059e0db877900be036c0a4873b065a1384015801d024e047c09281e500f2006c0b38d690282327c5628bcf0daa078410d81af02ca255c4b7897b0142326cafd866d11020acc4b683b70e26328463181ffac22438452f41d5aeba07540ff81ed190507fe0ea854f03da2afc5cc8f1503c222042c592db0e9a233a0f6c1e30ff9075664490a115ad06de06d84e10056049c0078279036e333c6468ce106664d720dbc12704f2017c06d81490e760cb4262801d0d96047c00781e500f25b2c0db82870d161a3424183f729625ddc87981d510ae06a468f85c083ab049409381e5201a3cf498d976a836f0074093805f01b6023c19686cb098a488c90f8fd91e8a47840cbc5cf1d5d04be0f2806112dd036e02f801d03ca4b441fd81ec811f0cb4106805f0056007409386cb001e079403c808f01b6493c0aa92d1227a04bc0ea8489032e07fc0f081b71a16327c62694910dae09520dbc4eb194e06dc62941ff9946313c68481df036f56bca914197ac0e44dc78991570b9a065c01b9028832f0144938807109ce150206dc08f065a00ac00e81270d96138426280db031e581c7cf824b2051063e093800f03ca01e46668c211a2a328c57396cb2185036e19684e1011e017c015801d024e1b2c0f280db0262059e03c8ac517d2329c64181e10d765b2c6988c9e81b7052439d84c50c66049c0f280790036581c2a79153031e067467281971232447c4fc8240811f01e400d832d01b6086c4ab8125035e028408f897b003a493c4b784c509c20854106805f0056049c3658167011e06dc13e96070e661cc499a8ca6836f01e400d811f024a086c0d7897b12de085409381ff0762581c0db43b1843625bc262827c86af4394a72427d8c66092c36841ff898a1384319812705de07fc60996070a9e090499a41ff83c60bbc270820d024e01e40ff82cf150a57ac44092db048a25ca0ffc4e12579023e03c801b023e049406d832d043606bc4bd8215041a00ac00e8127001e0794565808f04f22ffc60b8bef16f61de4b65866d26ee0d5c61492db0fde1b5440a83b10e5a5c7a047c00f024e07fc03c8acb003a00ac02f832d041a036c9278215098a086c4b7801b12ae023c08f8125035e25ec050816701a61b2c0f290b72d9609f46828caf178a4ddc199877f108909f63bc82ef13fe27ec5cf8c9d19521b54324861709c219b44678e332dfe1fb43f887190e2a10e4460884f107e1bf20ffd60714a630841778d1482cf049c365800f02ce07fc61096071fb507fe7ed96070ee1059e27081270d9601e43be827d059e581c0b38fc71fda3bac7c281e32a2a0df42f785cd00e607fc5668a890f5e1bc42368e32859f2a8c57582ef158909f627086cb03c2059c7ed87330e621634446881f2e3e329c0dbc6bb17d1059eb03854f1f8e3fb47758fcf2ff201442e684311a75036e02f802b003a049c00781e500f22f3454b8bcf134a5b2c0f0877d01b6581c2a797f907160fda02fc01d03ca017cb65816680bf07b400e827d02920f641bc81b7059e4cf49ed83d30dca017c72d41b7823e049403c801b00ca06dc9a843d984fa))) (q (ReplayFast.packedGroup 6 0x332083c01d101d03ee3ad86e10a35037e00e9330816b155c192406b82b242ac0358107035501ae0ac90ab03560564855800f164a01e4514806b016603ec65381d9163a037c13b814101aa03dc3dc8847019a02d4608824119365ed4bbd89d32bdd0906a809411193e0eac28088328357090462840fb82b242ac007807901f601a40d58c51020e0334145410782b242ac083827c81f70564855800f164a01e4514877f01f50a2e13b80b484fb09dc0a0415980f228a40d58c5104ee050406a801d02b22c9205ac06b04fa01e405a8a2884fb09f403c8a2900d60a2c85581e102821554a1989790286329c44397e8851701ac03c8a29001e4e4459280b30482314458e822501be3b544218a36835701e451481ab04ba09f600e8b2484bb1e240ef80b129060cd40bfc97f103a06b43e4817e848306ac03c8a2903be003c59280b129060cd440e87c90f7e4d8407b41ab80f228a465387810482003c0d58b250282076406a81070cca07e40354241848242aa12ad4e90882050c37d88872e7906ae653878100f228a43228255048242ac00e81ab164a212c64d424180f228a41208bce84ab01e45148bcf0cc6326c0d590ab0483501c0938b348357191465380791452003c59281ab13aa452c06f8dbb0c0e01ac7c9818f1161041e0078b2500f228a406a810718a21e4c82794230a6e27540588a252596057440e8d88820f01e408341ab964a01e451480b10356142c58e85d518a2090429b894c848319144ea81870f8e1f143e487e7102e235c128948329aa089c653914b1f0e20d20d5c07914522c94855940704ee3142024d6fd00925fc4120404984fa5bf403c854303565974833833900922b5466b86b90e910126024937e83571c6412a8b3116922d0436a81ab066e171a12ac07904aa4dfc12e8879191a2b6c40f877f06725c7a13ec5012b5a1d6cbd9425da6fe21d443084870d7212ea12acc8519ae076c19c8390848301e4975983d09c21c641208ad518da335c5a081d912421de40ae85a917f5090638c825502ba2d243bc86b90daa06ac1204255890e1c649b78871119a09545a487790d720906120974e84ab121c9b7887510f21f2c43080791e0609544908c7323a63b8a12ad7511539090697d82810642171c3228ce282a716bc2df86231f05052e00d814b02a6020c03d88f3128227e44e0421b9c72054449d420f8aba16120ffc62d062907b691186d1049647320f1c7912ec906be47681ae83ab099caba41b7964e373c70541af8a061c320cdc111003a04b20c7c55f130906362098f0a816f1b3405b885083173e8c3d195b082d70dcc1434167ab3a178c16a963b08f505962ac85bc82631bb4531412592d21c3a08fd3051fea1272065c0790195036e2db8392812b35ecae9824913d501de03b8a08812317c43ee824c811f57d43ab402b896a12ac904401d803a09cc015801d024a079403c801b011e02440c581930c4e083c065809b013a3f7c0d790511dde066a048c08f003a024404f808d249e42ea048c08f023e04940f2819d031a16cc0488095249e089402f95750b5a34aa04ac08d133239a46084091823e04940f2808f031a16cc0ce801d024e00ac3658281012202344cc972f085e195cbab84cc812300741a2819d011e049c01586cb023e079492792d1044a524c02f9575012216e41fc8c570515023e0a88225011e025400e81e506ee1d6c0a4812700561b2c140800f00f21314aba80db2b4a49244798f592e120c4c44b80bb2d89036e047801d098a052414081e50b7e264c23c409583ca00741bb875b024e0a049ed8e4127fa13144b78eef1cf2264c7ac408f829200740938345011e0254050c82f05c902560f2801d02920d144798199271e049409381e511f201e400d818d1232255c050808f023e00740a4834511e606640ce802b0502003c4c982a314ba52743658095234619e4830860116cd0256b78867910d62d9a047c18d02a2007414081e5011e0894b848896811f00741a281e5029223cc0cc938e8057007409381e5300609cc1378791031a00ac0a8808f2f622914112408fafde036a015c22d024e00741379803031a06640ce879104e60a0408f8125001e079438693130a8a0b5c38785b330023eb406d81030dbe2664119809508c6238c1b48678803b0074047973f045a049c1a6949321ea00aa047c131003a023c03c96d12f2e0a1a098c01d024e023c38680793002006c097c9bd1f59036e0c688970449023e0a48151003a00ac116812703ca09bc1a688f32982089448284c51eb100ae0478151029200ac17f82248057036c04784e10056049c03c812f2d522a6c5ba97e517e104be09780db003a023c2838151005608b408f8127001e079403c801b0f1a22f49a681310b5a16dcbf789f08263138411288972d5205ac404412f81b6007404785070a1e0524270802b045a047c09395f5300255b4bf78d81269a04c409786730ac104c6b94873a825f1d942708127001e01e400d867f2d5233945f48e851aa1036e093801d045a3122047c02b003a08b409380790e1a4c4c3579801011e312406d871b17aa4e6c54c40dbada21df400d873d01b62fa454d948f17e226f4bcb40db91b2207c0f18080805700741168127001e01e45538bef17ba0ca43bf871b0056138438693130d5e023c39e84c711b1023e08f8125024e) (q (ReplayFast.packedGroup 6 0x3b0c05d91b3032a1e7c3a196a504721f4c3eb821b0d02498c452970905fe12bcab291ae832b448c81d82b9004642f412f908904a61bbc8da8fdd000a5c2432b84510b0606543a196a50fa60f5410d92632ae20bfa0cac023217a097c8448253078e46d481d80370fba3c941ea9571043502ee03c80bb1bce1e7a05dd12320760ae48da8023217a097c84485f104a63f741e387432d4a08e43e983d504361a0493197090cae0bfc22685832ae1008e1468479236e1214bd8823b22be089c05d82c9032a044c244878d06ea264c0118e26832b46d481d8479236e448c24291b9051a1c340ca87430fae229415c86ef078e08ec8af8227235e12bc8d98b7f1c45065611d915f106e1e7a05dc28d08f246dc24291b90dde40ec11d915f044e0bcc15f90f7004646bc243810b211237dc01b82231e49008e386811309121e341ba89930cae170c99780231f0e26540808195025602ec3e189591a4d1226afa976509050bce14684852f6257d43779123207608ec8af8227091243dc95382f306ea078c24191ae89130a3423c91b7090a57d4088826f0542261c3c68992890b11e48db823b22be0b1448242f385120aac953976f06ce1fdc40182f2851b08ec8af8ffb224640ec8dc8a69057209e414691b5211246e48918a690909121e8da9123090b40ec15c823b22be0afc87b82f9801a0b2c42c428da24640ec8da8a6923720ae413c83c70476457c1118f252dc21f4c3eb87d50fea229444e886d234201942ff8485235e12bc8d982bf033a43dc1468e3505920be4110827306a1121623c91b7224646e4534903b236a088c79282b92dc21f5444e886d23421f5c45287d910de1ecc2428da7090e0f541fe860f09961a044c99326890f448c8da82231e4a0f1c11d8ed50b7612fc8d8912d2eda01cca4584fa890b46d41e385a51b3e18348d883d50b7508ee11d903a88f308fc81d446d803a2c6a235c0791ffd0a368dc869521ee3dec085828c88c71c34337405780ae529a220cd430df604d2209c4a524d5101e83185e1080d10366f28f0f0502264a204c40900da102401a8093294a114c21685e32f561bdc2ee820b0faa227443687d324fa0f541f581cb23ba168c2a1840c881317742f197ab07d6450401a820b0fb21ecc6a7913080db110401a85dd04161f5c45285e300da1bdc6ca841280db110401a85dd04161f643d9806d0213178cbd587bd07aa00d495191de80db110401a85dd04161f5c45287d310a649f404994a508a610b42f197ab07aa0fac75392192416477c28a85a71a4612bc34a805108121244084861b0de601b423544418bc654ac2114431aebe0892211cef51e1a108c2f197ab07d60f54a528453089210b47a3803b0bba0ae410587d30fae49f445284311e723cdc79886f7012650fc2d185a5081a150c6d34431807617b47a14423a94a115c77244138ba6072c2d286c087c30f84747440fa3b644049039217211e0ab46db425d80f22d2456d8c8d04ba338a200c70d23220f660c582788787269c05990b516610ede31289bd2b1108de00e8043025a054401392af04de494403c814d028e3ddc00d9801025e3d6458f8237262624fa097d801025d0ece03c828483a35f541d8849b058e2bbc0e8892e8763515425182c687274044156906e8723556c363869b09b50e3e767809d2de90e0e00e835486df448c898901f076642021b4cc57022611ba1abc3ff0d250cce9c0814085af5bf400e8333300607bc3c8827314fa2d7c0f082750f0e09bc0a0866501aa5f94a2081f909c2163c07782d70a6e2cfc2748b5b125614a2199d6fd04ea09cc0a08665066644cc573433383ba09d619996fd003a2d841a08d170ef201e457480b103b20ccc1ab8ca504e6050406a94330f721eec02988b918f2248461190ad135a343c1ae85370ac609d4770435d9b324ebc280862f1ce10d5e199801d16c201e457480b103b20d9c47a8e47103a1efc1ab855f01de36ec42d80f686af01e457488f5103a00745b0834101624b2a199c01d16c201e457480b51a25041e28081070226500c987413f8ace105c476813f26265202196d5ab08650ca63a2874d0d0d0c9658c8b130a722c5a18bc01d133d0c5600e8ec6840307ec100900e85ff46d48448e6d1e4909362f8824c85cb142c2ea42cfaa920aee8258fa08567189458f42a9a0421d4214fc9970cf107a602d830e82ff492c49e8316826709cc5bb40ef81de3244099828119d904ce0778c9104e60504332807915ba03543408275078651fc01281e9001e33aa077c0ef00f22b72077c36701de0a7c676801d004a4024b7181df026632d458e8ceb0f1605fca5a429f84ba09f2099c13319da0aa4648807915ba0a7c2328cee853f5bf414f42a9855209fc56e42a9853e04cc676827302820354332800f054751fc012429f826633b4675807915ba0a8c677860709ea4f7c14f8140854704cc6768ceb00f22b741548c9104e61e440a082a32fc90aa6675942f04fb00740124133850209f43c696fd19d604cc151c4e109d21c3c36f8ce684fb0a8c1418025050232449fd881d0f7e2b740ef9009286609f2151ccef050232440078ceb09ea0cdc70f413399221bbc70f9111067208b4099429f84e60dbc648429d9e3246141f49180853359d46a0428b8df60a7a120c1ef22f104963c88124835703fc24c4159801e) (ReplayFast.packedGroup 6 0x36f484b8ff30b9e1bd400490810e1a0ae413c8225057e41fc34b8007212a52c484884b507b615fc105933f00760fb4aa88f70800f00047f982250496001a004c00121260fa477f83dd2116016c1ea8089212e1bd47f984e10096420438682b904f20afc00481132f56104c08b85ad0b6a05bc0a6906a80130ae41f48eff0dea423425581950076001e0c88f70800302240038001014e089400484cd1b6a0372004c4e123220afc1538d1b009608e400486910d2a1a5c88390ff02264cbc11583d507ba0e9c87d85ad0b6a016cab8816f12f62042115c2a72d4a08fc12587dd213e3e2c12980ff068d002627091910be207f4142824712265a9444e800900761f7444882530456184c31e8262850b17c40fe88b5117622dc93187db113a3dfc3048009007649ec44782530456184c31c8263a19e35c47ec424787aa1b0425a8c11048e0be4883910308aa092c7c542479822450c89f8455048d08e680f82f9201d029e00380890002346c2f881fd062a0a1437a826320ae417c1c084ab0d2a029ca38861520a61cc482d863b088e03ba053c28504c6000482f8007011217c40fe84e107ba0fa48248ef500b60c5482b804b03223d942008239040e416c008824520a6029c8004263800e0a1437a8001011213843868279044a0ae40c88262850b012c0448001099a03740cc80f980f24a2a000c00701121384a58870d23220894bbb8001062a09e403b852f01f248748fd8e8b241d03e607c82b920ae416c745905281f344ec89f8e8b22710006a5882a7057e000490e910305f244fa000c2bf054e178c2f880f92212403c871828524c62ac41ea943f2aba0002142c89b1b2a2f6207cc2a70bc603e483091450ba60b2c14287d3041600ecaae8fda850b498c4e3956f23c503e62f884b50d2e36542bf40078112138482e92210bba0a14a589141232203e490c82b9057e12d48829527059622d445d87f50fb6001cac14285a39e3e0404d81992a1e089211cc2bf00961d02100c0791ab503e691091410e1a46446f1408982060b142f280f9062a022480f83d51fe6403c82b82cb086e081482440bb8b9a417a044c2c5062a040c1ea85e501f2080405d82251d8208e42e986fb302e226c3ce926304760004b5282ab05090006000803b207a022211cc23923bd0a1687f849721f502ee0818205058a0c5408183d50bca03e427080bb2962557c131424784963e5a102c3ed0449080684085e5009603e483f9093058a0c5427086fb055609e498996fd00f2007400d812d255e043c10083a9053615ba100d08d212214c4253853e830b008c0c28201040a20dc0818ab1099908ee6f792a48473482c2bb9104840b217c100d213211e44f482c92170bca040c162831501f2481c88082ab059636dcbb791db0fee0fb49348e631e7d07fe025819a830b008c0258317030a064411241858d5e008c102831503160614100910520fe438c8078f8b21fe173c37b85f100760e0434a96a50472082c1ea87d31562223c31a9106830b0c540c2901f1f2e07fc5588246830b0c540c2905d21263f5c90582cb1ed1061635782ad0dee061413c420580460a9c102901f20ba3fcc80786f705f108161538205000200ec7cb8f711f163f5c16580070fbe0222102c5dd054e082c3ea889d040a441483f90e31f162f641ea8ab10496441a102c2a70bba082c3e9820510be0a9c558823b04c73e5c123c24b228508ee55885dd04161f4c3fa92630476424c16587e1138e482c3de91de8477177410587d3001a079c7b84205a426423c006913c83ff1abc11283ed07e2103c89e41958bba284c10540bba10244f489d913f21c614cc8984023817646dc81d8195004642f43a781fe80ab03fc02a41ff817640ec8db824922bd06561258fb0817746d489180bb0df646c45348195004642f431294fb0d161a3444c839a817740ec05d915f03fe091c7d841ff83fe008c85e8fdd00f2081404d94b9098601044e484988177448c0ff82632076008c85e8079078e02ec1058d250f3d02ee01190bd03fe0c0c87b80bb2246098c13c8343236a0f1c3e987d5113a0a14340823b0bd21822142d123004642f403c91b5076a0a1c8dc825f001a4222131c023217a40ec15a82ab22be0c0c87b41ffa36a40ec8918023217a3f743129749284e4c641318e9311a21e7c13b87e3211207fc15c83b5237107fe00f96a507aa086cb8483ce832b02ec8918023217a40ec0ca91b914d20ae413c82852e9202ec8da903b224606545348023217a46e415c8279050a509c13983c703fe16c42d686250f3e222c3ea889d0476195c3948e110ace2ce41a8915e850b0c4418582c684771894340985304ee183c00f930907aa0f3c10d41ff83fe1e7cb5c82050d0209dc11c94270bd21b220ffc1ff0c4a026cba4842130a61a220cac7650eb238ec05dd1b52076008c85e83c70dde065405d97b120c61a742f08681000a282c3cf85e90c12228c3ed84bd0415065634595f50bc258ea05dd1b52076448c01190bd1fba189403c820501760a14a5c94b70c5e1adc3cf801f0fc625a4c1585e12342086c2f691b88177008c85e8205017646e42f08589076d02ee01190bd04be094c8918fdd0c4a46d481d86af0e1a02ecba487250f3e1d0c3e9926313820bfa05dc6af0e1a448c81d82b9236a008c85e825f211217c412986ef078e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c140896304ee28cca9b40198bc61b1c00c8d52818716ac1bf82b50186487c7a28e8f23c1030e15a873724323d041f091dc800f04b405380010046001c09780c304920dfa061c007025e01740af813726c6004c02593132da20fec112805f2f2e065c0fa901d12ca030c7008fba83eb04dc11285ff0442113c41c419784e61e44c18870682bf460c8c081371e32001c097805d0bca0f5470d955b1b1a1b2c876917f054e129c2d5837f0bb200dc1b2820b11261f4c3ec87f50f665dbc03882c9009a0884139806a80bb01742d09188800f061438697770baa178c025955d02be02340099191044a0fec02f85ff14221aac03b80070b82306a0afc15f030b178ca6f81850d3a1a6c0d98992830b004c6f583b7100104fe1f6822500be17fc9a8847f044104be009804b230e485402e85e526c6417c09782c3030a1b1c2c981972a4a5154be0813f30062c9a0cbd21b242a461c90684a7003a27540cac27f05ad061602e85e5243648542dc869f241a129c00e818525d62752097c05d0bca1b3c09786a1055e441a0c2c9970ba228aa097c5e524360c5436586cf241a5cd42538c2116ce155cbe28b12825b008c000812c8217042c147412d825e04b20afc2c7080104be22a8f3a825b52c46c741238c2a17bc1be85cd111e01441be927d0f36123c0af95e282130f8481640fb8bca1b2c36786ef0d2251c2053c0230002012cb968d8f004e025600e8ff6804f2ac40138073844a20e402a8d8e80db20e4ac38d8e80bb26740fa40278446040c42e82c702224644386804b24d6172c2d682b70746017478c902d222a46048c49185053a00dc2f68ccf22da0af425a80272e7205540f88c3880bb040c8c8870d10ba0b1c088804b074649ac2d785ad00ba0ec4bea806d02060b1c0888013009601941e78a5508221d940ea960330e24b4c59c406d90ba0b1c1d88ebd125e097c7a7405d874649ac2d6972d004e017403b84551b1d017604a8cce804f019482183cf082a1602003cf19205a44548c0918922fe1a543804001804600040048007004e012cb96926b242a41642d780a710fe3e72013c8372f5616b4025972d2e0201e400e8149133e009c02e82651c86088494d82e30ed603ec223847b04d24e3a013c04b2f5616bcb9689d1155e4e3a004c023009600241f883eb2af6009c211955d003a267c0c5807300da407c824905d1eca1bdc0cb406daeee5574a5885dd006e082c3ec87b3024645047eb921923ee01b408486508247177401b820b0faa2274091840923ae21b489c412393ca393c7df40ed9f0217bc6ab91e0804f002400e8ff70046000400483eb004e04840a4814f00f2012c076811792364e3a076c20308fa4e3c12f8269140501ce7a391e320c20f84910402787d6012c0cd8079003a142c0a7812d11f2009c11d80731d921dac13280ed0a3a11ea039c01d029e01e4025812d004e23e4957820304ca088407685ad0b6e16e47c193671ce60ea4208829e8013000411180010046001c89e8e9b24260f541018f3f00e618cca58921120b2174c004921723220f6c6a54009858a0022039c0230002001c90a8073058a001c82c823b014f092c7e94073804600040039213242a3cfc89e83d5242e464482c8d4b0faa2274322860e80bf016403283fa800f001c02f82c52319017e00386ef09c21b2c8c84007800e01cc05383d504465eac03c84e10406012c2d685e3022e017c110957503e205ac00f80f11b66589208bc5e300f2012c95c901d1b660c5c9fe40a789c20f541119305003a080c0258217042a36542d8862b09860e8c053827304ce3e1c1a8812114aa104c18f975f0eb239142724073800e0f540818072811304440918400800f088c003808909c20c840258079003a267c08b812f25a64e440c2880d04ee130c12e839d1fd24e3a0c2c01d07f6333c6708c8d142a4d02097c223000e022408b85b109c24c147fa801d00f23fec0259327025e0fec66783a301e201dc97585630a5504be2d6804b003a267c03c806507a20e747f4812f2aea4ff449a8db302d504be227938e822f029c090804b003a267c7fd97ab26ce045c0c29327052a04bc9a8866b2ae9061600e97ab09c24c149a292d307f6012c4cf929b2f56080caba844f0e420d4208bd3672f56048427082030096045c722928f077e0f0498786e70b0208840ea8763045e106c3184117a6ce5eac090804b025e17fc08b412f89c20fea08bc20300ca4d443568c7a814f012c00e899f1ff60f62044c4e1009601cc162801d1fea1cd4787407389c21c32003c4e10406012c003800900570c5c2004009825e1b2a003c2bf058a0a9ca58863304460c84015800720ba450488292191e861a5c25a8700800f0afc16282a7296218cc11183210b9e001c80f8d49201e416c77a84b52a4e15fc3d08073117622dc2f58807113a002417b40078b9e0afc15394b10c66088c04480070c1a072c44f8f091e82229434b84b51b4d02262e78e191e1a44fc1ed96e0800f0a9c11180070d02183caae80891145001e153955d000e22ec044c7db2dc21e543a140078bde1694a5885e30c66080c0258da7096a001ca5291dd0226264cb5c80652e2e00c2015cf47244241848a2803703965b842e982bd0bd61f643ea87b3113a01cc004d7230c1d001e255802b29624832000c023030a138404480012126) (q (ReplayFast.packedGroup 6 0x262c80d403581b6006402f80351a660fbc1f5822500ca598a06dc0352ebe08940a8805e806b017c0a88034819f0fbc35b84cf03d100d6112805f006a3b5426782770d1a0a040d781b3261255d432785e30bfe134433982830fd23f7c06797af038e00740db82ce819f17fc76a84cf0ce65e440d189d0806b1a34112828100320a0c13b93092aea00d43b1801d019a2c7470b81650aea393201ac22504ee55d43399309050200646ed93dd0d6e0c9c16c80cf0bc2036c0be817f006a4034624836081b70a0c00d97af038e039418f80e1254e347462480da81c30b1c73b835081b74a9c1b040cf844a09dcaba86730d6e0b6498480190cb2188cbd781c7063e4f7419382811bf2033c58e801d0ae9033e02f80190cb2188cbd781c70772036c6ed83bb27ba0fac141801b083a051451f813f003a29bc2178355164e0b4468e80ce80bf007402f4061af0a55fa02fc0e100c20064699805f26a20f4c02d822480bf018400c8d330d16175402f868d023a462c1fe82811d2231dcbbb97af038e1dd4a008b270ae20b448c1411d80c200646ed8283019a03842ea805f0cd204ac9898c770bc2085c08e412b80c2006407086691bb6175402f8283003604ac2d785e1137a070410bc57506d20a044ea41c180320a0c06685d5023b278ca4f8575023904ae030801901c219a43468d330506033434585d507aa017c3408e910cb2188c06d97af038e06fc0e682230eea0ddc593808b2676609c1688525210a1e0c8b29823232d038603083b91f32175400c805f0506376c6f5801d019a15d40b28ddb05065294140811d13aa2c9c070846f0f4e0c6208ec6a720123e92070c9d5164e471c237406180be0a0c00d868b0d1a018476a80e1023a19344de822500b64ca40e084151bf229bc42e411d80c234cc65c40e18b5a32e2030c05f00c2089413b8283028e053400e82b31eee2002030c2770d1a1a2c02f8281044606bcbaf957505c2390c32785e30bc24c2437581b300c203941ef97ae80c344b4375828300360474bc590eb2bf204ac23182ba80bf0184046806104460184b7480e100c2016c141801b042e294402f81e58aa6111202fc68d00c2085c07081e52bae3e64c148281050603341aa82a71c765ed42ba846f2012017a10bc0e103ca0a0c00d864f0c9a1b9a070c68d00c2016c18793292ac607040708d3308224c0c186881080c309dc10b82251daa0184170421787fa0064a5241e5844a07942d683a70d1a07943388d3307920a0c00d896b11d60e14290845c83eb15ac62541e589a60a0c00d8225305255c4346828103661a8c47f85c91c420e34408406189a60a0c00d80652ebe0a041c684451c2e09dcaba405f80d615ac7ae40359bd60b1a00cc01904ee1a34345864d0c9e0a0c00d808d044a0fdc8bb85ff1fe10066141801b0c9a193c00c89691301006601a83f1163a006201ac64d0506006c2ea89bd011a006601a8281003100d62299777275e017c140801d06a22c9c01a4019803a114c4cb80090032382c8c140198012265c00c827700be0e7c22b84530506006c11282c700c219e2004c38b0011017ebbb839f0c9e0a0c00d84570c9a017c11241af8bfe1a2c34682770ed105163019429037e5eba09fc4c50449017e346868b00be0fec2ff82770b920884352929b1c121ba2081c3eb027d0216406935080fb292c554404b80c6053c0818063029e012c0f281ef037606bcc338079003601f42f28e01010a0c542be814526263c3c18d4145932e0d3c5849182810b018c0df8079003601f42f293630d8606340a68121029e012c0d781cf044a4c4c2c0935129024cbc9c5407d80c6053c386406383a2143c02580630e1a4d8c046807900364b444b383fb082a3832031c217021a012c0e8801d0a1e01e400d870d2da217949b188631e360b14c01807d028a018c4088137010a2c9a031c079003605544b38063066246a4117828680fb0744287870d003a012c10b8863058a1b0c2f2931303ea4d340d798670b6e4d1432995e5132e01f409f83fa80fb012c03c801b028e01f409b8d5920e5085e0e8850f011a3fd20fac1d1009600747008518835f0744287870d2da21794025857b29620ea404681cf1fea1f8c046850f00f2006c1129351101a097c09d8d85035d040e081870c83a30e2c05341cb81e2144489e419b804612b425c920f2a662e120cbc61120b1061635c931082c338541f38f8082bf419474c412f80720e62060d1bf0bee092c060412d8c861532084c4fd1c5d01860a4814f121601844ae40c3821204b40618184825b042409680c30e1904b60848fa72962460c00e894d142d042600e88391b1e03ee04d805d80f251ca009c0951b1d001e05383d50002008c096800707e20fac0098f19230a45b4061918700ba042437791850b9a45b478c8e4f11461f6c2f7837d205a07ec01b8f010c7a0a9c07d41098d960a9c08440c3a30a0fac8b685ef07e23c641ea80c3006b0fc478c955d1f4200d488a83eb22da46141ea902d0bda00648c440c3a30a012c377902d03960a9c0cd90f48027001c009850f014d004e003812d014e000401183eb07e20f5402580c30bc6529403c955d2eee006415b83130c9a1a34345812f02c2057c1638013044a1edc13b85fd043e0e540e888691cce22bc33c415f85020074705412f8d161a3400985b90d4a) (ReplayFast.packedGroup 6 0x1c1c595ed044a130c10a8f7d00c2038415382b9271e20047ed801d08190386003838b2bda3f5c7cb8ee51eca177c3cf820b122e1f4c3fa80e11fb62794520813f0226132c7ea84a11d6d038681f92511fa23e2c08582fb1ff63e82051c253000e0e2c139813d04363e5c040c0d90102028a028c0070716086c7eb8fbf1eca177c3cf8ee501c249c4951805107c21ed469d82a7105610b43238ef71fb21af41278fda827b001c1c5959c801b001c7ed85db007e0ae43a18d2f0fa61f5c7df88a507de04f42dd84cb1ee200342518f8a827f0ae425c8754827b3f6c003838b1fa22904735412b8df63e5a08ec0050cad03ce00e8b47066a501466f40b38166245466f40b3866a597c03c8ad90166381c9fa8bad01ae33142c3836701e6036405140f380f22b64b2f8ce303b6375c40b87e501e606b413a855b1dd903ce03c8ad9016653140798069023a4e4476a411d9f86089c7b141058166518a07ac77b0ef232341408ce281d31c6c49140db81b201246e640d980c20854112825303060362051d0c1001e3a94030919b03e2003c957808f042a4cf4acb876b00f2012406d80e90146531c069810505de03d46634105957e322c5988c810cc651fa051c061267a028c130893481eb0bbc56d8ce312725fd2074c0eb1f86028c49a40db801e01e402494c5214502060c1804900c2161c2ce8081042a466c06d8079267a0a2400e8ea504ba03a47e1822701ea5aa417781c281eb2afcb368c8b166227b49cf82fd29b214dc2aa8c5f190e4ec463f40e9a1460bbc55f8c8b13da095464040db80c20854acb876b01b2130c84140d980c2085409c8291027a565c3b5808303920dac80386290e4a2042040cb99175e0204b5484f10281020600e8b99066a2bea024c0db0102012413b80e901b22e62074cba9175d0126040804904ee2eaa040c0810092167406a828301b603a44bf801d16922d045a284eb01b30364b5440e98b3a32346428c8909d607842c88887028603dc00e89ec81b300744eb40818092036c1418abf15ae3b740bd404980c204e406d80050506003cbbd827701d2012455f8adb14f22b443c282ef03b60cd406c866d153a020440a92db00a6096c55c820d05210126002977b1f96003c14180f5020a090c05889ed1272413c5a0878516860aa41ac8048820b003c002977b0032035407b87b925b6041410690b881eb03543a3866d01e9041606a825b26ee1d1c07acc8112fe2cf2074ca8b17322ebc57d8ba5060a1e1419a95e881b70184aeb821d0dd603a42ce80db05062afc8cd8b9901aa1bacaeb821d01d2322400e8b3101ea155ca5440f5850627b2074c0052ef658a206dc283003a275c01993410209023e76a83d10bf64f6a044c0052ef50186030801d216a02242ae806a811301e44d38061003a03d485a406181122e640478079134e007400c8b3103ba322464689d700c2191432a8189190236ec621855f130a235c2fa806a811f09dc6454089803a2cc403c89a70032023c645800501aa323461d86d710921de406d8c892ef632043368089190e413c0358c430d7215741e183d701ee317c3dc872702ea4b6c12c82271f0e0c7206dcb3100f202d44d3408f803a023a044c71902ba0222047cb3100f2269c00c8665191a1e0406a806103f2310c32a8991280e32046438dbb1911022606a83af08521fcc16688ce80c327b40588b20806b178400283b52e12365a00cc1d903be2cc2002c019000a00d4c3080612eee5f3a030c68d0032001401a867309020734a6282830036054cc30868100c210b4327844908a2086c011879f011223c42dc80db054e37940a24089985a08744ed40618256001401a98610ce61a3400c848101a65314141801b02a61a0432c97771a6617840118281044623c40a2813f01120184bba879f023a06ca030c67309020394c308061058e604c2894089953a513c5f140618ce612040df81c705065d8c0d0876f019a412c7ea4019806a00143398481039a0a0c00d815330c2119c3408061085a193c22484511fc6086c011879f06de036c14082a7003227f4482808e80c3001403080350ce6120407480e5037e071c141801b02a66184340812b0cb25ddc2f0822500461e7c0d980430f86081c0c580db011a054404489ee80c319cc1418061044904ae01a83d527aa086a002c0350506006c0db81c10bc2085c4de864d2f4e085c00281b70506006c0e085e1076e00d40bf86ef137a1934311812b074a1e7c0118ed30db61a0410f905d2092371c4e6421f8046389430788a30fb637f41538de4842f0c8c0e0c1b7006a07041f98283036e1c340bf919115b6331c0958069042e0a04646421783be23d49d192c2838306dc386919102fe04ac0348283050209dca528019191a2b6c5d78877274623d20dbc151025506ce7cb8fbf1fae3d942f68fda835f0a9c1aa82b681b735f406d905c82ff04ac01a817f1be6086a0bfc0351276178c1ea83a7025705fc09541a39ea647ac1f38dca82ff00d41ea8e03014d05f68228f3307ba3d0a095c12b02fa00640e8417da94a04ae0118225006a1a04346868b025610b409f82a7120a0516153818b056e044442b413f9afa3bd482e803901b504ae141812b003a0332095c03507ee008c141868104ae038408ec01d209503867df8ee51fae370c3e640db9afa2734824405f8046))) (q (ReplayFast.packedGroup 6 0x61c3e288832bd502ee017879104ea138427182d319a902ce0798c8a805f09d4671801d168e02ec645802f19be13c49a3402f817600bc60080db003a2d1c05d8c8b016632f40ed8ce30f0a09d40618563224e336c35c8300818700bc60080bb003a2d1c6718275224e1ae42ae9153058a4462017c0bb191601e456c81f119c609d4153802f19aa041c9c840bb99c6030c600827304ea1af400e8b47017601e456c8a7103b24bec190836706a603d44d692c119b632f42b1835c818700745a380bb00f22b6453881d925f60c841b38ce304ea248407a8c710d72083a05dc27519c600745a38cdf0412220c3e2855100f22b645388341030d028e1f1802280e70a9c6be8ef480e3153c889405781fe015a036c07901bd015600d81470081014680a8f8d0496443a027c1ef02d9011618181148083010c2b240139a6a4f9c1ee8946802300440028041002200140098f808083487c82e82492309004e0088005050634948e74011800a01049c78045008200440098005050620e411f805120fa013c86582c52a89013e14180050082013c02880cd107214dc22d809d1b4101460cc8838809f0104027404580820114027c005107201361c58000808b01140208011002600141418023107208fc06e804d2b4610b453590a8809b434439890ca808b0f5402081d1008a0a0c024c01d054901160088013047e0b9a020c0410506037a020c0110026092c005403b82fa59da008c03b000200440268ef50016004c00280710d020e2c21f83e7118621ec1228823104a3fcc800927d113a364c305891b203e41242d185e920a602ec0328093009d00ee00880051b1d0046002801100aa20e4008828311f90046008901f000a0a0c3408ef5008236840008fe9013a0e2c01d8039139a116c11290491e960ff405d4041800a0a0c06f8838807f0b04a22401187aa004477a83e7014d00460088151032d00461ea803f04463fcc2f881fd000a60a434787932f2e3bf4141821920a6407c02d8041002600144be801b20b6283c21a8045002241640c9828a802354b47aa90610022415a01fc3d51c5a029a01dc38b0026001414182b10a8e10ea009c00520be001401d803f0002004a01fc005242a00ec01185d31b661a0401f8f4507d20a048a18ed32eda012445187db2dc20ad400080c2807f001401d8223000201ca01dc5d3000a36cc1418681071600fc01d805101463b4c90a83e30df6183c02388a1050220a4024839707fa10b40c8806c814752bc002905f098a00ea028c005228500ee028838b009a09dc002800b12fa0894051824b2446450c01d8065050202ec1fe903f02120014906838b04ee4e3c6c7862f037a0b1422f91f90a6a3584109819d146900ee002800b0496487c01d82770d0203b49c780e1138502ee00282812ebe5e6402440a3800a0f5488b821b2ebe390c96b82c30ea50146002804d0016058401d80050d02092c90f89cf2285013602683d500a2029a038c5d30175014602680051f020f8c028815120b10146002800b0496054490a404d809a09dc002938f1b1e18bc9668000809b0014340800b1b1e3e04111800d0be227dc000400d83ce3fca005c00d000a363c003c00b1dca001c7eb804d07c605447e9404d801a00147eb800b1dca4e3c1118f710be23f6434080071eca177c0fd838b06f636ac768842d259a239c31f889b263239fc44783031fa21a647c5400b801a1a040038f650bbe0e2c3cf806900163dc47eb95ed15d9002e005800d000a001c1c5938f12363f5c9638d7e801701a400680050d02001c7b285df07161e7c411882b104a49f43da889d271e3f5caf68aed0c1e182c0388f710dde0a042d185e90016013448d8f971f924b1c024804f8816119cb31400d9f2e001c7b285df07161e7c0278fdb0572082c3ea889d0fae20140518fd713ca1c44a9c82f51fa63efc16491731f2e3d947eb89e50019013e02780a3000e0e2c3cf8f971fae01449c78d8f0c5e296c0de8223258e3dc42f880791d7e0a1c7e9814b06ea2704480826d019d01460278f971fae001c1c5879f29f6187c32b8223085a21547b891931fa5013e02784070146013c003838b00a201e4143938f1b1e08948bb84d5036a55ca070c62f2599014602880a3009e03842f082250bfe390c35486a1092a282c40040e18146001c1c595ed1fb24e3c317845f120d013e7e98fd70256001c7728fd307ca0e2c1fe8fd700a2028c070804d009e3dc4101975f2aea3b5413781e525a60972070c00707ca3d942ef838b0f3e01c469d87b50f5e20ac45187d5025e183c10584a90c8e0a9c7e88de11fb101460038ee51eca177c1c5879f00a23efa051c00701463efc7b285df07161e7c0708ee500a33f5c6e280508147028c7e980071eca177c1c5879f1f2e0384772810b096e12cc2548fdb1faa3f44709847f1fae0ff44a1975f1ee1042e7cb80071fa63d9477283e51be21eac6b982ab1ee23f6c7c5821524a103867cb80a31fa63f5c02180e104463dc2070c0071eca1bec1f1838b0f3e5a9415a82ab1f420c5c7c540a381461bbc12980071eca177c1c5879f01c23efc7eb953924e2226c7729263044608447b840e1814605447cb8007071657b411284c300ca17fc10a872f08fe4e3c7b280070716188c32985b10bc23f6c6b984b914821b647ea40a381463e5c0a882731eca) (q (ReplayFast.packedGroup 6 0x445a08cc02b031607fc0a882bf057253f2049c03d023a0014015970901fa09e4136809325f653c40fb845308b2113410d800b08fe134403e8c750c0e433411e82ba812700140498c35022602d458d40938ef200ac27086330c0e1a0c4588889012653947b780f48127047458c81bf016226441a0800b230a30bc5bf845113c100f608e80fd000a18cc017803d01262c3408c81dd1b762ffa049c03d038209e4002802f023a00ac270809313362ffcbf28132812700140159709023a03f4270970b1b9a3e9ca6280eb276a0d34268829903d6202a01ec01d007a09cc0d7403d807a00146e694f1012600cc90e40938d760ad201ec005005e1dec08e842d01fa119c2298459089a008c005825b2eba00f431991451d6a48848fd86050de2024c1cb882324fa102c30c86e2823309fc13c41118bc21c1436540fd82e207142d895a5005605440e28119022200141128f2105b208541ba85f901f905c60028119038a264c143837506e656cc3298623023a58ec82695a5039205c40eb827305390a1e0e28119000a0474329862306aa07260ff819917c102de7b980b682330a1c01580050232143c3624119800a264c0e295a50232178c14382b71f96086c0e492fb0ff25c2c1b04119800a264c14381c5005658ec32996b92b12046415082932aa22002150c0050d8a3d34370901707650a4e0028993038a5ae4ac48119050e0adc7e5821b03822fdc0e4802f1002035c97d877b015613e49fa8be2850f1ec40e2c28705260a8415e8279001e0714a78826d9c160d547d341c5850e00ac0078501038a2ac4149826d255e002c1e6821b055d0afe0a88f04857b0a1c286802a85430a1c015850d000a1232149c28703165bf43654287920a0a1c0e28138850f0714baf818b1562086c0e4c02b09c20014319802f03822ffc8748bf6838b00ac287811d085a24141ea802b000a1b140c58279057635f40004197a27a21f41c9402b920a1004002802b0222264c1504191800a264a09cc007044902869a883fa805700ac09c80a082e30014ac49709038a0b6c65d837514c504e604692b8814300ac0028f21011a4c149ed8139003a0de48c580a10dca0d545058cba805b003c487402b800e00141128027a5723c82003c01d0086009c003800502a25c244c9835506a600b4246802a805b00143869313306217841da81710c5600b40e44007800a054400386ef1aa64642003c027058a0a9c0029709004e054408e842d0e1a051c15f80a707160a4c11182df000e09cc0c8877700c2402a0c8c147298a03ac7e1805b0081001e0c88007014e00f41c582a7000a37341b3834306920a1c0cb82bd0ad5009e00e80052e120b84171815100920474013845d13321c3442e800b232209a412d805b04350b8e0248151023a001422682e308fe027c6e642e382a20474229870d0eee002c8c8825a85c300144c9970902a2178432998010242027c6e682230856072216bcbab02a6501c57d42d3823a1134ae142d184ea2c4c610940703b502de05b800a859f0014790419b9e0a53f488b8e810572066c39f4295943a42cc526412b852a0094058812a859b11fc6e642cbaae210c2164c53d27510b0e002840685830014329963b1865006e33d801a8577417444a901e846709cc1a2980104664faa070c6632d6d02ce0ef80e08037006c33b407980f202ca02ac07900a901f603c807c806b006c01a40418036010215ac0790e550ace03c83c2824b006c09241c980360722120c01b0481056603c8158855301e415442b18036175a157c0791d390ab603c902082d701e40b542a580f21ffa14fc07913890a7603c87ce8537006c3af429580f215b2052c01b01490a4603c8674816f01e405b428f80f2167a024c07900910a3603c909a851701e4852428980f241e2143c0791ba5063600d818c850b006c6b6428380363742140c01b1ced09fe03c8a2c84df006c4a0426d80f2379a134c01b14dd099e03c8d5c84c7006c5d1425d8036276212dc0791271019e00d806684b3006c507425580360a6a127c07904d1091e00d9154847f006c52a4239803625ea117c07913dd08ae03c907c843f01e47bb421d80f2427210cc01b0e41085e00d8c3c842301e4a2f420f80f23682106c01b1259082e03c89dc841301e44e5420780f211a2101c01b071905be00d816e83fb006cbd041fb803625a20fcc0792e49079e00d8966818f01e406341e580f22a1a0edc0791545073603c8a98838701e454d41c180f22a720dfc079154d00c600d8030836f01e455d41b380f22af20d6c0791571068600d85c8831301e4539418380f22a120bfc079152105f603c8af282f701e4569416180f22afa0aec07915a1054e03c8a8a829701e456b413f80f229f209ec07915d504be03c8af0825701e456f411580f22a82089c0791551042e03c8ada821301e4573410780f22a3a07fc079152903d603c8a7481e701e454040ed80f22a0a070c07914fd037e03c8af481bb01e455940d380f22a4a067c0791549006e03c801a819b1914061c011005d02ee06981b11add02ce65f8acf196e32d427391c08033078400c800f191101c60388cd90a863332017c02f2dfa337c06180b304ea00bc03c854f045a31c438d8ad903c2600cba380bb064246ac60040c399be02cc05d802f30060c8413a8b470aa201e456c81e114e2) (ReplayFast.packedGroup 6 0x142c07e802b0c8a4852073c01101cd03f64a28beb09ce2fa2010c4eb0daa13240d8802081d32c2c073cbf117de501c0e140e59ee6002a06cc0111b9903460ec810481930cbc07440c5818a064a00cc1df003102ce17280068153007406440a1800a5622049c0052c75022e0029708810f4bac003407f8bc6001c6f985d5074d01de142857480eb001415840538656014a020c0430ecd00be61b81ac805319f433d8776804f5bf400340098baa001e00380270a0a0022003cab1004e0b0c00384e1003a002408e80050c6600a471c83ab099600cc13a877b005e2d7c09f97e501a205045ac93b50ade265c740402f800a001c01382c30052002471c84cb006609d401781dd021100ce01191171e5e12c4201402f804e00740588ff7001500a600e8033000a00bc01384e1023a18cc014844d08b2002c02095810cca198c16b847f02ba02d459e4041968a02c40a54029803a00cc04982a7023a10b44fa4027801204ec0498009023a00140138029078209a4020807508ae0b541f691a880eb024c013800900520f04134800513264cdc00e8075043e07bc0a68dcd23163eac2154075804e002401483c10126047403a845d05360ff203ac027001200a41e08041012609a408e844d011a46a2020c0050c4a4d5cac48041231500a6013808d07f6009e004802700ea13743ad876b1c76001c00e8028804f002403b80270bc20e42013c077000e007404982a7023a10b409c975f00fe178c89680272aea0754b8a8273276a0364c2281f4804f0014003802680ff001cbaf8009000a2da400286532c76001c004811d2e2a09ccc22879914c6134c453800504ea0074bd1807e80ef1c3400486df000e024c361870f0f220894032975f0bfe0b3c110807383fa11fa004c009012500de1a1837506e605da014c005232200ec38682b4804310f426b4009800a264c01b807305860084002850f0d8a0d247fb8129004200dc03982c3000a143c362834902a204840048029023a1dcc1fb8e0d077a447411f4073806e073c039870d006e00a424f8021023a001404383ed05aa114c0818225232201dc0da82151441021e0148005024e15bc237827500ff1c344cb876116c604f4a038d1480e700dc01085e10d8e60c4039822309bd01ce1128273206d00de014849f0042047400380370bc21b1c3c897470ade0b0c09293133062188c11282730e0e0054108972e806f001c01082a700520474216800500e6144437787912e8e065466081ef0ade265c0bb80630346021c3d28037181501ce558807f01e20a9c014811d085a00742b7899700e501fe0108029000a5d1c0ca856f114d008600280211b9901ce23780a8804301cc00380210dde130c00382a7023a10b431b8ab10046086c6be904920ba26bc77a4073804201cc111807f0a1e0282043c0871afa41c4605875520e9021e82091cb2bba469203fc00500e6099c132899300520f54153811d085a063423f85e3082a1134140899713e901ce0108519000a264c010832d2e12178483194fb0b12562421586671f86071c07380050bc2562408e80052e12593422b8281006a2002010c021000a1e64153811d085a001c09c8ed513265c2479086ed14c6178c10d80610235008601080052e12264c3cc84df17ca3c842f1813080430474075867d0fc61054010826880cf333c15682948073081c04540298052047401c807f00e6024c0438067082210645f28225229a0b1a033c0052e12264caf287590eca5ec43628483011a019a043c029000a5c244c980b280ff00e4014811d000a01fc04383ef1c1a4ed46e680e5023a00a403984111fee1172072c3490125021e014803900e60fdc046803880ff01cc1fa80731f5600ac002970900fe1d94b5c8727231638ac0fc925504c60d24072950e80ff01cc002970901fa462c715808700fe104412c40fd800a5c24b1d86530c46105c22e947b04220f4a039c00513260b542f196b92bc900e60148005132600e431086232bc900e60388005000e194ca7d85e3044a3b541538007023a10b4011821b00e635f401c904920ba0aec21340b3a0c607f4a2a852c815332cc834408b94ee02cc1484029822204740028993264a1134014808b0152023400340a9a60a4c4c29a408b8052047404981290ace00144c980fd264a5c2422c8453089a354c045800703965b0c896853523a60ad406d876313c609041398efa8117019c0458147029a02a4b264067a60a462c10b4029823a024c0948567000a264c07e932508b2114c1618151029e019c28886c506a20fdc08c83bd276a08e4134816d0051046608e84531d0d019e0a48151023a0b0c0498129000a5c242b3845908a6113428795f52e0a5ec471c853500ce002c01181731d1a0ab484c823d1ef10446090809281fb1c9c0ba932505a614c2049c0710056143c0158071000a1234362809301fa195c0b389932a660fac1f7823b003a11742088477132e274481881a9104d024e07e800500e2195c0b38993005654cc1f58459033a11343b9872306a501c6015803d800a0444015803d0a1a001c11280fd023a001401e95f52e12024c075984500e2178c1604071800a00f401580fd023a5c24049825f01d6001cafa842d13261f8c92a802308a2066c03886788127001cafa80051b9a29240f1894a807b007401e802b012604640c581ff02a2)))) (q (q (ReplayFast.packedGroup 6 0x207442793af07fe024c2a881db0162059a049c0f502764e645884089864201fc05d801d268214dca5a881d11120d2c04493b1016d022603f80bb0f160c94c0e8551183d01fe03f81bf0176077c09083370c8a153400e8eca80ff007458c8121037e09cca068b7a80f34b2c4584073adfa09e2033c36701b1017e2a5975d0e9101669c081cc807b003c152403784ae0bc44a38d35084e3d7a01ac0ab0ca900ce137831e805f041405880de8047001c22694f0801b008c005879f1f020934006402b816600bc003802b2e1a0472015c0370bc200d4235802b006500de0178008806b019c017c02b005e55742f1803381422002017c00700564bec01e82a7005e047410d842d201644bc06d859913ad00be038808b005e00ac00392fb0bc2028406c8191012601cc03f402f80560a9c017800725f60b1c8a380a702a20e2c02f82251daa13fc06d402f800e00ac97d802f0bc65ddc05080d90116024c23f807e805f022c03882cb054e0474216808b0322001c01592fb01b2008c23f847708ea49540fe82c70d560544a7e80330e7d00ae0038633064200ac04394f10a6e2dfca58811d001611344cd8563006a01c41a1802f0a0200da017c21b018600bc3bd951311aa22b4342865d0cc611ec0ae8089167900d601580070a16021a015c00705ca01c4153811d085a00ac02c80d9000e2ac401180351afa407cb7e80da806b001c03c821a805700241b88007023a5c34015870d2df606ec01a40599fba281c05e881100b102f606c8fdd0986281c4e04067aece001a00fc0d9013602fc05e835106aa08641838297086603a2004c00900cd005600a801f00f6079a008c01105a1018e008806280fb004403e4175802211b20b9c01104e905ae008816a82e3004441640bd802202f20b7c011051905b6008828a82cf0044144415780223c820aac01104cd052600881f882870044135413f802233ca09dc011163504e60088bd2826700440db413180222f7a097c01116f904ae0088c18825300445b54127802204ba089c011022503ce00880f2824b00446154121802230d208fc011178d037e00880de81bb004406e40d38022034a08dc011172904660088c7c822300445e1410f80222c0a084c0111a4104160088b6e81fb004460740f7802230c2074c6310341038618481d6818315e41f484c08153093c48c82dd0e0d02962828be481132644661402780e2009c06d96f0800b2ac40338007000a086c6e680798a0218da033c1d1023a001c03c8067089a5d9a03fd75f2cce09c2033c08700e204740c8808b000e001422e970d0ac6019c166877680cf1c3406d8067265e2b9203cc11d000e1164bb3405b800e047422c82c32ecd0166002808709863732025c0230003012c80f800104924452025cf0d00fe450a016c43902ad008601680212722003cb7e804b023e00ac97597672e0244b40308ea5043a5bd44c19114805b00b4025c0a92e0200849c8800f00163034121402daece00840f8812903ce5bf4007811f2e024e44975912d0ae60184025811d071d00860f8800f02a2010c38580210eda20440168121053608e42cb96fd2f6615cc3ad875904aa0164a2a8d8d2c5101660059191025500b60a8802d2dfa1b2c200402182a25ecc02181f1028e043c3ae8021048e016c05240218f1e1e5c3ad870b008607c4007859700165c04212857302de008402d8059235a086c9ed82b280431e5c3ad804302de148c02d95bb0041012e025884d00430fd4b7e893b0042087406d807880975ecc3ac875d0f1e012c0448009077a5d9c06097c904061f8a060c0ef0a4e11dc20f851f2ee22044134825d0d960302044c08907a216e42d6804b2f661e3c3ac81f1074203bc6c6932706d25edc086916b0a4e107c1418269225a42fc572408983e2005400f805b03cd012e0f8804b1cc24ca40aa404ba6a20814be5402181c2324c0748c990daa008456080f704ee02245cd8c8f01aa012c01280fd18fe13b41d694110162219a07ec0f7163a008207bc27d192e03a407b8c7f1db203a464c80e11926181c4a48faf118903de0748c9901c2324c07784e7023a05e40108ac10a163dcc3f580b11fc9038600e80e1192e069c01040e9adfa0082070c02501c22e6c3329133158103860108277192e03843c78c9901d231fc303850118fe00843c78c9901de13cc90940e9804209dc64b8ac1128a323c06b866300960a8a070c0210a025eca025c00f0043004464a8021003a03a2010cc951582325c3c381e100421644443814311061f14560801d03020092010cecd09c20084046804a8043325456080210022325c070822d18c2522c07740e1992a2b0405a802480432b0464a8c7f193213d4afd8887115a07840088c9701ee50ec0708b9b0cba323c1c383ab01fa002c0108f7303e6083464940fd816209f2074c0e9004903de1298dcc8097012c1fe40e98aa203ba073c50b242d02ee0e1801117e202ec06b8663003a51fc58540bb81765bf4073801d161502ee5f380fd17c604140758011003a02ec5f594c5078a03a4020939081772f8c13c810517c613b436a801d161600445f886071f2622c43df88ab10ca070c0ec867d017602c407b410584f200445f881c316ea0354332962b1156230400e8b0b03b21f04a1d806917de4e445f58517129103f65f3801d161609e40088bf101ce) (q (ReplayFast.packedGroup 6 0x55d426a8303000a1dac9fe400580620024013825f01b2135418180852aea0d0c001837514b600143f1887326ae4f340a240098012001c6c74031800e00246c7801f004f001c011c009271d007e12f890114b606f406c816b02860dd4054835e801300b40048383003d002600f82c50011007e016800901b2097c02d88388013007c01680d904be0024aae88388013007c01680d904be088c0ab801d1fee1c340048ff91a8e35e46b283e507fa018200fc199009a20dc00480470416083c7b9802d000a179c00f4005800a001c48d806c800b01740138415000a00b402380c701b2055401881eb04465c54086400580ba009c20a891b000a008c01b806508863d6400e826906a9008e002806b00b9001602e8027082a104448d805f00460644045844d2eee01c403a816d02aa055c14080051e2e0aa499789b500c20d8a02fc0371daa088c9c84037923634a47ac802700ba10b4a6280d92dfa53c41118ffb088e34d40f686f7006d009e02e891b00be5d7c013806da71e20e404e820e804f114401197770436009a035c44d1299017e02e891b00be5ddc225938e80bf02947d5405d80ba027402380ca80bb047408b403d8cca5022016c01d1bde4904023801d0416031c04b81ef126a204401685ad044a09cc7b6402d803a3fdc02380f9018e027401682c5012e082c408803d03de414449a805d008e49ac0818fee80bb09cc04b81ef20a224d404392eb044a55d41fc805981e23e7201ec08712a6610c51889e70c6207ea016c047003a031c04e80971fee021c97580f9041608440f7905106ee0ec43ac807704aa265c86c4025804a0d0c1a2822b25490096012816900de1d64036831c804b017407d8099063a1d64bde40118ef6157c1a0818f1162235c9d240038022003c012802b0022000c05d92eb2dfa1b2cb03809509990096008800301765bf413c803d02e62c4c3c081d904e6050432280b1286d000e008807300b200b401e81df00221bbc0358003024a05cc09d89452c0e157419c93fb02561c7c40e80f70f7e03446ba80fc800701ac02c802d007a0d9c008807f00be0094b298b15129a251429b856316222c5c2a486630e321d24001833e80bf01fc016803d00220ce49fd881d102e206c42788b9115a01f40778c09131a263c2ae8923030a17d44a292cb00be1d3438a87170652190405680d7107d01f69fd8817117220744098339002200b42859387129a1d6c2b1807d030a5a74c0c8c1c80fb00f49fd881b115a205c45c83390dde0044365802d183e309cb038923128a485c194807d182901fe02c802d007a0044939807f162a2514588407f80b200b401e801108e20bb42a48b0680d70164016801100d605cc09d84e71486152409c406b80b200b401e801100d61ac440c881d11821f2403f8b13071249cc077894d0a6e158c8a88c1e80ff1b54273962e80d71bbc03f802d06ce00442a4806a80ff1bbc00886cb005a581c27380e680bf00f40ef812b025a301202cc00f002100b60088073007a01640ef83670022017c03f898917ee198c06b800f161a3a949fd9273272a1ea40b7881d015e02b43df8813109e4b0c9e3847325461eb493e81230a9600b203fc05908ca00f202fc059007a119403f86ef00b200f4008800f161a49cc5fa8dbb00be2ff203fc3670022003c705405980b209e40618011001e04ec19c807f06f2022409280a1012604ac1e583ad0d9605ccb0391e28143008400840938022003c09d8dbb01ee3b8c0b9408983e2140494793911eea293c00a8203010609bc49a407f8022003c09d8279027202e40b9403d807a0166b7e8010807b004401e800f01ea15740ed403d84f200f40498089022609cc0c1866500b219146d78345115201fc07a4093807a0c84044d2fb002101fe45c85f503b500f608980110176191419b803d0a9901f627080d70df618741ad836c802301f405d801100fe022409d809312f10226008817902e901f6044827900fe004408981e100fa23dc0b9407d803a220c3e2813b00fa0d042ab818681130224c01401180fe0774008801d01e900463228089000e00440d280ba8023004404497eb000e01fc0448645230e1e1c0f086cb133a488c977944104e65822008c07f014e02842a7801081431e1c0f092ef275251040508e0a814f501c03f408980fe02240ee808900fe02d408940938aa205ca044c0ab022601fc044813b06420d14098871b037203f43be80a701260dd4139812f016603dc29e85f327d102ce08988e10ec605cc2a7897704f24c4c270827b0e1102ae0538093064201fc32294d101564ea429b80b3162e0d4c9d88a2e816702241a2807f064202aca4580b306662f6a059c273011102ae053807f0642191404480f5068a073438d8a2703b5029e044807f03c2044c07a834500b209cc0c1409381120c8403f80930226045407a8663068a073438d8ef10a9e076a049c07f03c2024c00e813b1622198c0538537214d029e03f813b06a619141ab93ae812701fc0f080890642024c0538131025603dc38d816301ae1df4a77853d29a22204a5482452965029e03f80a705923052053c66330d201fc3c381e111122d9c2c740a184e62bda049c321068a04ec5368b1681130c8403f80bb0f1652d440e88890f7e00741a593410112024c192981d019e36b460a409380fe02ec9a08537296a) (ReplayFast.packedGroup 6 0x894bcd803a8007094c01040018002000a020c2a7046500fe1538044807b094c027401b803641da01bc01b204d00ce00d90028053006c8374025803641b2011c01b2059008606c8017013d006e013808d004200b400d4021804a008c010800d00e2002414a824b116500961118147001a4c4c0cf870d24a2008400e823706a60ba4021807b04e6010401998012c25008e3658021811a07440468147029a007410f81510036021c011802102ca46f4109402382a2006c0438147029a007410f807b0536117a005c005044a0234005400f84e6000a005c0090ef2000400180d5003602c40ec943300461ee4029800b001d008e05881d900021014001400f81aa00f408c400380460364221800900460364007892100061aec01280712dfa050436584f301861914911402580460364007892100e2000c01296fd00524bec36581ed060600340cb40298012008c06c800f12425812011c049006e008c1a080288047008c0338b9f001e05fc08880070c8a00947d480b10053007458040238282019c5cf800f02fe0444190834506862c0400180b10aba1afc0c393ed29a9003e00e8005007e003c01186ef006e1de40bf811116020764058864500524fba007c00f00464bac00b80090e3614040a086b9009a012c087404d80121ae40ad80c90aba234c46b88c10f925d4406981071292054a025c8210fa2005c46a8afb115a181c7c94023809200dc5c98023001e2be2011c1e50236012c5c3927317160ce402480371726008c5c885631b7625345c6971d1711012e02580171711012e0148049172e00dc5c9811b03ca181c41080b100f23e4a024c6ef008f001401fc4df0011008e011814080730d240014037806e007406981dd031100de00e80b5160a043c0f081410d72153c322815e806b003495c40298aba0502011d3fb103a1f2419c855d22a1006e00080d8803303640008017811a009a000c01b001a09cc00486ef002e00ac002800100324f9c69e8607227a1bdc011803f00524cf40b84029801200ac69e913d0dee0b14011c02b18b6488c12582948033000400b802b000a0894034801900960f8c7cd4019800200141128017006e002437d86f92a760062000c01b001a005c0028001041e00a441d40018046009c00b800909da13d400d82010716003413986ef000a01a4107800101c6026c41d90330ed61d74a4693db0b2a124c1768c548047006c006802b041e026c7ce401b80360024006804900561104260401b802e00348968017001a006c73e802b026a00ac060401b801a00244f1802b1166092462d40198056392a00bc273019a002437780170056450a00bc253010100360a880268013003400b801905d2002401a8005044a00ac0118f9d003a015a004c01701b2001400684e1003624a41388009044a1c34a9d8235006f00ac0518f80806b005c06c8261000a00341128019058a051c3868101029e03841a840318c8a049a00bc02d002e008e015938e802f008c016801906e600343c88009000a00c41628003008a005c989870f044a00d436f81e8806b00ac79a8a0d10660aac125805122160f7487e4017858a1c0c52b81d3002e23e2018c023001a1e44004802b0e1257d40f185e70db61b749999705043500be1a18002804700641b980630019007e02b938e803300640248026801b0014112801d003e003406c80090056001404180230356015c1478fc30ed61d74724948d00520804a118058804700ac9c7800d00f603641308054803f012400cc02b1b1d0036139800d0032007400f817d03ba03b200fc01d001a006400f866501aa2db43c381e12882285c2c7401f80322f140ee8b048033042400e80df016a0412006c00f001a047c017810501be076497d832128661eec3e281730aba061a008c9210005003600781f70f2e004400189210b3600649c08b2f001a06ca00cc0ff001a2c12008c00f000a0044a578d98802314dc008800d160a199419e86bf16c5004607f8665067a1afc09e400d8c8a1dec00881d901622644a1b8bc10ac62eca005c025001500260618009001a5bf43cb801900de31cc1398baf2fe21c7200cc0092dfa042c06680c31692096c00881d91322195465f8cdd1b76331a006c009019a001406c8253004e003400c80eb004610b423f801f029210544eb82090ad1008e0ac800f019a00ac4eb82431f5100660068009005600640ac8d8e8033003401380d904a6002406680c3085a007c4eb833719e205846408569003200d200fc02b000a40d48c29087026e174c0489168801b002419096fd01b2002406680c3000a042c646801927a21ea440b8cc70fca3f0c1138251001e096a004c01d006e0334357802700d200c4061802b008e007c13982d700123f3401288a9001a22e4a6a853708c10036011802b000a2104006401f818600e400f865b2071011e06189d706820a7c1398b4515f60784a4c401f803e030a01bc027250a008a018c42d045e0392013c0050449008e6678ce10216078450d8a19018603342a7937b214e057c330865f0b9e1ad4a38401f96620774644400981864e0463781dd1651001601580050046097c00480d925f6009c721801e804f001412f80d90f2e07dc97d8a5b037a15245224009800a097c00492fb01b10026004830309aa5112004c25f01b20d0c26a400580620024013825f01b2))) (q (ReplayFast.packedGroup 3 0x600c80070186003404f800300121aec0058001005600140128029044a01a41188129027e0314020400780121914003802b004e00da003c645001a00ac01240038032000c975801900065bf400792fb002200f401c802b000a007c11240038042006c001804709ea13c400b817a80070064007800d0042001c02386ef000600bc01e8025006619141148132803700c4024817d0036005c0a5401b824e001c303801a8043005c01040278df6006a010c019001a003c00480210076078427a80c3004e01a4a4c402180320024007800d00765f94061823100d24ae4010403b8032002c04f8019007200bc59681288043) (q (ReplayFast.packedGroup 2 0x13d4007913d05d607bc04f801501ba0dd4aeb933d011e00b401f8012801f002400380c309ea0004001801d01e64c5c00c81ef0006001c000801d01e60cec004802b000a0bac06e8035267a4f6c02b875b004600fc9c74001802e0064000800d25d5002e97580188003002c00480070186000427a801d0251) (ReplayFast.packedGroup 0 0x5c00080070006049c006800a8007006400380c30012000401580050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37992 : (runProg 6 (evenMask 217) (s37992,get4 s37992 0) p37992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h62 h74 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4540,Z7813,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5548,Z1873,Z1873⟩,⟨(R Z2645 u116 116),Z6428,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u84 Z179 84),Z3758,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u84 Z179 84)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4765,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2028 u104 104),Z5709,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6600,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z393 88),Z4006,(R (R Z7613 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1471,Z5098,Z1471,Z1471⟩,⟨(R u76 Z2275 76),Z5829,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3096,(R Z6781 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R Z693 u10 10),Z4372,(R (R Z7713 u40 40) u104 104),(R Z693 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z6942,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7233 u82 82) u92 92),(R u65 Z25 65)⟩,⟨Z969,(R Z4596 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),Z969⟩,⟨Z1913,(R Z5568 u106 106),Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R Z6472 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,Z7421,(R u65 Z233 65)⟩,⟨Z1285,Z4818,Z1285,Z1285⟩,⟨(R Z2131 u106 106),(R Z5733 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4044,(R Z7643 u92 92),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1500,Z5117,Z1500,Z1500⟩,⟨Z2327,Z5869,Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z6838,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z721,Z4410,(R (R Z7734 u40 40) u104 104),Z721⟩,⟨(R Z1759 u106 106),Z5462,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2511 49),(R Z6210 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R (R Z6985 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R Z7253 u82 82),(R u65 Z62 65)⟩,⟨(R u22 Z1084 22),Z4644,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1944,Z5605,Z1944,Z1944⟩,⟨(R u62 Z2764 62),Z6512,(R u62 Z2764 62),(R u62 Z2764 62)⟩⟩,⟨⟨Z286,Z3860,Z7451,Z286⟩,⟨Z1321,Z4850,Z1321,Z1321⟩,⟨Z2191,(R Z5761 u106 106),Z2191,Z2191⟩,⟨Z2989,Z6660,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u79 Z555 79)⟩,⟨(R u62 (R u22 Z1520 22) 62),Z5151,(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨Z2353,Z6000,Z2353,Z2353⟩,⟨(R u62 Z3202 62),(R (R Z6865 u40 40) u104 104),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨(R u79 Z745 79),Z4458,Z7758,(R u79 Z745 79)⟩,⟨Z1800,Z5501,Z1800,Z1800⟩,⟨(R u113 Z2535 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,Z7004,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),Z4698,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1974 u104 104),Z5654,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2811 63),Z6552,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3883,(R Z7567 u92 92),(R u79 Z335 79)⟩,⟨(R Z1389 u92 92),Z4878,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z5784,Z2242,Z2242⟩,⟨(R u127 Z3051 127),Z6721,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4328,Z7691,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2370,Z6064,Z2370,Z2370⟩,⟨(R u127 Z3252 127),(R Z6907 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4504,(R (R Z7780 u40 40) u104 104),(R u15 Z767 15)⟩,⟨Z1828,Z5530,Z1828,Z1828⟩,⟨(R u113 Z2572 113),Z6330,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3505,Z7027,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7201 u82 82),(R u1 Z7 1)⟩,⟨(R u22 Z882 22),Z4548,(R (R Z7819 u40 40) u104 104),(R u22 Z882 22)⟩,⟨Z1893,Z5553,Z1893,Z1893⟩,⟨(R Z2669 u20 20),Z6448,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3762,(R (R Z7355 u40 40) u104 104),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1235,Z4802,Z1235,Z1235⟩,⟨Z2086,Z5713,Z2086,Z2086⟩,⟨(R (R Z2885 u24 24) u40 40),Z6612,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z4018,(R (R Z7617 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1481,Z5103,Z1481,Z1481⟩,⟨Z2285,(R Z5839 u106 106),Z2285,Z2285⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6811 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z697 u10 10),Z4381,(R (R Z7717 u40 40) u104 104),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5444,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u40 40),(R Z6190 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3273 63),Z6960,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R (R Z7237 u82 82) u92 92),(R u65 Z29 65)⟩,⟨(R u22 Z1025 22),Z4610,Z7836,(R u22 Z1025 22)⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨(R u113 Z2739 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3827,(R (R (R Z7427 u40 40) u92 92) u104 104),Z244⟩,⟨Z1289,Z4823,Z1289,Z1289⟩,⟨Z2138,Z5739,Z2138,Z2138⟩,⟨(R u113 Z2956 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4136,(R Z7648 u92 92),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u62 Z1507 62),Z5128,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2338,(R Z5964 u82 82),Z2338,Z2338⟩,⟨(R Z3175 u126 126),Z6843,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z730 15),Z4426,Z7743,(R u15 Z730 15)⟩,⟨(R Z1763 u106 106),Z5467,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2522 49),(R Z6220 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3327,Z6990,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z68 65)⟩,⟨(R u22 Z1094 22),(R Z4658 u106 106),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1956,Z5615,Z1956,Z1956⟩,⟨(R u62 (R u22 Z2771 22) 62),Z6528,(R u62 (R u22 Z2771 22) 62),(R u62 (R u22 Z2771 22) 62)⟩⟩,⟨⟨Z295,Z3866,(R (R Z7469 u40 40) u104 104),Z295⟩,⟨Z1341,Z4854,Z1341,Z1341⟩,⟨Z2214,(R Z5768 u106 106),Z2214,Z2214⟩,⟨(R Z3013 u126 126),Z6672,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4176,(R Z7674 u92 92),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1538,Z5155,Z1538,Z1538⟩,⟨Z2357,Z6008,Z2357,Z2357⟩,⟨(R u63 Z3235 63),Z6869,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4476,Z7762,(R u79 Z749 79)⟩,⟨Z1811,Z5509,Z1811,Z1811⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R (R Z7009 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R Z7283 u82 82),Z141⟩,⟨Z1167,Z4710,Z1167,Z1167⟩,⟨Z1989,Z5661,Z1989,Z1989⟩,⟨(R u63 Z2821 63),Z6568,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3903,(R Z7576 u92 92),(R u79 Z344 79)⟩,⟨Z1395,(R Z4886 u106 106),Z1395,Z1395⟩,⟨Z2247,(R Z5797 u106 106),Z2247,Z2247⟩,⟨(R u127 Z3062 127),Z6729,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4340,Z7695,(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),Z5185,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2389,(R (R Z6074 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u127 Z3256 127),(R Z6913 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4520,Z7790,(R u79 Z787 79)⟩,⟨Z1838,(R Z5535 u106 106),Z1838,Z1838⟩,⟨Z2594,Z6346,Z2594,Z2594⟩,⟨Z3536,Z7032,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7222 u82 82),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z4568,(R (R Z7823 u40 40) u104 104),(R Z940 u20 20)⟩,⟨Z1899,Z5557,Z1899,Z1899⟩,⟨(R Z2673 u20 20),(R Z6456 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R (R Z7379 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1262,Z4809,Z1262,Z1262⟩,⟨Z2104,(R Z5718 u106 106),Z2104,Z2104⟩,⟨Z2912,Z6626,Z2912,Z2912⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4026,(R Z7631 u116 116),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1491,Z5107,Z1491,Z1491⟩,⟨(R Z2289 u106 106),(R Z5845 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6827 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z705,Z4388,(R Z7724 u116 116),Z705⟩,⟨Z1730,Z5449,Z1730,Z1730⟩,⟨(R Z2479 u40 40),(R Z6196 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3297 127),Z6970,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7244 u82 82),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z4624 u106 106),Z7845,(R Z1070 u86 86)⟩,⟨Z1930,Z5578,Z1930,Z1930⟩,⟨Z2750,(R Z6492 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u22 Z261 22),Z3831,Z7436,(R u22 Z261 22)⟩,⟨Z1295,(R Z4831 u106 106),Z1295,Z1295⟩,⟨Z2144,Z5750,Z2144,Z2144⟩,⟨(R u62 Z2966 62),(R (R Z6647 u40 40) u104 104),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u15 Z525 15),Z4146,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u15 Z525 15)⟩,⟨(R u22 Z1511 22),Z5138,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2344,Z5980,Z2344,Z2344⟩,⟨(R u62 Z3194 62),Z6848,(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨(R u15 Z735 15),Z4436,(R (R Z7749 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1787,(R Z5474 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2527 113),(R Z6230 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,(R (R Z6994 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R Z7264 u82 82),(R u1 Z92 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4668 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1960,(R Z5635 u106 106),Z1960,Z1960⟩,⟨(R Z2800 u126 126),Z6536,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R Z299 u86 86),Z3875,(R (R Z7473 u40 40) u104 104),(R Z299 u86 86)⟩,⟨Z1356,Z4860,Z1356,Z1356⟩,⟨Z2224,Z5774,Z2224,Z2224⟩,⟨(R (R Z3017 u106 106) u126 126),Z6696,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4184,(R Z7681 u92 92),(R u76 (R u74 Z606 74) 76)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5160,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2361,Z6024,Z2361,Z2361⟩,⟨(R u63 Z3240 63),Z6877,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4484,(R Z7766 u116 116),(R u79 Z753 79)⟩,⟨Z1815,Z5517,Z1815,Z1815⟩,⟨(R u49 Z2544 49),Z6306,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R (R Z7016 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3733,(R (R Z7287 u82 82) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1181,Z4724,Z1181,Z1181⟩,⟨(R Z2001 u40 40),Z5669,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6576 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z3963,Z7584,Z364⟩,⟨(R (R Z1415 u12 12) u20 20),Z4898,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2254,Z5807,Z2254,Z2254⟩,⟨Z3080,(R Z6753 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z658 79),Z4350,Z7701,(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),Z5418,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2398 u126 126),Z6088,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3260 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4528 u106 106),(R (R Z7797 u40 40) u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1859,Z5539,Z1859,Z1859⟩,⟨(R u49 Z2598 49),Z6408,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7177 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7226 u82 82),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),Z4581,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u84 Z950 84)⟩,⟨Z1906,Z5563,Z1906,Z1906⟩,⟨(R u49 Z2712 49),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,Z7394,(R u65 Z225 65)⟩,⟨Z1274,Z4814,Z1274,Z1274⟩,⟨Z2109,Z5723,Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4036,(R Z7639 u92 92),(R u65 Z449 65)⟩,⟨Z1495,Z5111,Z1495,Z1495⟩,⟨Z2316,Z5853,Z2316,Z2316⟩,⟨(R u63 (R u62 Z3127 62) 63),(R (R Z6832 u40 40) u104 104),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u74 Z714 74),Z4402,Z7728,(R u74 Z714 74)⟩,⟨Z1736,Z5454,Z1736,Z1736⟩,⟨Z2503,(R Z6204 u82 82),Z2503,Z2503⟩,⟨(R Z3316 u126 126),(R Z6977 u92 92),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R Z7248 u82 82),(R u1 Z39 1)⟩,⟨Z1075,Z4634,Z7851,Z1075⟩,⟨Z1934,Z5584,Z1934,Z1934⟩,⟨(R u22 Z2757 22),Z6500,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z269,Z3847,Z7442,Z269⟩,⟨Z1303,Z4839,Z1303,Z1303⟩,⟨Z2153,Z5756,Z2153,Z2153⟩,⟨(R u62 Z2977 62),(R (R Z6651 u40 40) u104 104),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4158,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u62 Z1516 62),Z5146,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2349,Z5990,Z2349,Z2349⟩,⟨(R u62 Z3198 62),(R Z6853 u116 116),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R u15 Z741 15),Z4450,(R (R Z7753 u40 40) u104 104),(R u15 Z741 15)⟩,⟨Z1796,(R Z5489 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2531 113),Z6256,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z6998 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z4684,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1970,Z5647,Z1970,Z1970⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z6543 u40 40) u104 104),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,Z7484,(R u15 Z320 15)⟩,⟨Z1382,Z4865,Z1382,Z1382⟩,⟨Z2237,Z5779,Z2237,Z2237⟩,⟨(R u63 Z3037 63),Z6710,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4320,(R Z7687 u92 92),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u62 Z2365 62),Z6040,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u127 Z3248 127),(R Z6902 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4494,(R (R Z7776 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1821,Z5523,Z1821,Z1821⟩,⟨(R u49 Z2548 49),Z6318,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R (R Z7020 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3741,(R (R Z7291 u82 82) u116 116),(R u84 Z173 84)⟩,⟨(R u88 Z1216 88),Z4758,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2019,(R Z5690 u106 106),Z2019,Z2019⟩,⟨(R u127 Z2849 127),Z6588,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3992,Z7592,(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨(R Z2264 u12 12),(R Z5818 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3087,(R Z6760 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z671,Z4358,Z7707,Z671⟩,⟨Z1659,(R Z5424 u106 106),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6100,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u62 Z3265 62) 63),Z6936,(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨Z811,Z4536,(R (R Z7801 u40 40) u104 104),Z811⟩,⟨(R Z1868 u116 116),(R Z5544 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2633 113),Z6416,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R (R Z7190 u82 82) u92 92),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R Z7197 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4542,Z7814,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,Z5549,Z1874,Z1874⟩,⟨Z2652,Z6436,Z2652,Z2652⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3759,(R (R Z7346 u40 40) u104 104),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4766,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2029,(R Z5710 u106 106),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6603 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z401 u104 104),Z4008,(R (R Z7614 u40 40) u104 104),(R Z401 u104 104)⟩,⟨Z1478,Z5099,Z1478,Z1478⟩,⟨Z2276,Z5832,Z2276,Z2276⟩,⟨Z3100,Z6782,Z3100,Z3100⟩⟩,⟨⟨(R Z694 u10 10),Z4374,(R (R Z7714 u40 40) u104 104),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6943 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7234 u82 82) u92 92),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4600,(R (R Z7832 u40 40) u104 104),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1918,(R Z5569 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2732 113),(R Z6474 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,Z7422,(R u65 Z237 65)⟩,⟨Z1286,(R Z4819 u106 106),Z1286,Z1286⟩,⟨(R Z2133 u106 106),(R Z5734 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u74 Z491 74),Z4130,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u74 Z491 74)⟩,⟨(R u22 Z1502 22),Z5118,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2328,Z5954,Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z6839,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4412,Z7736,(R u15 Z726 15)⟩,⟨(R Z1760 u106 106),Z5464,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2514 49),(R Z6212 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z6987,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3672,(R (R Z7254 u82 82) u116 116),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u22 Z1085 22),(R Z4652 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1948 u40 40),Z5608,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2767 62),Z6520,(R u62 Z2767 62),(R u62 Z2767 62)⟩⟩,⟨⟨Z288,Z3861,Z7459,Z288⟩,⟨(R u74 Z1324 74),Z4851,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2203,Z5763,Z2203,Z2203⟩,⟨Z2995,Z6666,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z556 79),Z4170,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u79 Z556 79)⟩,⟨Z1527,Z5152,Z1527,Z1527⟩,⟨(R u62 Z2354 62),(R (R Z6002 u40 40) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3203 62),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨(R u79 Z746 79),Z4462,Z7759,(R u79 Z746 79)⟩,⟨Z1808,Z5503,Z1808,Z1808⟩,⟨(R u113 Z2536 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R Z7006 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R Z7278 u82 82),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),Z4700,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1975,(R Z5656 u106 106),Z1975,Z1975⟩,⟨(R u63 Z2814 63),(R Z6558 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u79 Z340 79)⟩,⟨(R Z1390 u92 92),Z4879,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z5786,Z2243,Z2243⟩,⟨(R u127 Z3056 127),Z6722,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4332,Z7692,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5176 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2376,Z6068,Z2376,Z2376⟩,⟨(R u127 Z3253 127),(R Z6908 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4506,(R (R Z7781 u40 40) u104 104),(R u15 Z768 15)⟩,⟨Z1832,Z5532,Z1832,Z1832⟩,⟨(R u113 Z2573 113),Z6336,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3506,(R Z7028 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R (R Z7215 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R Z888 u20 20),Z4554,(R (R (R Z7820 u40 40) u104 104) u116 116),(R Z888 u20 20)⟩,⟨Z1894,Z5554,Z1894,Z1894⟩,⟨(R Z2670 u20 20),(R Z6450 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u84 Z186 84),Z3763,(R (R Z7363 u40 40) u104 104),(R u84 Z186 84)⟩,⟨Z1236,Z4803,Z1236,Z1236⟩,⟨Z2087,Z5714,Z2087,Z2087⟩,⟨(R u88 Z2889 88),Z6616,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4020,Z7625,(R u1 Z426 1)⟩,⟨Z1482,Z5104,Z1482,Z1482⟩,⟨(R u76 Z2286 76),(R Z5841 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3120 u92 92),Z6813,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u74 Z702 74),Z4384,Z7719,(R u74 Z702 74)⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R Z2476 u40 40),(R Z6191 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3274 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7238 u82 82),(R u65 Z30 65)⟩,⟨(R u22 Z1027 22),Z4612,Z7838,(R u22 Z1027 22)⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6486 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3828,(R Z7432 u92 92),Z247⟩,⟨Z1290,Z4824,Z1290,Z1290⟩,⟨Z2139,Z5741,Z2139,Z2139⟩,⟨(R u113 Z2958 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u74 Z502 74),Z4138,(R (R Z7649 u92 92) u116 116),(R u74 Z502 74)⟩,⟨(R u22 Z1508 22),Z5129,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2341,Z5968,Z2341,Z2341⟩,⟨(R u62 Z3183 62),Z6844,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u15 Z731 15),Z4428,Z7744,(R u15 Z731 15)⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6991,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3683,(R Z7260 u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u22 Z1095 22),(R Z4660 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1957,(R Z5618 u106 106),Z1957,Z1957⟩,⟨(R u62 (R u22 Z2773 22) 62),Z6530,(R u62 (R u22 Z2773 22) 62),(R u62 (R u22 Z2773 22) 62)⟩⟩,⟨⟨(R Z296 u86 86),Z3868,(R (R Z7470 u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1343,Z4855,Z1343,Z1343⟩,⟨Z2217,(R Z5769 u106 106),Z2217,Z2217⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6678 u116 116),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z600 76),Z4178,(R Z7677 u92 92),(R u76 Z600 76)⟩,⟨(R Z1547 u86 86),Z5157,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u62 Z2358 62),(R Z6018 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 Z3237 63),Z6870,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4478,(R Z7763 u116 116),(R u79 Z750 79)⟩,⟨Z1812,Z5510,Z1812,Z1812⟩,⟨Z2541,Z6292,Z2541,Z2541⟩,⟨Z3458,Z7012,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3726,(R (R Z7284 u82 82) u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨Z1168,Z4712,Z1168,Z1168⟩,⟨Z1990,(R Z5665 u106 106),Z1990,Z1990⟩,⟨(R u63 Z2823 63),Z6572,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3926,(R Z7577 u92 92),(R u79 Z346 79)⟩,⟨Z1398,(R Z4887 u106 106),Z1398,Z1398⟩,⟨Z2248,(R Z5798 u106 106),Z2248,Z2248⟩,⟨(R u127 Z3063 127),Z6730,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4342 u106 106),Z7696,(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),Z5187,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6075 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3257 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4522,(R Z7791 u116 116),(R u79 Z788 79)⟩,⟨Z1846,Z5536,Z1846,Z1846⟩,⟨(R u49 Z2595 49),(R Z6402 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3538,(R Z7034 u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7223 u82 82),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z4572,(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z941 u20 20)⟩,⟨Z1900,(R Z5559 u106 106),Z1900,Z1900⟩,⟨Z2700,(R Z6458 u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u1 Z201 1)⟩,⟨Z1264,Z4810,Z1264,Z1264⟩,⟨Z2105,Z5719,Z2105,Z2105⟩,⟨(R u49 Z2914 49),Z6628,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4030,(R Z7633 u92 92),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1492,(R Z5108 u106 106),Z1492,Z1492⟩,⟨Z2295,(R Z5847 u106 106),Z2295,Z2295⟩,⟨Z3124,(R Z6828 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u74 Z708 74),(R Z4396 u106 106),Z7725,(R u74 Z708 74)⟩,⟨Z1733,Z5450,Z1733,Z1733⟩,⟨Z2492,(R Z6198 u82 82),Z2492,Z2492⟩,⟨(R u127 Z3298 127),(R Z6971 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R (R Z7245 u82 82) u116 116),Z35⟩,⟨(R Z1071 u86 86),Z4628,(R Z7846 u116 116),(R Z1071 u86 86)⟩,⟨Z1931,Z5579,Z1931,Z1931⟩,⟨Z2753,Z6494,Z2753,Z2753⟩⟩,⟨⟨Z262,Z3832,(R (R Z7437 u40 40) u104 104),Z262⟩,⟨Z1297,Z4835,Z1297,Z1297⟩,⟨Z2147,Z5753,Z2147,Z2147⟩,⟨Z2968,(R (R Z6648 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z531 15),Z4148,(R Z7655 u92 92),(R u15 Z531 15)⟩,⟨(R u62 Z1513 62),Z5139,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2345,(R Z5982 u92 92),Z2345,Z2345⟩,⟨(R u62 Z3195 62),(R (R Z6849 u40 40) u104 104),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨(R u15 Z737 15),Z4440,(R (R Z7750 u40 40) u104 104),(R u15 Z737 15)⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨(R u113 Z2528 113),(R Z6232 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z104 1)⟩,⟨Z1129,Z4676,Z1129,Z1129⟩,⟨Z1967,(R Z5636 u106 106),Z1967,Z1967⟩,⟨(R (R Z2801 u86 86) u126 126),Z6539,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z300,Z3876,Z7479,Z300⟩,⟨Z1361,(R Z4861 u106 106),Z1361,Z1361⟩,⟨Z2229,Z5775,Z2229,Z2229⟩,⟨Z3018,Z6698,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z609 76),Z4314,(R Z7684 u92 92),(R u76 Z609 76)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5161,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u62 Z2362 62),Z6026,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u63 Z3241 63),(R Z6878 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4486 u106 106),(R Z7767 u116 116),(R u79 Z754 79)⟩,⟨Z1817,Z5518,Z1817,Z1817⟩,⟨(R u49 Z2545 49),Z6310,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R (R Z7017 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3735,(R Z7288 u82 82),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4753,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2002 u40 40),Z5670,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),Z6578,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3978,Z7586,(R Z374 u24 24)⟩,⟨(R Z1416 u20 20),Z4899,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2256,Z5811,Z2256,Z2256⟩,⟨Z3084,(R Z6754 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z659 79),Z4352,(R Z7702 u116 116),(R u79 Z659 79)⟩,⟨(R u88 Z1646 88),Z5419,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6092 u116 116),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u127 Z3261 127),Z6930,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4530,(R (R Z7798 u40 40) u104 104),(R u79 Z792 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5540,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2609 49),Z6410,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3543,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R (R Z7227 u82 82) u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z951 84),Z4583,(R (R Z7828 u40 40) u104 104),(R u84 Z951 84)⟩,⟨Z1907,Z5564,Z1907,Z1907⟩,⟨(R u49 Z2717 49),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R Z7411 u92 92),(R u65 Z226 65)⟩,⟨Z1280,Z4815,Z1280,Z1280⟩,⟨Z2121,(R Z5725 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R (R Z6633 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4038,(R (R Z7640 u92 92) u116 116),(R u65 Z450 65)⟩,⟨Z1496,Z5112,Z1496,Z1496⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨(R u63 (R u62 Z3128 62) 63),Z6835,(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u74 Z715 74),Z4404,Z7729,(R u74 Z715 74)⟩,⟨Z1737,Z5455,Z1737,Z1737⟩,⟨(R Z2504 u104 104),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R (R Z6979 u92 92) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u1 Z41 1)⟩,⟨(R u22 Z1081 22),Z4636,(R Z7852 u116 116),(R u22 Z1081 22)⟩,⟨Z1941,Z5598,Z1941,Z1941⟩,⟨(R u62 Z2761 62),Z6504,(R u62 Z2761 62),(R u62 Z2761 62)⟩⟩,⟨⟨Z275,Z3849,Z7443,Z275⟩,⟨Z1306,Z4846,Z1306,Z1306⟩,⟨(R Z2159 u10 10),Z5757,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 Z2978 62),(R (R Z6652 u40 40) u104 104),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4160,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u22 Z1517 22),Z5148,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2350,Z5994,Z2350,Z2350⟩,⟨(R u62 Z3199 62),Z6855,(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R u79 Z742 79),Z4452,Z7754,(R u79 Z742 79)⟩,⟨Z1797,(R Z5490 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2532 113),Z6264,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,Z6999,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z4688,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1971 u104 104),Z5648,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6544 u40 40) u104 104),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,Z7485,(R u79 Z328 79)⟩,⟨Z1383,Z4866,Z1383,Z1383⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R Z6714 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4322,Z7688,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2366,Z6042,Z2366,Z2366⟩,⟨(R u127 Z3249 127),(R Z6904 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4498,(R (R Z7777 u40 40) u104 104),(R u15 Z761 15)⟩,⟨Z1822,(R Z5525 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2549 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R (R Z7021 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3742,(R Z7292 u82 82),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u88 Z1217 88),Z4759,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2024 u104 104),(R Z5691 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6590 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3994,(R (R Z7598 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1452,Z5092,Z1452,Z1452⟩,⟨(R Z2267 u12 12),(R Z5819 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3091,(R Z6762 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z686,Z4360,Z7708,Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5427,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u62 Z3266 62) 63),Z6937,(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4537,(R (R Z7802 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5545,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z6420,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,(R Z7191 u82 82),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R Z7198 u82 82),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4544,Z7817,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,Z5551,Z1885,Z1885⟩,⟨Z2658,Z6442,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z182 76),Z3760,Z7349,(R u76 Z182 76)⟩,⟨(R u88 Z1228 88),Z4799,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6604 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z4012,(R (R (R Z7615 u40 40) u104 104) u116 116),Z406⟩,⟨Z1479,Z5100,Z1479,Z1479⟩,⟨(R u76 Z2277 76),Z5833,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3109,(R (R Z6786 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z695,Z4376,(R (R (R Z7715 u40 40) u104 104) u116 116),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5441,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6186 u82 82) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z6945,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u65 Z27 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z4604,Z7833,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1919,(R Z5570 u106 106),Z1919,Z1919⟩,⟨(R u113 Z2733 113),(R Z6476 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R Z7423 u92 92),(R u65 Z238 65)⟩,⟨Z1287,Z4821,Z1287,Z1287⟩,⟨(R Z2134 u106 106),(R Z5735 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4132,(R Z7646 u92 92),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1503,(R Z5120 u106 106),Z1503,Z1503⟩,⟨Z2329,Z5956,Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4422,Z7737,(R u15 Z727 15)⟩,⟨Z1761,Z5465,Z1761,Z1761⟩,⟨(R u49 Z2515 49),(R Z6214 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z6988,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R Z7255 u82 82),(R u65 Z65 65)⟩,⟨(R u22 Z1086 22),(R Z4654 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1950 u40 40),(R Z5610 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 (R u22 Z2768 22) 62),(R Z6522 u116 116),(R u62 (R u22 Z2768 22) 62),(R u62 (R u22 Z2768 22) 62)⟩⟩,⟨⟨Z291,Z3862,Z7467,Z291⟩,⟨(R u74 Z1333 74),(R Z4852 u106 106),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2204,Z5765,Z2204,Z2204⟩,⟨Z3006,Z6669,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z557 79),Z4172,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u79 Z557 79)⟩,⟨Z1529,Z5153,Z1529,Z1529⟩,⟨Z2355,(R (R Z6003 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z6867 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4470,(R Z7760 u116 116),(R u79 Z747 79)⟩,⟨Z1809,Z5504,Z1809,Z1809⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z7007,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7279 u82 82),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),Z4702,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1976 u104 104),Z5658,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6559 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R Z7573 u92 92),(R u79 Z341 79)⟩,⟨(R Z1392 u92 92),(R Z4883 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2244,(R Z5789 u106 106),Z2244,Z2244⟩,⟨(R u127 Z3057 127),(R (R Z6724 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4336,Z7693,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5179,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2378,Z6070,Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4508,Z7786,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1833,Z5533,Z1833,Z1833⟩,⟨(R u113 Z2575 113),(R Z6338 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3528,Z7029,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7216 u82 82),(R u1 Z9 1)⟩,⟨Z917,Z4560,(R (R Z7821 u40 40) u104 104),Z917⟩,⟨Z1896,Z5555,Z1896,Z1896⟩,⟨(R Z2671 u20 20),(R Z6452 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3764,(R (R Z7377 u40 40) u104 104),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1259,(R Z4806 u106 106),Z1259,Z1259⟩,⟨Z2089,Z5715,Z2089,Z2089⟩,⟨(R u88 Z2900 88),(R Z6618 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4022 u106 106),Z7629,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1483,Z5105,Z1483,Z1483⟩,⟨(R u76 Z2287 76),(R Z5843 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R (R Z6822 u40 40) u92 92) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u74 Z703 74),Z4385,Z7722,(R u74 Z703 74)⟩,⟨Z1723,Z5446,Z1723,Z1723⟩,⟨Z2477,(R Z6192 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3295 127),(R Z6968 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u65 Z31 65)⟩,⟨Z1063,Z4616,Z7839,Z1063⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨(R u113 Z2744 113),(R Z6488 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z249,Z3829,(R Z7433 u92 92),Z249⟩,⟨Z1292,Z4827,Z1292,Z1292⟩,⟨Z2141,Z5743,Z2141,Z2141⟩,⟨Z2961,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4140,(R Z7650 u92 92),(R (R u74 Z510 74) u106 106)⟩,⟨(R u62 (R u22 Z1509 22) 62),Z5134,(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2342,Z5970,Z2342,Z2342⟩,⟨(R u62 Z3186 62),Z6846,(R u62 Z3186 62),(R u62 Z3186 62)⟩⟩,⟨⟨(R u15 Z732 15),Z4430,Z7746,(R u15 Z732 15)⟩,⟨Z1770,Z5470,Z1770,Z1770⟩,⟨(R u113 Z2525 113),(R Z6226 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6992,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R (R Z7262 u82 82) u116 116),Z88⟩,⟨(R u22 Z1096 22),(R Z4662 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1958,(R Z5632 u106 106),Z1958,Z1958⟩,⟨Z2782,Z6532,Z2782,Z2782⟩⟩,⟨⟨(R Z297 u86 86),Z3873,(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z297 u86 86)⟩,⟨Z1349,Z4857,Z1349,Z1349⟩,⟨Z2219,(R Z5770 u106 106),Z2219,Z2219⟩,⟨(R Z3015 u106 106),Z6686,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4180,(R (R Z7679 u92 92) u116 116),(R u76 (R u74 Z602 74) 76)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5158 u106 106),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2359,(R Z6019 u116 116),Z2359,Z2359⟩,⟨(R u63 Z3238 63),Z6873,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4480,Z7764,(R u79 Z751 79)⟩,⟨Z1813,Z5511,Z1813,Z1813⟩,⟨(R u49 Z2542 49),Z6298,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,Z7014,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3729,(R Z7285 u82 82),(R Z163 u12 12)⟩,⟨Z1171,Z4716,Z1171,Z1171⟩,⟨Z1993,Z5666,Z1993,Z1993⟩,⟨(R u63 Z2826 63),(R (R Z6574 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3930,(R (R Z7581 u40 40) u104 104),Z349⟩,⟨Z1401,Z4890,Z1401,Z1401⟩,⟨Z2250,(R Z5799 u106 106),Z2250,Z2250⟩,⟨Z3068,(R Z6749 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),(R Z4344 u106 106),(R (R Z7698 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1629,Z5188,Z1629,Z1629⟩,⟨(R Z2396 u106 106),(R (R Z6076 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3258 127),(R Z6916 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4524,Z7793,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1848,Z5537,Z1848,Z1848⟩,⟨(R u49 Z2596 49),(R Z6404 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3539,(R Z7035 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R Z7224 u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z948 84),Z4576,(R (R Z7825 u40 40) u104 104),(R u84 Z948 84)⟩,⟨Z1901,Z5561,Z1901,Z1901⟩,⟨(R u49 Z2706 49),(R Z6460 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R (R Z7381 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1265,Z4811,Z1265,Z1265⟩,⟨Z2107,Z5721,Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u65 Z446 65)⟩,⟨Z1493,Z5109,Z1493,Z1493⟩,⟨Z2300,(R Z5848 u106 106),Z2300,Z2300⟩,⟨(R u63 (R u62 Z3125 62) 63),Z6829,(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u74 Z709 74),Z4400,Z7726,(R u74 Z709 74)⟩,⟨Z1734,Z5451,Z1734,Z1734⟩,⟨(R Z2501 u104 104),(R Z6200 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3299 127),(R Z6972 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7246 u82 82),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),Z4630,(R Z7847 u116 116),(R Z1072 u86 86)⟩,⟨Z1932,Z5581,Z1932,Z1932⟩,⟨(R u62 Z2755 62),Z6496,(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨(R u22 Z263 22),Z3842,Z7439,(R u22 Z263 22)⟩,⟨Z1299,Z4836,Z1299,Z1299⟩,⟨Z2148,(R Z5754 u106 106),Z2148,Z2148⟩,⟨(R u62 Z2971 62),(R (R Z6649 u40 40) u104 104),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4152,(R (R Z7657 u92 92) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u22 Z1514 22),(R Z5141 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2347,(R Z5984 u92 92),Z2347,Z2347⟩,⟨(R u62 Z3196 62),Z6851,(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4444 u106 106),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u15 Z738 15)⟩,⟨Z1789,(R Z5481 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2529 113),Z6244,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z6996,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R Z7267 u82 82),(R u65 Z115 65)⟩,⟨Z1142,Z4678,Z1142,Z1142⟩,⟨Z1968,Z5639,Z1968,Z1968⟩,⟨(R Z2802 u86 86),Z6540,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3877,Z7481,(R u15 Z308 15)⟩,⟨Z1364,Z4862,Z1364,Z1364⟩,⟨Z2230,Z5776,Z2230,Z2230⟩,⟨(R u63 Z3024 63),(R Z6702 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4316,(R (R Z7685 u92 92) u116 116),(R (R u76 Z616 76) u92 92)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5162,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2363,(R Z6034 u82 82),Z2363,Z2363⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4488 u106 106),Z7768,(R u79 Z755 79)⟩,⟨Z1818,Z5521,Z1818,Z1818⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R (R Z7018 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3737,(R Z7289 u82 82),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4754,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2015,(R Z5673 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6580,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3980,Z7587,(R Z375 u40 40)⟩,⟨(R (R Z1418 u12 12) u20 20),Z4901,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2259,Z5812,Z2259,Z2259⟩,⟨Z3085,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z660 79),Z4354,Z7703,(R u79 Z660 79)⟩,⟨(R u88 Z1647 88),Z5420,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2400 u106 106) u126 126),Z6094,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u127 Z3263 127),(R Z6934 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4532,(R (R Z7799 u40 40) u104 104),(R u79 Z793 79)⟩,⟨(R Z1866 u104 104),Z5542,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7186 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R Z7228 u82 82) u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),Z4584,(R (R Z7829 u40 40) u104 104),(R u84 Z952 84)⟩,⟨Z1911,(R Z5566 u106 106),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z7412,(R u65 Z227 65)⟩,⟨Z1282,Z4816,Z1282,Z1282⟩,⟨Z2122,Z5728,Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4040,(R Z7641 u92 92),(R u65 Z452 65)⟩,⟨Z1497,Z5113,Z1497,Z1497⟩,⟨Z2319,Z5858,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6836 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u74 Z716 74),Z4406,(R Z7730 u116 116),(R u74 Z716 74)⟩,⟨Z1750,(R Z5457 u106 106),Z1750,Z1750⟩,⟨(R Z2505 u104 104),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R Z6980 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R Z7251 u82 82),(R u1 Z42 1)⟩,⟨(R u22 Z1082 22),Z4638,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1942,(R Z5601 u106 106),Z1942,Z1942⟩,⟨(R u62 (R u22 Z2762 22) 62),(R (R Z6507 u40 40) u104 104),(R u62 (R u22 Z2762 22) 62),(R u62 (R u22 Z2762 22) 62)⟩⟩,⟨⟨Z277,Z3854,(R (R Z7446 u40 40) u104 104),Z277⟩,⟨(R Z1311 u10 10),Z4847,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2162 u10 10),Z5758,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2981,Z6654,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),(R Z4162 u106 106),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u79 Z550 79)⟩,⟨(R u62 (R u22 Z1518 22) 62),Z5149,(R u62 (R u22 Z1518 22) 62),(R u62 (R u22 Z1518 22) 62)⟩,⟨(R u62 Z2351 62),Z5996,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3200 62),(R (R Z6863 u40 40) u104 104),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨(R u79 Z743 79),Z4454,Z7755,(R u79 Z743 79)⟩,⟨Z1798,(R Z5491 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2533 113),(R (R Z6265 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7000,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z126 65)⟩,⟨Z1155,Z4694,Z1155,Z1155⟩,⟨(R Z1972 u104 104),Z5650,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2806,Z6547,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R Z7486 u116 116),(R u79 Z331 79)⟩,⟨Z1387,(R Z4869 u106 106),Z1387,Z1387⟩,⟨Z2240,Z5781,Z2240,Z2240⟩,⟨(R u127 Z3049 127),Z6716,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4324,Z7689,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u62 Z2367 62),(R Z6056 u92 92),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u127 Z3250 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4500,(R (R Z7778 u40 40) u104 104),(R u15 Z762 15)⟩,⟨Z1826,Z5528,Z1826,Z1826⟩,⟨(R u49 Z2550 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,Z7022,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3746,Z7296,(R u76 Z176 76)⟩,⟨(R u88 Z1218 88),(R Z4761 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2025 u104 104),Z5702,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),Z6594,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3998,Z7603,(R u88 Z382 88)⟩,⟨Z1468,Z5093,Z1468,Z1468⟩,⟨Z2273,(R Z5820 u106 106),Z2273,Z2273⟩,⟨Z3092,(R Z6763 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z691,Z4362,Z7711,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5428,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z6939 u40 40) u104 104),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4538,Z7807,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5546,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2635 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R Z7192 u82 82),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3587,(R (R Z7199 u82 82) u116 116),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4546,(R (R Z7818 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z5552 u106 106),Z1892,Z1892⟩,⟨Z2664,Z6444,Z2664,Z2664⟩⟩,⟨⟨(R u84 Z183 84),Z3761,Z7351,(R u84 Z183 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4801,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2084,Z5712,Z2084,Z2084⟩,⟨(R (R Z2884 u24 24) u40 40),Z6608,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z4014,(R (R Z7616 u40 40) u104 104),(R u1 Z423 1)⟩,⟨Z1480,Z5102,Z1480,Z1480⟩,⟨(R u76 Z2278 76),(R Z5838 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3118 u116 116),Z6791,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z696 u10 10),Z4378,(R (R Z7716 u40 40) u104 104),(R Z696 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,(R (R Z6188 u82 82) u92 92),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z6959 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7236 u82 82) u92 92),(R u65 Z28 65)⟩,⟨Z1023,Z4608,Z7835,Z1023⟩,⟨Z1920,Z5572,Z1920,Z1920⟩,⟨(R u113 Z2738 113),(R Z6480 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z7424 u92 92),(R u65 Z239 65)⟩,⟨Z1288,Z4822,Z1288,Z1288⟩,⟨Z2137,(R Z5736 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2955 113),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4134,(R Z7647 u92 92),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u62 Z1504 62),Z5127,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2330,(R Z5962 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6842,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4424,(R (R Z7741 u40 40) u104 104),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),(R Z5466 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2518 49),(R Z6218 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z6989 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3680,(R Z7256 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u22 Z1093 22),(R Z4656 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1955,Z5614,Z1955,Z1955⟩,⟨(R u22 Z2769 22),Z6526,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3864,(R (R Z7468 u40 40) u104 104),(R Z294 u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4853,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2212,Z5766,Z2212,Z2212⟩,⟨(R (R Z3012 u106 106) u126 126),Z6670,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4174,(R Z7673 u92 92),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1532,Z5154,Z1532,Z1532⟩,⟨(R u62 Z2356 62),(R (R Z6004 u40 40) u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u63 Z3234 63),(R (R Z6868 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4472,Z7761,(R u79 Z748 79)⟩,⟨Z1810,Z5506,Z1810,Z1810⟩,⟨(R u113 Z2538 113),Z6276,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,Z7008,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3721,(R Z7282 u82 82),Z139⟩,⟨(R u88 Z1162 88),Z4704,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,Z5659,Z1977,Z1977⟩,⟨(R u63 Z2820 63),Z6566,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R Z7574 u92 92),(R u79 Z343 79)⟩,⟨Z1393,(R Z4885 u106 106),Z1393,Z1393⟩,⟨Z2245,(R Z5796 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3061 127),(R Z6728 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4338,(R Z7694 u116 116),(R u79 Z646 79)⟩,⟨Z1606,Z5183,Z1606,Z1606⟩,⟨Z2383,Z6072,Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R Z6912 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4516,(R Z7788 u116 116),(R u79 Z786 79)⟩,⟨Z1834,Z5534,Z1834,Z1834⟩,⟨(R (R Z2593 u82 82) u116 116),Z6342,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3531,Z7030,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z10 1)⟩,⟨Z934,(R Z4564 u106 106),(R (R Z7822 u40 40) u104 104),Z934⟩,⟨Z1897,Z5556,Z1897,Z1897⟩,⟨(R Z2672 u20 20),(R Z6454 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z194,Z3765,(R (R Z7378 u40 40) u104 104),Z194⟩,⟨Z1260,Z4807,Z1260,Z1260⟩,⟨Z2099,Z5717,Z2099,Z2099⟩,⟨(R (R Z2906 u104 104) u116 116),Z6622,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4024 u106 106),(R Z7630 u116 116),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1490,Z5106,Z1490,Z1490⟩,⟨(R u76 Z2288 76),(R Z5844 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6824 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u74 Z704 74),Z4387,Z7723,(R u74 Z704 74)⟩,⟨Z1729,(R Z5447 u106 106),Z1729,Z1729⟩,⟨(R Z2478 u40 40),(R Z6194 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3296 127),Z6969,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7243 u82 82),(R u65 Z32 65)⟩,⟨Z1065,(R Z4622 u106 106),Z7842,Z1065⟩,⟨Z1929,Z5577,Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R Z6490 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3830,Z7434,Z258⟩,⟨Z1293,Z4828,Z1293,Z1293⟩,⟨Z2142,Z5748,Z2142,Z2142⟩,⟨Z2965,(R (R Z6646 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4142,(R Z7651 u92 92),Z512⟩,⟨(R u62 Z1510 62),Z5136,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2343,Z5978,Z2343,Z2343⟩,⟨(R u62 Z3189 62),Z6847,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u15 Z734 15),Z4432,(R (R Z7748 u40 40) u104 104),(R u15 Z734 15)⟩,⟨Z1786,Z5471,Z1786,Z1786⟩,⟨(R u113 Z2526 113),(R Z6228 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6993,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R Z7263 u82 82),(R u1 Z91 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4664 u106 106),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1959,(R Z5634 u106 106),Z1959,Z1959⟩,⟨Z2791,Z6534,Z2791,Z2791⟩⟩,⟨⟨(R Z298 u86 86),Z3874,(R (R Z7472 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1355,Z4859,Z1355,Z1355⟩,⟨Z2223,(R Z5772 u106 106),Z2223,Z2223⟩,⟨(R (R Z3016 u106 106) u126 126),Z6688,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4182,(R Z7680 u92 92),(R u76 (R u74 Z604 74) 76)⟩,⟨(R Z1549 u126 126),Z5159,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u62 Z2360 62),Z6022,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 Z3239 63),(R Z6875 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4482,Z7765,(R u79 Z752 79)⟩,⟨Z1814,(R Z5514 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2543 49),(R Z6302 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,Z7015,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3730,(R Z7286 u82 82),(R Z164 u20 20)⟩,⟨Z1174,Z4722,Z1174,Z1174⟩,⟨(R Z1999 u40 40),Z5668,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2834 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,(R Z3946 u106 106),Z7583,Z353⟩,⟨Z1407,Z4892,Z1407,Z1407⟩,⟨Z2253,(R Z5800 u106 106),Z2253,Z2253⟩,⟨Z3071,(R (R Z6752 u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),Z4348,Z7700,(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),Z5190,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6078,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3259 127),Z6921,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4526 u106 106),(R Z7795 u116 116),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1853,Z5538,Z1853,Z1853⟩,⟨(R u49 Z2597 49),Z6406,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7036,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7225 u82 82),(R u65 Z20 65)⟩,⟨(R u84 Z949 84),Z4580,(R (R Z7826 u40 40) u104 104),(R u84 Z949 84)⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨(R u49 Z2707 49),(R Z6464 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R (R Z7382 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1268,Z4813,Z1268,Z1268⟩,⟨Z2108,Z5722,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4034,(R Z7638 u92 92),(R u65 Z447 65)⟩,⟨Z1494,Z5110,Z1494,Z1494⟩,⟨Z2304,(R Z5850 u106 106),Z2304,Z2304⟩,⟨(R u63 (R u62 Z3126 62) 63),Z6830,(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u74 Z710 74),Z4401,(R Z7727 u116 116),(R u74 Z710 74)⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨(R Z2502 u104 104),(R Z6202 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3300 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R Z7247 u82 82),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),Z4632,Z7848,(R Z1074 u86 86)⟩,⟨Z1933,Z5582,Z1933,Z1933⟩,⟨Z2756,Z6498,Z2756,Z2756⟩⟩,⟨⟨(R u22 Z267 22),Z3843,Z7440,(R u22 Z267 22)⟩,⟨Z1301,Z4838,Z1301,Z1301⟩,⟨Z2150,Z5755,Z2150,Z2150⟩,⟨(R u62 Z2976 62),(R (R Z6650 u40 40) u104 104),(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4154,(R Z7659 u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u62 (R u22 Z1515 22) 62),Z5144,(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2348,Z5987,Z2348,Z2348⟩,⟨(R u62 Z3197 62),Z6852,(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨(R u15 Z739 15),Z4448,(R (R Z7752 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1791,(R Z5488 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2530 113),(R Z6248 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z6997,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z116 65)⟩,⟨(R Z1150 u24 24),Z4680,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1969,Z5641,Z1969,Z1969⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6542 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,Z7482,(R u15 Z309 15)⟩,⟨Z1366,Z4864,Z1366,Z1366⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R Z6706 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4318,(R (R Z7686 u92 92) u116 116),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5163,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u62 Z2364 62),(R Z6036 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 Z3247 63),(R Z6882 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R (R Z7769 u40 40) u104 104),(R u79 Z757 79)⟩,⟨Z1820,Z5522,Z1820,Z1820⟩,⟨(R u49 Z2547 49),Z6314,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3739,(R (R Z7290 u82 82) u116 116),(R u76 Z172 76)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4757,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2016,(R Z5689 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6584,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3990,(R (R Z7590 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5088,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2263,(R Z5817 u106 106),Z2263,Z2263⟩,⟨Z3086,(R Z6759 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z669,Z4356,Z7704,Z669⟩,⟨(R Z1655 u92 92),Z5421,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6098,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,Z6935,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z794 79),Z4534,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u79 Z794 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5543,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2632 113),Z6414,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,(R Z7189 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z953 84),Z4592,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u84 Z953 84)⟩,⟨Z1912,(R Z5567 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R (R Z7416 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1283,Z4817,Z1283,Z1283⟩,⟨(R Z2130 u106 106),(R Z5732 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4042,(R Z7642 u92 92),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1499,Z5116,Z1499,Z1499⟩,⟨Z2326,Z5864,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6837,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,Z4408,(R Z7731 u116 116),Z717⟩,⟨Z1751,Z5460,Z1751,Z1751⟩,⟨(R u49 Z2509 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z6981 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R Z7252 u82 82),(R u1 Z45 1)⟩,⟨(R u22 Z1083 22),Z4640,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1943,Z5604,Z1943,Z1943⟩,⟨(R u22 Z2763 22),(R (R Z6508 u40 40) u104 104),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨Z282,Z3858,Z7448,Z282⟩,⟨(R u74 Z1320 74),Z4849,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨(R u62 Z2984 62),Z6656,(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4164 u106 106),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u79 Z551 79)⟩,⟨(R u62 Z1519 62),(R Z5150 u106 106),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2352,Z5998,Z2352,Z2352⟩,⟨(R u62 Z3201 62),(R (R Z6864 u40 40) u104 104),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R u79 Z744 79),Z4456,Z7757,(R u79 Z744 79)⟩,⟨Z1799,(R Z5492 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2534 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R (R Z7002 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),Z4696,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1973 u104 104),Z5653,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2808 63),Z6548,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,Z7488,(R u79 Z334 79)⟩,⟨(R Z1388 u92 92),Z4874,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,Z5783,Z2241,Z2241⟩,⟨(R u127 Z3050 127),Z6720,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4326,(R (R Z7690 u40 40) u104 104),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5174 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u62 Z2368 62),Z6058,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u127 Z3251 127),(R Z6906 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4502,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z766 15)⟩,⟨Z1827,Z5529,Z1827,Z1827⟩,⟨(R u49 Z2551 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,Z7026,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3756,(R (R Z7325 u40 40) u104 104),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4764,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2027 u104 104),Z5708,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,Z6598,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z391 88),Z4002,(R (R Z7612 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1470,(R Z5095 u106 106),Z1470,Z1470⟩,⟨Z2274,(R Z5821 u106 106),Z2274,Z2274⟩,⟨Z3094,(R (R Z6772 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z692 u10 10),Z4364,(R (R Z7712 u40 40) u104 104),(R Z692 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5429,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u62 Z3268 62) 63),Z6941,(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4539,Z7811,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7193 u82 82),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37992 ok37992)
