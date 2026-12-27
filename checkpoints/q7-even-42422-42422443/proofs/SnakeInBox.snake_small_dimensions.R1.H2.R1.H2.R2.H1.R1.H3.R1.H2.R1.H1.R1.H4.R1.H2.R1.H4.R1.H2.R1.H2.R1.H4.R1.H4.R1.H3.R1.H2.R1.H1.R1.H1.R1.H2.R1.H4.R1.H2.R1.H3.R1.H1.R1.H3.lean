import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s28064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087146062) (lf 57349) (lf 57349)) (node (lf 10994736881380318601250) (lf 1134999473396236328) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 882810541734133802) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153060609606975708) (lf 882803393432158258) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1138699) (lf 105557411659792) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 1116994970222805044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 1098999263142862940) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 9002812838871671652388) (lf 3490077) (lf 3490077))) (node (node (lf 5838659603) (lf 102258474123288) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475176) (lf 8043744292016778559552) (lf 136351858475176) (lf 136351858475176)) (node (lf 108807751488355205487820840) (lf 9002812823478508863496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408207) (lf 909834881834975280) (lf 3408207) (lf 3408207))) (node (node (lf 417827) (lf 5234917404) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 909804096918732812) (lf 1613893) (lf 1613893)) (node (lf 139104664461525) (lf 7305739392490930634764) (lf 139104664461525) (lf 139104664461525)) (node (lf 107214061027344) (lf 9002956971651933814852) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 1597575) (lf 1879244816) (lf 1597575) (lf 1597575)) (node (lf 12617859236) (lf 954858784151732270) (lf 12617859236) (lf 12617859236)) (node (lf 117112149942421) (lf 860288695843356722) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105583) (lf 891816090245054524) (lf 2105583) (lf 2105583))) (node (node (lf 9887580933094851559428) (lf 1135009369000722448) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11363716799950966136882) (lf 1135023662652096564) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 843877) (lf 738671711876317192) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 8117477209723059650596) (lf 3309863) (lf 3309863))) (node (node (lf 1946378251) (lf 1116994970222805016) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 136347495825486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1024107) (lf 9002902895471056437256) (lf 1024107) (lf 1024107)) (node (lf 3440987) (lf 6936804531906789441586) (lf 3440987) (lf 3440987))) (node (node (lf 56628540203047) (lf 1135009369000722460) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277897) (lf 97866467762226) (lf 13356277897) (lf 13356277897)) (node (lf 16577880247) (lf 7748542315054057996300) (lf 16577880247) (lf 16577880247)) (lf 116561319460888))) (node (node (node (lf 11074084997) (lf 100059182235664) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971407) (lf 8043618181331607306286) (lf 131403384971407) (lf 131403384971407)) (node (lf 135254360342726) (lf 882808887433527356) (lf 135254360342726) (lf 135254360342726)) (node (lf 2105597) (lf 1098987170662613062) (lf 2105597) (lf 2105597))) (node (node (lf 26940249612297) (lf 1135024762163740688) (lf 26940249612297) (lf 26940249612297)) (node (lf 9076653869361651925158) (lf 9298113876334496874550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851)) (node (lf 3506485) (lf 7305793449980110340134) (lf 3506485) (lf 3506485))) (node (node (lf 10478164998020038606860) (lf 1135023662652096536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 105013293678600) (lf 16980123837) (lf 16980123837)) (node (lf 7852679219) (lf 81373256548364) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 9002902918560800620594) (lf 3178861) (lf 3178861))) (node (node (lf 1384489) (lf 783718697629237288) (lf 1384489) (lf 1384489)) (node (lf 761931) (lf 134153237594228) (lf 761931) (lf 761931)) (node (lf 1153058410315284664) (lf 909817294615035940) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13087146012))) (node (node (node (lf 11208351879) (lf 981877083783626768) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446929) (lf 963865985285799982) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357895706) (lf 945864786217418822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 7453250307880231714852) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 92362466721816) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 981886980865081402) (lf 35737953542169) (lf 35737953542169)) (node (lf 15369543845) (lf 801715503818473480) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 97863514603568) (lf 3522881) (lf 3522881))) (node (node (lf 1564827) (lf 92366493253660) (lf 1564827) (lf 1564827)) (node (lf 106115557171361) (lf 1098983321566609416) (lf 106115557171361) (lf 106115557171361)) (node (lf 68727597867093) (lf 801717702841729036) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539321) (lf 9002893914660080746552) (lf 3539321) (lf 3539321))) (node (node (lf 57728186064937) (lf 7896026211044618059816) (lf 57728186064937) (lf 57728186064937)) (node (lf 102157552558725185994768402) (lf 105014367158308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846250203) (lf 882798995385647146) (lf 16846250203) (lf 16846250203)) (lf 954870335600754742)))) (node (node (node (node (lf 90119) (lf 981901280086278228) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 9150539916047970631720) (lf 11745452171) (lf 11745452171)) (node (lf 7852433491) (lf 1098983323848310826) (lf 7852433491) (lf 7852433491)) (node (lf 1139548161054572732) (lf 990889784489246770) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10403029131) (lf 136347495333904) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 963875879145439284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369885) (lf 6051162634893771505672) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 828752498369429540) (lf 3440927) (lf 3440927))) (node (node (lf 12282159239) (lf 119852807651352) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 981890279399964736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13282196226605860028456) (lf 8117396129536604045320) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162451) (lf 1098986069003108400) (lf 3162451) (lf 3162451))) (node (node (lf 1466531) (lf 136347495333916) (lf 1466531) (lf 1466531)) (node (lf 15369543813) (lf 105012756545548) (lf 15369543813) (lf 15369543813)) (node (lf 1117027414004498644) (lf 828739304229896204) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 117660831105040) (lf 945864780378947654) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 1335443) (lf 100059182202896) (lf 1335443) (lf 1335443)) (node (lf 12617810060) (lf 1135002771930906670) (lf 12617810060) (lf 12617810060)) (node (lf 134705007206549) (lf 882803389875388466) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056383) (lf 103364025974844) (lf 2056383) (lf 2056383))) (node (node (lf 5301739535) (lf 981890277923356688) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 119854284357684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 801722106659618824) (lf 942183) (lf 942183)) (node (lf 3309867) (lf 1098968476817358884) (lf 3309867) (lf 3309867))) (node (node (lf 6107389979) (lf 963875879145439256) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 981901274516242516) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211023) (lf 1098953083654569992) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 846774593460338738) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 981890277923356700) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 107764958527556) (lf 1663051) (lf 1663051)) (node (lf 9150697582724241866934) (lf 945832894541742092) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13087146008))) (node (node (node (lf 13221601413) (lf 116553869918224) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 864786791201767470) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108003719927611542) (lf 891820484734795844) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105537) (lf 1098989369685868618) (lf 2105537) (lf 2105537))) (node (node (lf 10035244966473436872716) (lf 138546787516432) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1515577) (lf 1135007169977909302) (lf 1515577) (lf 1515577)) (node (lf 860261) (lf 7453223270889304653832) (lf 860261) (lf 860261)) (node (lf 3506487) (lf 891803992664358950) (lf 3506487) (lf 3506487))) (node (node (lf 221207) (lf 1135026961187029016) (lf 221207) (lf 221207)) (node (lf 516151) (lf 860285394489851912) (lf 516151) (lf 516151)) (node (lf 16846332147) (lf 6789140486433576091660) (lf 16846332147) (lf 16846332147)) (node (lf 3285391) (lf 8117513246216660074546) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241189) (lf 783718701655769128) (lf 57727112241189) (lf 57727112241189)) (node (lf 761869) (lf 860285396368900132) (lf 761869) (lf 761869)) (node (lf 140754200461496) (lf 1098968478964940836) (lf 140754200461496) (lf 140754200461496)) (lf 1116999921246863400))) (node (node (node (lf 13356032135) (lf 95661001654288) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333628944) (lf 9298276001523035996206) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 138003542139083) (lf 108858631249990) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408145) (lf 891802890870849572) (lf 3408145) (lf 3408145))) (node (node (lf 14161240211) (lf 92366493253656) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 1135009369001164858) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274535) (lf 891787497708060680) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 909828284765110320) (lf 3227973) (lf 3227973))) (node (node (lf 855771900466610318) (lf 819750793317302300) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 9445602264933595545760) (lf 860277698176778252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727329169461) (lf 891789696731316236) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 8117477220718175928376) (lf 3391869) (lf 3391869))) (node (node (lf 92919941079177) (lf 7896044225443127574568) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410953392339) (lf 860285396503117862) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 97866467393584) (lf 2072701) (lf 2072701)) (lf 1116999922186387510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981902379597906006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 981877085260431400) (lf 15771984011) (lf 15771984011)) (node (lf 6241820741) (lf 107758515421232) (lf 6241820741) (lf 6241820741)) (node (lf 1007735) (lf 882806691967041592) (lf 1007735) (lf 1007735))) (node (node (lf 13624270987) (lf 981884780365135888) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834789) (lf 1135012667535654964) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980353237) (lf 6789032397843495747592) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 7305793448880598712356) (lf 3178789) (lf 3178789))) (node (node (lf 31337759301641) (lf 864791188308672536) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 1135012667536048192) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040943819) (lf 7305757404690416893960) (lf 16040943819) (lf 16040943819)) (node (lf 3342675) (lf 108858631045168) (lf 3342675) (lf 3342675))) (node (node (lf 10773348921001831055364) (lf 1116992771199516700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027664488512300269574) (lf 90169886367780) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121147447) (lf 846753702739410956) (lf 8121147447) (lf 8121147447)) (node (lf 138546787147792) (lf 990902975675990090) (lf 138546787147792) (lf 138546787147792)))) (node (node (node (lf 872488965) (lf 116553869885456) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 7896026214343152943150) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269653364884) (lf 1098983324385181746) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058960071049406) (lf 945863683820109892) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 11745222795) (lf 116553870327824) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 138546787516468) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 891794099207192584) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 846767993437683750) (lf 3211569) (lf 3211569))) (node (node (lf 14698111115) (lf 1135012667535654936) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 1117010363386036310) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911023) (lf 801722106928054284) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 7748515314347014651954) (lf 3309923) (lf 3309923))) (node (node (lf 127005875314855) (lf 116553870327836) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768011) (lf 111063493410890) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528306077753) (lf 747687708029403172) (lf 66528306077753) (lf 66528306077753)) (lf 107214597963804))) (node (node (node (lf 7231862348606289805445) (lf 138546786828304) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189333009) (lf 864786793483468846) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120868889) (lf 945863680263340100) (lf 8120868889) (lf 8120868889)) (node (lf 3252619) (lf 120956212019292) (lf 3252619) (lf 3252619))) (node (node (lf 3422740499) (lf 3489890328) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136309) (lf 7896071256936496496698) (lf 66524279136309) (lf 66524279136309)) (node (lf 958565) (lf 747672308155727880) (lf 958565) (lf 958565)) (node (lf 3440955) (lf 909820588183650346) (lf 3440955) (lf 3440955))) (node (node (lf 778263) (lf 783718697226534940) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 909832137216704520) (lf 1564855) (lf 1564855)) (node (lf 16577880243) (lf 7748371178268217606156) (lf 16577880243) (lf 16577880243)) (node (lf 3539313) (lf 7453331383668640809016) (lf 3539313) (lf 3539313))) (node (node (lf 57727112241161) (lf 837761893560385576) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 882795693293994020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255266907) (lf 882796796362391590) (lf 8255266907) (lf 8255266907)) (lf 107214866432052))) (node (node (node (lf 22541666230281) (lf 954858784151683088) (lf 22541666230281) (lf 22541666230281)) (node (lf 63225878470707) (lf 100063074762804) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407790235) (lf 111063493050442) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391763) (lf 90166933192740) (lf 3391763) (lf 3391763))) (node (node (lf 116558232961156) (lf 819750793317302296) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279021593) (lf 105560633098304) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911015) (lf 74773770403848) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 1098979471933243440) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 954858784151683100) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 105012756086796) (lf 565315) (lf 565315)) (node (lf 112434676543674628493180980) (lf 76972793659404) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3359103) (lf 8117459208518689669180) (lf 3359103) (lf 3359103))) (node (node (lf 101166412513444) (lf 8043645199630836695080) (lf 101166412513444) (lf 101166412513444)) (node (lf 133604958691475) (lf 882796792805621798) (lf 133604958691475) (lf 133604958691475)) (node (lf 114852675792889672658288700) (lf 108861583835184) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1135014320964337722)))) (node (node (node (node (lf 1335429) (lf 119859854573658) (lf 1335429) (lf 1335429)) (node (lf 12684976293) (lf 9298275998224501112872) (lf 12684976293) (lf 12684976293)) (node (lf 121510330785989) (lf 120959097602096) (lf 121510330785989) (lf 121510330785989)) (node (lf 974943) (lf 990893083024130104) (lf 974943) (lf 974943))) (node (node (lf 7453250302387237781643) (lf 864793387331960848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 136347495546932) (lf 64325524332597) (lf 64325524332597)) (node (lf 778319) (lf 7453115184498247565320) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 9002893903664964468772) (lf 3309861) (lf 3309861))) (node (node (lf 3825410057) (lf 1135007169977434136) (lf 3825410057) (lf 3825410057)) (node (lf 138001260109979) (lf 1117009263874179150) (lf 138001260109979) (lf 138001260109979)) (node (lf 15772246187) (lf 9002857859474782650376) (lf 15772246187) (lf 15772246187)) (node (lf 3293529) (lf 115455700910128) (lf 3293529) (lf 3293529))) (node (node (lf 15369314469) (lf 954865381221548060) (lf 15369314469) (lf 15369314469)) (node (lf 15503909063) (lf 12819005488) (lf 15503909063) (lf 15503909063)) (node (lf 16712130791) (lf 9002893890470824935436) (lf 16712130791) (lf 16712130791)) (lf 107214597963800))) (node (node (node (lf 4630618117) (lf 138546786795536) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 9297978763947629002798) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839151175) (lf 882806688410271800) (lf 5839151175) (lf 5839151175)) (node (lf 8658034801) (lf 909835986312708166) (lf 8658034801) (lf 8658034801))) (node (node (lf 26939175854093) (lf 1117009263874179088) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669463) (lf 9150449851752004452406) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990887) (lf 81372988112904) (lf 1990887) (lf 1990887)) (node (lf 3309875) (lf 7231925408891845099558) (lf 3309875) (lf 3309875))) (node (node (lf 10478020867438799962124) (lf 138546787237912) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570810909) (lf 9298276025712291807322) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584161841) (lf 891794099475628044) (lf 7584161841) (lf 7584161841)) (node (lf 3228009) (lf 7453376416366379712562) (lf 3228009) (lf 3228009))) (node (node (lf 8486322024707362447522) (lf 1117012562409111580) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 120959098060892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 113643749955258445950943288) (lf 828752501322219556) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 117660831105052))) (node (node (node (lf 4765048839) (lf 837761893560287248) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688721) (lf 1135002771931119662) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 107759119622212) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 6936723459416915230756) (lf 3326211) (lf 3326211))) (node (node (lf 10109185075051814371347) (lf 116553869918232) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 31339772715033) (lf 9298023806540972556346) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564517) (lf 747672311913824264) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 828760191729549360) (lf 3408193) (lf 3408193))) (node (node (lf 1319055) (lf 92364211552284) (lf 1319055) (lf 1319055)) (node (lf 96716463925156082222497824) (lf 990896930509520904) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9224480056519836713138) (lf 6789149493632830849036) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342709) (lf 7453367412465659838520) (lf 3342709) (lf 3342709))) (node (node (lf 31338833158153) (lf 92366493351976) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 945860936114782244) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 93468420866090) (lf 16980599003) (lf 16980599003)) (lf 7516618787))) (node (node (node (lf 9740061028098951421956) (lf 1116988373152940048) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102816619585683) (lf 102259816349748) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126020867820175514) (lf 115455701016658) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375389) (lf 7231925407792333471780) (lf 3375389) (lf 3375389))) (node (node (lf 14228299908) (lf 95665028186136) (lf 14228299908) (lf 14228299908)) (node (lf 136902151184553) (lf 8043735284817523802176) (lf 136902151184553) (lf 136902151184553)) (node (lf 1108016365720617126) (lf 7453286321284087955464) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342663) (lf 945859281344233520) (lf 3342663) (lf 3342663))) (node (node (lf 1581217) (lf 1135002771930857500) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 882782499154460684) (lf 1614019) (lf 1614019)) (node (lf 139104664576213) (lf 801717706465624076) (lf 139104664576213) (lf 139104664576213)) (node (lf 3506559) (lf 9002902928456405270596) (lf 3506559) (lf 3506559))) (node (node (lf 101166412497032) (lf 954855485617061928) (lf 101166412497032) (lf 101166412497032)) (node (lf 8929206034056162730178) (lf 1098969576328912934) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141304224719069) (lf 9932963888) (lf 141304224719069) (lf 141304224719069)) (lf 107215269527616))))) (node (node (node (node (node (lf 90117) (lf 136352529055822) (lf 90117) (lf 90117)) (node (lf 10994736874783047434250) (lf 7896161319033439420456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1744981) (lf 882798991828877354) (lf 1744981) (lf 1744981)) (node (lf 1153060609606975676) (lf 891810592686915634) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2885787659) (lf 116553870114832) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 1135009369000722484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 134153237332072) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522845) (lf 6936804524210208047140) (lf 3522845) (lf 3522845))) (node (node (lf 5838921751) (lf 105557411659800) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261800) (lf 963875880890449984) (lf 136352328261800) (lf 136352328261800)) (node (lf 13282160193960349040680) (lf 6936804508817045258248) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457359) (lf 945863679390810160) (lf 3457359) (lf 3457359))) (node (node (lf 1351843) (lf 116553870114844) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 945832893937762316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298276040563618513108) (lf 7453313345080875483148) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 107214597963792) (lf 990899677141106756) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 1204363) (lf 92361661284368) (lf 1204363) (lf 1204363)) (node (lf 11409850508) (lf 963865983540690990) (lf 11409850508) (lf 11409850508)) (node (lf 134704470319253) (lf 860290894866645042) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105535) (lf 909830488754569276) (lf 2105535) (lf 2105535))) (node (node (lf 9463480452) (lf 105558351282192) (lf 9463480452) (lf 9463480452)) (node (lf 11363716799950966136868) (lf 981902372551442484) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 876645) (lf 747678911131074568) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 909817291662245924) (lf 3326247) (lf 3326247))) (node (node (lf 3959660571) (lf 1135009369000722456) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 138546787516494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1024113) (lf 9002920909869565952008) (lf 1024113) (lf 1024113)) (node (lf 3473755) (lf 7231952437086679138354) (lf 3473755) (lf 3473755))) (node (node (lf 88858040197222780681601030) (lf 105558351282204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630345) (lf 105015709696056) (lf 1630345) (lf 1630345)) (node (lf 16577781975) (lf 8117477196528920117260) (lf 16577781975) (lf 16577781975)) (lf 117658683621400))) (node (node (node (lf 13221568645) (lf 102258473926672) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 837765195719196718) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211594469526) (lf 105015977771068) (lf 118211594469526) (lf 118211594469526)) (node (lf 17249050817) (lf 945866982354993226) (lf 17249050817) (lf 17249050817))) (node (node (lf 82208726765350394861289480) (lf 119854284357648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651925142) (lf 981884781841825846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 6936714436824497684488) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 7453367402570055188518) (lf 3359031) (lf 3359031))) (node (node (lf 10478164998020239958028) (lf 117655261069336) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138551351550138) (lf 81372988039176) (lf 138551351550138) (lf 138551351550138)) (node (lf 8255332403) (lf 1098959682335047692) (lf 8255332403) (lf 8255332403)) (node (lf 3195245) (lf 8117477217419641045042) (lf 3195245) (lf 3195245))) (node (node (lf 26940786663461) (lf 6715398561528040243240) (lf 26940786663461) (lf 26940786663461)) (node (lf 614413) (lf 860278799299035172) (lf 614413) (lf 614413)) (node (lf 1153058410315284664) (lf 945846091634065444) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 136352529055772))) (node (node (node (lf 13355835527) (lf 92366493253648) (lf 13355835527) (lf 13355835527)) (node (lf 11215908654132681310224) (lf 981880383795314734) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510733439179) (lf 945864779774967878) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 801730896981262372) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 819747494782369816) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 9150566947541339553850) (lf 66524816023605) (lf 66524816023605)) (node (lf 134155788124324) (lf 828737101985349640) (lf 134155788124324) (lf 134155788124324)) (node (lf 3547567) (lf 846777889042399280) (lf 3547567) (lf 3547567))) (node (node (lf 1237135) (lf 1116985074618007580) (lf 1237135) (lf 1237135)) (node (lf 141300197728441) (lf 1098953083654496264) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727597867061) (lf 828739301008605196) (lf 68727597867061) (lf 68727597867061)) (node (lf 3187075) (lf 7453376419664914595896) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128457) (lf 819747498674798632) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438002440724053245970) (lf 1098983323445657636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250171) (lf 891806194640404522) (lf 16846250171) (lf 16846250171)) (lf 963877534855512118)))) (node (node (node (node (lf 155655) (lf 116561319690324) (lf 155655) (lf 155655)) (node (lf 15772016811) (lf 9298113868637915480104) (lf 15772016811) (lf 15772016811)) (node (lf 51132995625029) (lf 105015306240048) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609204125884) (lf 97866467835954) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 11476770955) (lf 138546787024912) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286643) (lf 981890277923356724) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832853205) (lf 6124949611188743929864) (lf 14832853205) (lf 14832853205)) (node (lf 3473695) (lf 9002839860469435924516) (lf 3473695) (lf 3473695))) (node (node (lf 14429642887) (lf 7516618776) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 9150566950839874437184) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925227) (lf 828737105206640648) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 909835981346619440) (lf 3195219) (lf 3195219))) (node (node (lf 1351717) (lf 138546787024924) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 76972794044428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135041812513980628) (lf 9002839847275296391180) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 13087146000) (lf 990900776652734534) (lf 13087146000) (lf 13087146000)))) (node (node (node (lf 1597587) (lf 102258473893904) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 6863008546213539004462) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 891817741525762098) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023663) (lf 1098981673104474172) (lf 2023663) (lf 2023663))) (node (node (lf 5301723147) (lf 105560632983568) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 1117012562409111604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 828743704423890952) (lf 942187) (lf 942187)) (node (lf 3326251) (lf 765703199339659302) (lf 3326251) (lf 3326251))) (node (node (lf 12550627475) (lf 981890277923356696) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 1117009263874408532) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584210991) (lf 738671712144752652) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 9002857882564526833714) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 105560632983580) (lf 96218610196615) (lf 96218610196615)) (node (lf 6107553867) (lf 107762072412228) (lf 6107553867) (lf 6107553867)) (node (lf 2039929) (lf 9002956940865608237068) (lf 2039929) (lf 2039929)) (lf 136352529055768))) (node (node (node (lf 11074183301) (lf 119852807454736) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 7822284274044454305838) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 909834889686761540) (lf 8120885333) (lf 8120885333)) (node (lf 3162371) (lf 990907376675291218) (lf 3162371) (lf 3162371))) (node (node (lf 10035244966473436872712) (lf 1135043453861691408) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 35737953558581) (lf 9298276005921082507318) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852597349) (lf 8117306057544056471560) (lf 7852597349) (lf 7852597349)) (node (lf 3522871) (lf 909818391173873702) (lf 3522871) (lf 3522871))) (node (node (lf 221199) (lf 136347495825432) (lf 221199) (lf 221199)) (node (lf 516143) (lf 882810539452432392) (lf 516143) (lf 516143)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547)) (node (lf 3375473) (lf 990889781536456754) (lf 3375473) (lf 3375473))) (node (node (lf 26940786663433) (lf 9150368779262130241576) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495245658788495372) (lf 860288694903832612) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 2056315) (lf 91269397610534) (lf 2056315) (lf 2056315)) (lf 1135014319756378152))) (node (node (node (lf 7305658333200028598407) (lf 819750793317302288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 837769590141796404) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 1098987173548294214) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 909817289648767012) (lf 3457297) (lf 3457297))) (node (node (lf 14161436819) (lf 1116985074618007576) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 9298276008120105762874) (lf 35737953443865) (lf 35737953443865)) (node (lf 7449927751) (lf 909801896485978120) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 945857082320945200) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 837765192095219740) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151776) (lf 738667311078342668) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 112434676557187077582389332) (lf 909804095509233676) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3416479) (lf 9002920936257845018680) (lf 3416479) (lf 3416479))) (node (node (lf 101716168335497) (lf 8043618178033072422952) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 860288695038050342) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389566557) (lf 101165002326064) (lf 8389566557) (lf 8389566557)) (lf 1135014320695902262)))) (node (node (node (node (lf 1106053) (lf 117660831318102) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 9298140890235679752232) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499029) (lf 108864469516336) (lf 7852499029) (lf 7852499029)) (node (lf 1007727) (lf 891813891221798968) (lf 1007727) (lf 1007727))) (node (node (lf 11476885643) (lf 100063074762768) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 116553870327860) (lf 64325524299827) (lf 64325524299827)) (node (lf 138553297944788) (lf 6936606350433440595976) (lf 138553297944788) (lf 138553297944788)) (node (lf 3195173) (lf 7453367401470543560740) (lf 3195173) (lf 3195173))) (node (node (lf 1677910025) (lf 954863182198259736) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393259) (lf 9298276011418640646208) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040943787) (lf 7748479262460251439112) (lf 16040943787) (lf 16040943787)) (node (lf 3178841) (lf 1098987168514752560) (lf 3178841) (lf 3178841))) (node (node (lf 88255274414891845003001860) (lf 1135007169977434140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736546106338197510) (lf 105014501736486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986896951) (lf 7453367388276404027404) (lf 7986896951) (lf 7986896951)) (node (lf 138551552344080) (lf 1098999263142936668) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 2483101701) (lf 117653515730960) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 8043600166933097791534) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098995421161226388) (lf 860290895269298232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658067577) (lf 990899680093896772) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745222791) (lf 138546787237904) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 1135043453861691444) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 909808497716707336) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 882796790993518630) (lf 3244337) (lf 3244337))) (node (node (lf 14698373275) (lf 116553870327832) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 9298276023513268551766) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407344877742) (lf 828743704692326412) (lf 131407344877742) (lf 131407344877742)) (node (lf 3342691) (lf 8117450195821876772914) (lf 3342691) (lf 3342691))) (node (node (lf 127004935774343) (lf 7516831772) (lf 127004935774343) (lf 127004935774343)) (node (lf 128657491845314) (lf 111060607295562) (lf 128657491845314) (lf 128657491845314)) (node (lf 8121131065) (lf 765702106538917924) (lf 8121131065) (lf 8121131065)) (lf 107215269134364))) (node (node (node (lf 1105927) (lf 783718697226534928) (lf 1105927) (lf 1105927)) (node (lf 62125695688745) (lf 9150449847353957941294) (lf 62125695688745) (lf 62125695688745)) (node (lf 189124053745748) (lf 990899682979577924) (lf 189124053745748) (lf 189124053745748)) (node (lf 3285391) (lf 1098999265290518620) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 100059182235672) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558569) (lf 8043645209526441345082) (lf 35737953558569) (lf 35737953558569)) (node (lf 827461) (lf 6936723444023752441864) (lf 827461) (lf 827461)) (node (lf 3506491) (lf 990885382684278826) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 92362466721820) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 909801897895477256) (lf 1564847) (lf 1564847)) (node (lf 16846315731) (lf 8117306059743079727116) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 8117414170323392626744) (lf 3178869) (lf 3178869))) (node (node (lf 31339370061861) (lf 864783491727261736) (lf 31339370061861) (lf 31339370061861)) (node (lf 12322920488879339913230) (lf 891817740586237988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255135803) (lf 891803995617148966) (lf 8255135803) (lf 8255135803)) (lf 13086867508))) (node (node (node (lf 9740061023700435124228) (lf 963865983540641808) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 1116992771199516724) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126020867820241098) (lf 111057654505546) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375385) (lf 1098968476816900132) (lf 3375385) (lf 3375385))) (node (node (lf 14228299922) (lf 837765192095219736) (lf 14228299922) (lf 14228299922)) (node (lf 106115288719529) (lf 1116998268757852224) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577781959) (lf 1098953083654111240) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 882808885621522480) (lf 3211591) (lf 3211591))) (node (node (lf 2214797329) (lf 981880382318559260) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 860288693293219852) (lf 581699) (lf 581699)) (node (lf 112434676557187076642734132) (lf 1098955282677366796) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3383707) (lf 8117513251714218213436) (lf 3383707) (lf 3383707))) (node (node (lf 92919873962120) (lf 864783494948585512) (lf 92919873962120) (lf 92919873962120)) (node (lf 133605361377491) (lf 990896932522786854) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067245789) (lf 111060607123504) (lf 139105067245789) (lf 139105067245789)) (lf 107215269249088)))) (node (node (node (node (lf 1597573) (lf 1117012567442522202) (lf 1597573) (lf 1597573)) (node (lf 11476967565) (lf 819750793317351470) (lf 11476967565) (lf 11476967565)) (node (lf 134705007206611) (lf 12818645040) (lf 134705007206611) (lf 134705007206611)) (node (lf 115457138689183988937637950) (lf 101165002719288) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1155085) (lf 954865381221548048) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 138546787237940) (lf 64325255864357) (lf 64325255864357)) (node (lf 2105565) (lf 7748263089678137262088) (lf 2105565) (lf 2105565)) (node (lf 3326245) (lf 7453376408669798318116) (lf 3326245) (lf 3326245))) (node (node (lf 10330428900450345598984) (lf 864793387331960856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 1135023662652096590) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126030764498567338) (lf 7453367386077380771848) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342681) (lf 120953259130928) (lf 3342681) (lf 3342681))) (node (node (lf 1026913085091496068) (lf 963872580610506780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430036103) (lf 9932890160) (lf 14430036103) (lf 14430036103)) (node (lf 16712130775) (lf 7453376395475658784780) (lf 16712130775) (lf 16712130775)) (lf 107214866432024))) (node (node (node (lf 4630814725) (lf 92361661317136) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 7084387489496965791790) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 891817741928415288) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034753) (lf 945864783331737670) (lf 8658034753) (lf 8658034753))) (node (node (lf 26939175854089) (lf 1135023662652096528) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 9298023804341949300790) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 1098959682066612232) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 7231952430489609371686) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875817996) (lf 963886874261880856) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953559227) (lf 1135043453861691504) (lf 12953559227) (lf 12953559227)) (node (lf 13577380161132323209264) (lf 909808497985142796) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3260777) (lf 7748524321546269409330) (lf 3260777) (lf 3260777))) (node (node (lf 8486285992611741450374) (lf 136347495825436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738821) (lf 120956211945564) (lf 6241738821) (lf 6241738821)) (node (lf 136905775554745) (lf 846766899831734308) (lf 136905775554745) (lf 136905775554745)) (lf 119859854393372))) (node (node (node (lf 9597689991) (lf 864783491727163408) (lf 9597689991) (lf 9597689991)) (node (lf 35737416572945) (lf 8043735274921919152174) (lf 35737416572945) (lf 35737416572945)) (node (lf 67626072629275) (lf 1098986074036666436) (lf 67626072629275) (lf 67626072629275)) (node (lf 3350935) (lf 7231871364596804927524) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 7516422168) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 1135009369000886330) (lf 66524279136297) (lf 66524279136297)) (node (lf 6778560549) (lf 9002758780282980319240) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 846774590507466800) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 954855485616750620) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 990866691188293640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007157) (lf 7305658327697637818380) (lf 2007157) (lf 2007157)) (node (lf 3252619) (lf 7748515317645549535288) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999397) (lf 1116985074618105896) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026200147) (lf 945846088077295652) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980598971) (lf 801734202092830762) (lf 16980598971) (lf 16980598971)) (lf 138551552344116))) (node (node (node (lf 11342520455) (lf 1135002771930857488) (lf 11342520455) (lf 11342520455)) (node (lf 133603213631667) (lf 954865381221548084) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126020317460381850) (lf 1098993770618060882) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391773) (lf 7305712384087305895972) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 1116988373152940056) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 954868681635692608) (lf 105565532897448) (lf 105565532897448)) (node (lf 66528037642341) (lf 7748434226463977652232) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293515) (lf 990895278289027120) (lf 3293515) (lf 3293515))) (node (node (lf 303139) (lf 100059182432284) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 891789698409218060) (lf 1630403) (lf 1630403)) (node (lf 139104933028069) (lf 9002812825677532119052) (lf 139104933028069) (lf 139104933028069)) (node (lf 3539327) (lf 8117477227315245695044) (lf 3539327) (lf 3539327))) (node (node (lf 1400875) (lf 981877083783938088) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 105014769352746) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141304224719037) (lf 134150351650864) (lf 141304224719037) (lf 141304224719037)) (lf 1135014321366990912))))) (node (node (node (node (node (lf 155653) (lf 138551552344142) (lf 155653) (lf 155653)) (node (lf 10994736881380117200906) (lf 8043735271623384268840) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241820755) (lf 891817740988891178) (lf 6241820755) (lf 6241820755)) (node (lf 9445872513900345000124) (lf 909824991196430386) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2885902347) (lf 117653515960336) (lf 2885902347) (lf 2885902347)) (node (lf 1089971177395601554) (lf 105558351282228) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820701) (lf 134148204068959) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 7231952429390097743908) (lf 3359007) (lf 3359007))) (node (node (lf 12282159251) (lf 5234917400) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 9150548936441364922432) (lf 1531963) (lf 1531963)) (node (lf 13282196222757368004648) (lf 7231952413996934955016) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490127) (lf 990899676335603760) (lf 3490127) (lf 3490127))) (node (node (lf 1368227) (lf 119852807651356) (lf 1368227) (lf 1368227)) (node (lf 15369674949) (lf 990868890211549196) (lf 15369674949) (lf 15369674949)) (node (lf 1135043461982863588) (lf 7748461250260765179916) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 107215269134352) (lf 1098986069003403332) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 1335435) (lf 95660598820880) (lf 1335435) (lf 1335435)) (node (lf 12617859212) (lf 95665028235310) (lf 12617859212) (lf 12617859212)) (node (lf 134705007206597) (lf 882803388063408178) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056439) (lf 945859285773598780) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 954868679756480528) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 117655261069364) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 765693309640589320) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 9002956954059747770404) (lf 3162411) (lf 3162411))) (node (node (lf 6107144219) (lf 105558351282200) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 1135043453861691470) (lf 1548349) (lf 1548349)) (node (lf 1639378441600843876) (lf 9002956938666584981512) (lf 1639378441600843876) (lf 1639378441600843876)) (node (lf 3490139) (lf 9002839868166017318962) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 954868679756480540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613961) (lf 101165002645560) (lf 1613961) (lf 1613961)) (node (lf 16577781943) (lf 909804097522712588) (lf 16577781943) (lf 16577781943)) (lf 117660831105048))) (node (node (node (lf 10000375941) (lf 105557411463184) (lf 10000375941) (lf 10000375941)) (node (lf 855780147877691534) (lf 9150422825756193669166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135254360342678) (lf 1098983325056270396) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105593) (lf 990902978628780106) (lf 2105593) (lf 2105593))) (node (node (lf 10035172900632860393480) (lf 1135026961187029008) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 9298140897932261146678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 882796793409601574) (lf 3408183) (lf 3408183))) (node (node (lf 270363) (lf 1117010363385823256) (lf 270363) (lf 270363)) (node (lf 532543) (lf 860277697908342792) (lf 532543) (lf 532543)) (node (lf 7718199347) (lf 6125057699778824273932) (lf 7718199347) (lf 7718199347)) (node (lf 3244397) (lf 909824988243640370) (lf 3244397) (lf 3244397))) (node (node (lf 31338833174565) (lf 6862972514117985091624) (lf 31338833174565) (lf 31338833174565)) (node (lf 761925) (lf 860280998322323492) (lf 761925) (lf 761925)) (node (lf 136905708437688) (lf 990882087907852324) (lf 136905708437688) (lf 136905708437688)) (lf 138551552344092))) (node (node (node (lf 11208417415) (lf 1116985074618007568) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678120) (lf 1116988373153480750) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 138003542139091) (lf 990900776048754758) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293453) (lf 828752495148138532) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 864783491727163416) (lf 14161207443) (lf 14161207443)) (node (lf 31339638497305) (lf 9298140900131284402234) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892455) (lf 846751500763267080) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 882806686598234160) (lf 3178821) (lf 3178821))) (node (node (lf 1564823) (lf 1134999473395925020) (lf 1564823) (lf 1564823)) (node (lf 869299194305118368) (lf 105013293711372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528306044981) (lf 846753699786522636) (lf 66528306044981) (lf 66528306044981)) (node (lf 3219847) (lf 891813888269008952) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999369) (lf 9150404808059149271080) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 1098968476817285156) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846119099) (lf 93468421324842) (lf 16846119099) (lf 16846119099)) (lf 981891933365026870)))) (node (node (node (node (lf 155659) (lf 1117009268907638868) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 8043744278822639026216) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045651) (lf 105015708942384) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056891) (lf 1098976175546335282) (lf 1056891) (lf 1056891))) (node (node (lf 13624254603) (lf 864791188308672528) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 105560632983604) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353243) (lf 630578717843881992) (lf 16980353243) (lf 16980353243)) (node (lf 3490079) (lf 846766896878944292) (lf 3490079) (lf 3490079))) (node (node (lf 14429905047) (lf 136347495333912) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 9298140903429819285568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876619) (lf 9002839845076273135624) (lf 876619) (lf 876619)) (node (lf 3277139) (lf 945864778902454320) (lf 3277139) (lf 3277139))) (node (node (lf 10773132748219717271556) (lf 864791188308672540) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 1098955282677751820) (lf 1630279) (lf 1630279)) (node (lf 1135043461982748884) (lf 7231970430594467725324) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 136352529055760) (lf 1098987168515031110) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 7158066364012550996100) (lf 105557411430416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 7084369475098456277038) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269653364932) (lf 945860937054306354) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023615) (lf 891820488291565636) (lf 2023615) (lf 2023615))) (node (node (lf 5301723143) (lf 1116998268757737488) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 1135026961187029044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 846758102933405704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 801731996492890150) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 105560632983576) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1135023662652325972) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449731119) (lf 747678911399510028) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 7305793456577180106802) (lf 3162467) (lf 3162467))) (node (node (lf 127005338443943) (lf 1116998268757737500) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302214667) (lf 108864470155334) (lf 5302214667) (lf 5302214667)) (node (lf 8121147497) (lf 990868890815528972) (lf 8121147497) (lf 8121147497)) (lf 138551552344088))) (node (node (node (lf 13221666949) (lf 7516422160) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 7896071250339426730030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167513) (lf 909834883244310596) (lf 5839167513) (lf 5839167513)) (node (lf 3187075) (lf 115458653880402) (lf 3187075) (lf 3187075))) (node (node (lf 10035244966473436856328) (lf 92361661317144) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 31339772813353) (lf 864793388271534138) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047258181) (lf 738665112659066888) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 1098969576328986662) (lf 3359035) (lf 3359035))) (node (node (lf 778267) (lf 138546787516440) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 882780300131205128) (lf 1581247) (lf 1581247)) (node (lf 16443662515) (lf 7305649320498383061004) (lf 16443662515) (lf 16443662515)) (node (lf 3482023) (lf 9003001997752602951730) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128487) (lf 9297942731852075089960) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339946054) (lf 860290893927120932) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389615707) (lf 828753600833847334) (lf 8389615707) (lf 8389615707)) (lf 963877534318641198))) (node (node (node (lf 1122313) (lf 837765192095219728) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 864791188308672564) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139035) (lf 1098987168514957382) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490065) (lf 945846087204601892) (lf 3490065) (lf 3490065))) (node (node (lf 7748434236364146507923) (lf 1134999473395925016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 954868679756595264) (lf 66524816023593) (lf 66524816023593)) (node (lf 6912794663) (lf 945830694041813000) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 990893079265738800) (lf 3293509) (lf 3293509))) (node (node (lf 2214830105) (lf 864786790262095900) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 860278797688422412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 112434676557187077582258228) (lf 945832893065068556) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3506557) (lf 7453367414664683094076) (lf 3506557) (lf 3506557))) (node (node (lf 101716168319113) (lf 837761897184313384) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211795902611) (lf 860290894061338662) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389566525) (lf 103364025614384) (lf 8389566525) (lf 8389566525)) (lf 954870335869190202)))) (node (node (node (node (lf 1138821) (lf 1117010368419266646) (lf 1138821) (lf 1138821)) (node (lf 129204361715851) (lf 1116985074618597416) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852433477) (lf 111063492804656) (lf 7852433477) (lf 7852433477)) (node (lf 1007711) (lf 909828289731313720) (lf 1007711) (lf 1007711))) (node (node (lf 13624369291) (lf 1116992771199516688) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412517) (lf 117653516173364) (lf 64324987412517) (lf 64324987412517)) (node (lf 778331) (lf 7231754255613330292744) (lf 778331) (lf 778331)) (node (lf 3227941) (lf 7748515306650433257508) (lf 3227941) (lf 3227941))) (node (node (lf 31338296188937) (lf 100063074762776) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001394393243) (lf 963886874261880910) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846250187) (lf 8117414143935113560072) (lf 16846250187) (lf 16846250187)) (node (lf 3211609) (lf 990902974870536240) (lf 3211609) (lf 3211609))) (node (node (lf 10773348927598900822020) (lf 864793387331960860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504384708614) (lf 91269397995558) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986667575) (lf 8117450174931155845132) (lf 7986667575) (lf 7986667575)) (lf 13086457880))) (node (node (node (lf 4630585349) (lf 7516389392) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 819750797209681966) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269653250196) (lf 846777891391242296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8658067569) (lf 107762072485956) (lf 8658067569) (lf 8658067569))) (node (node (lf 95667109314694) (lf 963886874261880848) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107859607) (lf 7822284278442500816950) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 945837294735736840) (lf 1876163) (lf 1876163)) (node (lf 3326257) (lf 91266444820518) (lf 3326257) (lf 3326257))) (node (node (lf 981886983751221386) (lf 7516831768) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723839311925) (lf 1117012562409291866) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584211049) (lf 846758103201841164) (lf 7584211049) (lf 7584211049)) (node (lf 3178857) (lf 882803390479368242) (lf 3178857) (lf 3178857))) (node (node (lf 127005875364007) (lf 116555749425180) (lf 127005875364007) (lf 127005875364007)) (node (lf 119860392116362) (lf 115461539922002) (lf 119860392116362) (lf 119860392116362)) (node (lf 8658034793) (lf 90169885982756) (lf 8658034793) (lf 8658034793)) (lf 13086867484))) (node (node (node (lf 2617319431) (lf 92362466721808) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622097) (lf 9298023799943902789678) (lf 35737416622097) (lf 35737416622097)) (node (lf 189121772027928) (lf 990899676537126980) (lf 189121772027928) (lf 189121772027928)) (node (lf 3293443) (lf 134150351650920) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 102258473926680) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558553) (lf 864793390553235514) (lf 35737953558553) (lf 35737953558553)) (node (lf 827429) (lf 7231871349203642138632) (lf 827429) (lf 827429)) (node (lf 3350935) (lf 7231925411090868355114) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 837761893560287260) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 945860934235734024) (lf 1581121) (lf 1581121)) (node (lf 16846315699) (lf 738667311682322444) (lf 16846315699) (lf 16846315699)) (node (lf 3277173) (lf 9002857885863061717048) (lf 3277173) (lf 3277173))) (node (node (lf 26940786647049) (lf 954855485616848936) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 909832139095752740) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980599027) (lf 91269398069286) (lf 16980599027) (lf 16980599027)) (lf 116561319460916))) (node (node (node (lf 9740061028098481635332) (lf 981880382318559248) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031319405306755432466) (lf 1135007169977434164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 990912328639266970) (lf 1098989367538212938) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424537) (lf 6789203550022498926628) (lf 3424537) (lf 3424537))) (node (node (lf 116558232961156) (lf 864786790262095896) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 1135012667535769664) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 7231925392399170682888) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 891816085010481200) (lf 3260743) (lf 3260743))) (node (node (lf 4362346521) (lf 95665028186140) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 882782497342480396) (lf 614467) (lf 614467)) (node (lf 139104933028083) (lf 6789203536828359393292) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408255) (lf 990895279094595644) (lf 3408255) (lf 3408255))) (node (node (lf 828755251310133384) (lf 9150449844055423057960) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410953375891) (lf 105014501376038) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067245757) (lf 115458653700144) (lf 139105067245757) (lf 139105067245757)) (lf 963877535526600768)))) (node (node (node (node (lf 1138823) (lf 1135026965952036954) (lf 1138823) (lf 1138823)) (node (lf 12684976269) (lf 837765192095268910) (lf 12684976269) (lf 12684976269)) (node (lf 121510330785941) (lf 134153237332016) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105595) (lf 1098979474081218616) (lf 2105595) (lf 2105595))) (node (node (lf 1946263563) (lf 102262098051088) (lf 1946263563) (lf 1946263563)) (node (lf 64325524299813) (lf 981901273039798324) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810593) (lf 630578721601978376) (lf 1810593) (lf 1810593)) (node (lf 3162407) (lf 891802893152731172) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 954865381221548056) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 981902372551442510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389533803) (lf 882780300735184904) (lf 8389533803) (lf 8389533803)) (node (lf 3359067) (lf 1098999263142838320) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 102262098051100) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 97866467500082) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712130743) (lf 891789699013197836) (lf 16712130743) (lf 16712130743)) (lf 107215269134360))) (node (node (node (lf 9463472261) (lf 95660598853648) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 7822257252446690033710) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 945860937456959544) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657969217) (lf 990900779605524550) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143082815497) (lf 117655261069328) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 1135007169977630774) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 8117414160427787976742) (lf 3391797) (lf 3391797))) (node (node (lf 10478164998020239958042) (lf 116555749425176) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139101174472891) (lf 860264503768612872) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990771) (lf 945837295004172300) (lf 1990771) (lf 1990771)) (node (lf 3309929) (lf 8117459203021131530290) (lf 3309929) (lf 3309929))) (node (node (lf 8486322021408760414342) (lf 138546787516444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614469) (lf 12819005544) (lf 614469) (lf 614469)) (node (lf 141303956283577) (lf 882795696850763812) (lf 141303956283577) (lf 141303956283577)) (lf 7516479516))) (node (node (node (lf 10134560903) (lf 954855485616750608) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446953) (lf 954858786031042606) (lf 62126769446953) (lf 62126769446953)) (node (lf 104575551798932480008470554) (lf 1098986069003329604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3178761) (lf 7453232293481722200100) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 136347495137304) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 954865383100809274) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547845) (lf 765686706665242632) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 882803388063301680) (lf 3473729) (lf 3473729))) (node (node (lf 1269911) (lf 963862685005709340) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288176160) (lf 105012488110088) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66528306159701) (lf 747674510937079820) (lf 66528306159701) (lf 66528306159701)) (node (lf 3424633) (lf 8117450199120411656248) (lf 3424633) (lf 3424633))) (node (node (lf 57727112224777) (lf 1134999473396023336) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227623530515) (lf 990896932388569124) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315739) (lf 828755799857102890) (lf 16846315739) (lf 16846315739)) (lf 878304194132918326))) (node (node (node (lf 11342520453) (lf 100059182432272) (lf 11342520453) (lf 11342520453)) (node (lf 133602945163411) (lf 981886979388424244) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 1098993765584724050) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 7453286336677250744356) (lf 3440925) (lf 3440925))) (node (node (lf 3691192343) (lf 1135002771930857496) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780456) (lf 9150539929242110165056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66528037642281) (lf 8117369107938839773192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 103361072824368) (lf 3490125) (lf 3490125))) (node (node (lf 319523) (lf 102258474123292) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 909804095509356556) (lf 1663171) (lf 1663171)) (node (lf 139104933028053) (lf 6936804511016068513804) (lf 139104933028053) (lf 139104933028053)) (node (lf 13086425104) (lf 909834883848290372) (lf 13086425104) (lf 13086425104))) (node (node (lf 58827831894059) (lf 92366493564968) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929188018558074372242) (lf 860285396771553322) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141304224522429) (lf 828760197903614002) (lf 141304224522429) (lf 141304224522429)) (lf 116561319460942))))) (node (node (node (node (node (lf 286725) (lf 963886881576763476) (lf 286725) (lf 286725)) (node (lf 12550791339) (lf 954855487496159272) (lf 12550791339) (lf 12550791339)) (node (lf 5704933445) (lf 105014769811498) (lf 5704933445) (lf 5704933445)) (node (lf 1153060609606779068) (lf 945853788215459890) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 9597722763) (lf 7516618768) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376418857106) (lf 954868679756480564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718556701) (lf 666609719791681544) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408159) (lf 7453313358275015016484) (lf 3408159) (lf 3408159))) (node (node (lf 14429642899) (lf 116553870114840) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 9298122889031309770816) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196226605860044840) (lf 7453313342881852227592) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3539279) (lf 107759119401008) (lf 3539279) (lf 3539279))) (node (node (lf 1400995) (lf 7516618780) (lf 1400995) (lf 1400995)) (node (lf 14295801989) (lf 76972793782284) (lf 14295801989) (lf 14295801989)) (node (lf 1135043461982863572) (lf 8117396131735627300876) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 116561319460880) (lf 9002920943954426413126) (lf 116561319460880) (lf 116561319460880)))) (node (node (node (lf 1597579) (lf 3489857552) (lf 1597579) (lf 1597579)) (node (lf 103365502861452) (lf 1116988373152989230) (lf 103365502861452) (lf 103365502861452)) (node (lf 121510330671253) (lf 882810542271004722) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056431) (lf 990895282047385660) (lf 2056431) (lf 2056431))) (node (node (lf 3154255887) (lf 963875879145439248) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 1135024762163740724) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 81372987654152) (lf 876647) (lf 876647)) (node (lf 3195179) (lf 990882084955062308) (lf 3195179) (lf 3195179))) (node (node (lf 3959644179) (lf 954868679756480536) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026805) (lf 963886876006727764) (lf 35738222026805) (lf 35738222026805)) (node (lf 1957999) (lf 990866691792273416) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 8117414167024857743410) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120682653817520134) (lf 963875879145439260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13289160840) (lf 105015978131516) (lf 13289160840) (lf 13289160840)) (node (lf 16577650871) (lf 9002920912068589207564) (lf 16577650871) (lf 16577650871)) (lf 119859854393368))) (node (node (node (lf 11074117765) (lf 5234720784) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260774) (lf 9297996778346138517550) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135254360244374) (lf 891820491177246788) (lf 135254360244374) (lf 135254360244374)) (node (lf 17249018049) (lf 111060607369290) (lf 17249018049) (lf 17249018049))) (node (node (lf 10035244958226898321416) (lf 136347495825424) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653868811560468630) (lf 1116992771199991862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 9002893904764476096550) (lf 3424567) (lf 3424567))) (node (node (lf 270351) (lf 1117012562409111576) (lf 270351) (lf 270351)) (node (lf 516155) (lf 860280996443275272) (lf 516155) (lf 516155)) (node (lf 16577896691) (lf 738667307924226060) (lf 16577896691) (lf 16577896691)) (node (lf 3342701) (lf 9002920932959310135346) (lf 3342701) (lf 3342701))) (node (node (lf 22542605918217) (lf 7084333443002902364200) (lf 22542605918217) (lf 22542605918217)) (node (lf 565261) (lf 105014366699556) (lf 565261) (lf 565261)) (node (lf 140754200477880) (lf 90169886441508) (lf 140754200477880) (lf 140754200477880)) (lf 963877533915988008))) (node (node (node (lf 13355901063) (lf 1134999473395925008) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795094032) (lf 1135002771931398190) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733439131) (lf 108864469794886) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375377) (lf 882795691481890852) (lf 3375377) (lf 3375377))) (node (node (lf 12013756563) (lf 981877083783626776) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 1116994970223247418) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274567) (lf 882780298319101960) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 891813885987192880) (lf 3195205) (lf 3195205))) (node (node (lf 1564815) (lf 95661001654300) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151800) (lf 81373256474636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528305913909) (lf 882782497342357516) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375485) (lf 7748542339243313807416) (lf 3375485) (lf 3375485))) (node (node (lf 101716168335525) (lf 7084387486198430908456) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438020456222074355730) (lf 105014500917286) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298289549712696230074) (lf 1098971777499824170) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107214598438966)))) (node (node (node (node (lf 286739) (lf 1135023667417153620) (lf 286739) (lf 286739)) (node (lf 15772115115) (lf 963862686750916648) (lf 15772115115) (lf 15772115115)) (node (lf 64327135158341) (lf 107764957872176) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056887) (lf 846777894948012088) (lf 1056887) (lf 1056887))) (node (node (lf 11476787339) (lf 954863182198259728) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 1116998268757737524) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103053766869) (lf 6567671468958578475016) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522847) (lf 9002857874867945439268) (lf 3522847) (lf 3522847))) (node (node (lf 963870385950048390) (lf 138546787024920) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 1116998268758130752) (lf 103916399648939) (lf 103916399648939)) (node (lf 876587) (lf 7231970428395444469768) (lf 876587) (lf 876587)) (node (lf 3293523) (lf 990900775847247920) (lf 3293523) (lf 3293523))) (node (node (lf 10773348927599102173218) (lf 100063074762780) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12027736550504854511682) (lf 105014367518756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2023543) (lf 7453331359479384997900) (lf 2023543) (lf 2023543)) (node (lf 138546786885648) (lf 9002956974950468698186) (lf 138546786885648) (lf 138546786885648)))) (node (node (node (lf 1089541) (lf 5234688016) (lf 1089541) (lf 1089541)) (node (lf 26941189349391) (lf 7822239238048180518958) (lf 26941189349391) (lf 26941189349391)) (node (lf 990909030104334484) (lf 105015306682418) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1958079) (lf 909834886801080388) (lf 1958079) (lf 1958079))) (node (node (lf 5301985295) (lf 1135012667535654928) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 136347495825460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 882786899952435208) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 828753594659766310) (lf 3506479) (lf 3506479))) (node (node (lf 12550627467) (lf 1116998268757737496) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 9298276022413756923988) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943791) (lf 81373256089612) (lf 16040943791) (lf 16040943791)) (node (lf 3195235) (lf 7453367409167124955186) (lf 3195235) (lf 3195235))) (node (node (lf 100616656707719) (lf 1135012667535654940) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233317385788735498) (lf 108861584040006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121131113) (lf 1098955282677825548) (lf 8121131113) (lf 8121131113)) (lf 107213658325020))) (node (node (node (lf 13221798021) (lf 136347495137296) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622121) (lf 8043645202929371578414) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885273) (lf 945863686705791044) (lf 8120885273) (lf 8120885273)) (node (lf 3219847) (lf 1098993767732379730) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 95660598853656) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 7822284280641524072506) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258149) (lf 9002749773083725561864) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 882798990016774186) (lf 3391803) (lf 3391803))) (node (node (lf 188431) (lf 1135043453861691416) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 891817738707189768) (lf 1564859) (lf 1564859)) (node (lf 16577880275) (lf 7453223273088327909388) (lf 16577880275) (lf 16577880275)) (node (lf 3506545) (lf 7231970454783723536440) (lf 3506545) (lf 3506545))) (node (node (lf 57728185999399) (lf 819747494782468136) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322848423038629232654) (lf 882810541331480612) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389615675) (lf 846767999343362086) (lf 8389615675) (lf 8389615675)) (lf 107214597963828))) (node (node (node (lf 13745036271623) (lf 864786790262095888) (lf 13745036271623) (lf 13745036271623)) (node (lf 63225610018867) (lf 954863182198259764) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407855771) (lf 990902975072010314) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522833) (lf 990882084149395492) (lf 3522833) (lf 3522833))) (node (node (lf 10000416900) (lf 95661001654296) (lf 10000416900) (lf 10000416900)) (node (lf 66524816023577) (lf 963875879145553984) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911047) (lf 990866690986606600) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 101162049536048) (lf 3342661) (lf 3342661))) (node (node (lf 2214830097) (lf 95662746484764) (lf 2214830097) (lf 2214830097)) (node (lf 1597507) (lf 860280996711710732) (lf 1597507) (lf 1597507)) (node (lf 112434528969722038816768052) (lf 990868890009862156) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3539325) (lf 882808888037507132) (lf 3539325) (lf 3539325))) (node (node (lf 828755251310133384) (lf 7822284270745919422504) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410819158163) (lf 882810541465698342) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389369917) (lf 107762072191024) (lf 8389369917) (lf 8389369917)) (lf 102262098124858)))) (node (node (node (node (lf 1204357) (lf 1135024766928781398) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 1134999473396514856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 115461539381296) (lf 64327672045637) (lf 64327672045637)) (node (lf 974959) (lf 945857086750343224) (lf 974959) (lf 974959))) (node (node (lf 13624500363) (lf 1135007169977434128) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 7516831796) (lf 33538930286629) (lf 33538930286629)) (node (lf 778327) (lf 7305541231908302716936) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 882795693897973796) (lf 3260709) (lf 3260709))) (node (node (lf 2214797321) (lf 1116992771199516696) (lf 2214797321) (lf 2214797321)) (node (lf 102816351084699) (lf 116555749425230) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846250155) (lf 846751503716155400) (lf 16846250155) (lf 16846250155)) (node (lf 3277145) (lf 990907372917112880) (lf 3277145) (lf 3277145))) (node (node (lf 11342749829) (lf 102259816349724) (lf 11342749829) (lf 11342749829)) (node (lf 98531217821735768159698950) (lf 105014770171946) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712130803) (lf 882782499758440460) (lf 16712130803) (lf 16712130803)) (lf 13086654488))) (node (node (node (lf 2483134469) (lf 136347495104528) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 9150404811357684154414) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 882810542673657912) (lf 1761367) (lf 1761367)) (node (lf 8658067521) (lf 1098986071150985284) (lf 8658067521) (lf 8658067521))) (node (node (lf 9346855575561) (lf 116555749425168) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 864791191529979958) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 990873291009523720) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 1098969576328527910) (lf 3162419) (lf 3162419))) (node (node (lf 51131384569883) (lf 136347495546904) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 1135026961187209306) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129856913457) (lf 882786900220870668) (lf 62129856913457) (lf 62129856913457)) (node (lf 3211625) (lf 9002893911361545863218) (lf 3211625) (lf 3211625))) (node (node (lf 6715398561535624495238) (lf 119854284357660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128656485138570) (lf 115458653806674) (lf 128656485138570) (lf 128656485138570)) (node (lf 8121032761) (lf 801730903557947428) (lf 8121032761) (lf 8121032761)) (lf 116561319460892))) (node (node (node (lf 4764803079) (lf 819747494782369808) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 954858784151945262) (lf 62126769446959) (lf 62126769446959)) (node (lf 189124053745688) (lf 107764958167108) (lf 189124053745688) (lf 189124053745688)) (node (lf 3318163) (lf 747687701318516772) (lf 3318163) (lf 3318163))) (node (node (lf 5570453523) (lf 105557411463192) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 9150449853951027707962) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 7453232278088559411208) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 7231952432688632627242) (lf 3375425) (lf 3375425))) (node (node (lf 1319063) (lf 864783491727163420) (lf 1319063) (lf 1319063)) (node (lf 35738222010417) (lf 945830694914506760) (lf 35738222010417) (lf 35738222010417)) (node (lf 16309182643) (lf 747674507178983436) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 7305793459875714990136) (lf 3309941) (lf 3309941))) (node (node (lf 57727649128485) (lf 963862685005807656) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 909817291058266148) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 1098969578476568614) (lf 16980599019) (lf 16980599019)) (lf 117660831105076))) (node (node (node (lf 9740061028098951421958) (lf 95665028186128) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 92487031319406406267060242) (lf 864793387331960884) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1126020867820241050) (lf 115461539561554) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490073) (lf 6936777502612443775012) (lf 3490073) (lf 3490073))) (node (node (lf 116558232961156) (lf 954858784151683096) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297257) (lf 7896161332227578953792) (lf 136901614297257) (lf 136901614297257)) (node (lf 15503777959) (lf 7305712368694143107080) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 909830483788398640) (lf 3293511) (lf 3293511))) (node (node (lf 4362346513) (lf 1116988373152940060) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 882810539720867852) (lf 680003) (lf 680003)) (node (lf 136905641320661) (lf 7231925394598193938444) (lf 136905641320661) (lf 136905641320661)) (node (lf 3441023) (lf 1098981670956892220) (lf 3441023) (lf 3441023))) (node (node (lf 101166412513416) (lf 9298023796645367906344) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 1098983323579875366) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067049149) (lf 120956211920944) (lf 139105067049149) (lf 139105067049149)) (lf 981891934036115520)))) (node (node (node (node (lf 1204359) (lf 1135043458626453624) (lf 1204359) (lf 1204359)) (node (lf 12684927117) (lf 864786790262145070) (lf 12684927117) (lf 12684927117)) (node (lf 134704470319301) (lf 134148203995184) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105591) (lf 882808890990297148) (lf 2105591) (lf 2105591))) (node (node (lf 1946296333) (lf 1116994970222805008) (lf 1946296333) (lf 1946296333)) (node (lf 11363464596172608782372) (lf 116555749425204) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 17181671584) (lf 9002641686692668473352) (lf 17181671584) (lf 17181671584)) (node (lf 3211559) (lf 7748542328248197529636) (lf 3211559) (lf 3211559))) (node (node (lf 1946378259) (lf 102262098051096) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 1135026961187029070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 925803) (lf 891787499989942280) (lf 925803) (lf 925803)) (node (lf 3391835) (lf 134148204068912) (lf 3391835) (lf 3391835))) (node (node (lf 30239724199943) (lf 1116994970222805020) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630405) (lf 105015307042866) (lf 1630405) (lf 1630405)) (node (lf 16577880279) (lf 9002902897670079692812) (lf 16577880279) (lf 16577880279)) (lf 13086867480))) (node (node (node (lf 10000343173) (lf 3489890320) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 7896044228741662457902) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 882810542942093372) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050873) (lf 108861584113734) (lf 17249050873) (lf 17249050873))) (node (node (lf 26939175837705) (lf 1117010363385823248) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 954863184077553718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 738665108900970504) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 846767996390572070) (lf 3424565) (lf 3424565))) (node (node (lf 85837127663781805736280076) (lf 1117009263874179096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 630578720997998600) (lf 16980091067) (lf 16980091067)) (node (lf 7852679251) (lf 990873291277959180) (lf 7852679251) (lf 7852679251)) (node (lf 3342697) (lf 891810589734125618) (lf 3342697) (lf 3342697))) (node (node (lf 8486322024707295297670) (lf 1135043453861691420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 9932963935) (lf 5033730061) (lf 5033730061)) (node (lf 140754200477940) (lf 891802896105521188) (lf 140754200477940) (lf 140754200477940)) (lf 7516741660))) (node (node (node (lf 11208302727) (lf 963862685005709328) (lf 11208302727) (lf 11208302727)) (node (lf 62125695639569) (lf 9298113871936450363438) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357961242) (lf 909835982755938374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 747687705076613156) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 783718697226534936) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 9298113878533520130106) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443547813) (lf 765686710423339016) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 891810587452260400) (lf 3506497) (lf 3506497))) (node (node (lf 1269903) (lf 981877083783626780) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268019740704) (lf 74773770788872) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 64329148440629) (lf 765688909446594572) (lf 64329148440629) (lf 64329148440629)) (node (lf 3449251) (lf 882806689014251576) (lf 3449251) (lf 3449251))) (node (node (lf 31339370061833) (lf 7084369471799921393704) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020456222141603906) (lf 990882084351082532) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315707) (lf 846770198366617642) (lf 16846315707) (lf 16846315707)) (lf 107214598160438))) (node (node (node (lf 92368171745412) (lf 102258474123280) (lf 92368171745412) (lf 92368171745412)) (node (lf 133603213598867) (lf 102262098051124) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 120953259155548) (lf 8389369947) (lf 8389369947)) (node (lf 3473693) (lf 8117369123332002562084) (lf 3473693) (lf 3473693))) (node (node (lf 5838675991) (lf 100059182432280) (lf 5838675991) (lf 5838675991)) (node (lf 136352328261814) (lf 9298113881832055013440) (lf 136352328261814) (lf 136352328261814)) (node (lf 13282196226605860044900) (lf 801715507442368520) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359055) (lf 1098981670956531760) (lf 3359055) (lf 3359055))) (node (node (lf 352291) (lf 105557411659804) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 909832137485139980) (lf 1728707) (lf 1728707)) (node (lf 136905641205973) (lf 7231952416195958210572) (lf 136905641205973) (lf 136905641205973)) (node (lf 13086457872) (lf 9002920942854914785348) (lf 13086457872) (lf 13086457872))) (node (node (lf 10994520702000933650442) (lf 1116985074618318888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206032956583854226) (lf 860288695306485802) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664395965) (lf 846774596413128754) (lf 139104664395965) (lf 139104664395965)) (lf 117660831105102))))))
set_option maxRecDepth 524288 in
private def p28064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42840c04d084e0e2a185c34706150c361a3830c879f12641e743d589320f521e6c49907990f4e24c83d287cb0ddc1f25065869e419282dc1e920b50db60bc836ca093189c8245047830a411a7cdc3791f35415e1bc9056a0bb061c82e503d869e40f2829c37f20a53ffe27b8ffe9ffb0df47fe50038aae400a7f6c37d1fd93f3e26a8fce9fd70d1c7f54ff786fa3fda7f0c3731fc13f2e0248fca8ca30d3c328424786a6091a126c35304990e2e1bc838a876b0df41da43b386fa0eca795c1891e550b061a882c0858b0d4416242c786a20b1a1fcc37f07f10c8e1a78322863b0d3c18e431b869e0c6a0dec185037906e60c281b8837f06140df428183120a02142c189050910061bf840087f70dfc1fd41b7830a06da15fc351057d0b0e1a882c28b1b02c42c6428983120a22141c18905050a1e0c48286842f061c10b439d86f60e721dbc37d076d0ee61be83b887ff0dfc1ff4367869a0d9a1b2c34d06c941be1bd906ea0ff137c803419b8306066a7f2c1891fc93f361a88fcc8df7013437d46758ebe19d283ecfa7074d41ee07080f68d0f1a1c0a94fe7869a3f9a83cc4b90b091b1e3af86c6a0ef40541815075826203e2839c05f00d20e9a838c631048605a2837c06909ee0e72059c0b3016200b21c1c371070541b6248849ea0d7102420a8e3087fb0dfc1fe506982e20ca4833c12302791a0e371868288bf04a42e983d908bd41962ed831c8ebb1d7c3ae42d7a0ca419c47282d711c5419e17782dd13bd419617882db05da24426d3c3bd078e369a82ac61f0c4a18021fec55707f92ae655c9054a0c70dfc1bc8432a0c3168c1cc8446a0bf168c22343fd81d60ff23e4c7c90f5601c43c6505d86fa1464262431f869e0c7a82dc04100be01fa82cc50f010612b410187330d571b543554ab995720bac16a89e4957327d416c8ab8a0af013c1c55055922e23ac169892ea0a703841ff50518036008403f504fa08a411a826c03f01e2412e00f807ea0931884303504780be06f2822c4f509e218c2821c207063909ce0c08272a0830964529503f86fe03841fe503d8bb60c7a81dc37f07f940e627380570a0a01d481bc73d0cc31ca43305035814e08e2190c34f064140ce1a785db064140c631985630be1092e1a9824aa05f1334282502d848e40ae298852f0989368e0bf8083040936561ce83a686db19241b64a7394e6368c1de8d94a05313341c14da3878229ce6d183c51b252436792890d205229b41778a72a0530b5416e8a8e921b3c9448688ff05ae240a813c04b01dd4096312861d0b8d408e0f181cb1ab9408675981d11e0d407e1a785490a9a0c8a80ec34f0a92153418e46ed8e521bb20cdc4e1009e066a80dc4df0b09406625b84b90bcd3e9e27b8fa686d30d34324817906d1405e3218606a02b19240bc836aa02714ac1a58259014e08da808c64306d5403e31b835aa01b1a94348500b9ff618fc3185009849a02441db46b78ec61ada803c1830096066a802c25304ba21ba74cc4d509a23a62801c0eb08010aae1a482aaa0030dec031839c9fff0abc7d34ffd811a0ed2356c7730d5919ee3b5867a8de31bc437f4ffb8bae17542624ff98a2214ca0ddc18503753fde04683b69f4f06147d34ff5869a191c17a836c9fe70d341b64ff1829603227f7c12508c13fb604683b89fd7174c094830a9fd30d3c2f286309fcf05e41b64fe58aae03ac1424fe3899e064a7f0c4ed00b20e527efc1911fbb01cc349865f8eca197a7edc0df1fad3f6622c85e909253f5e02280ee8b9305ec34886e50e6a064c1c185670a0917162e4861f0b893f560ee81909fa719343724fd183ae06427e7c17b006e06523a2c75b0e893f362d3810d05853f2e26084b307153f262d3810d08893f1e0ac8157049618ac16240f98bb211da079c0f9002e03ca3a1c37d0e853f1679080ee8e87146404b83b68ca3178c18e464f8a7213242f682670d621acc32786510e861ce42928fbf894e140a790c0dd01b605a234ec5050c173efc34e424986a60922304c6090c3a182a6f1c1891e411d2e39a85048d470e7c6f1465b8cb61a8a37bc7290ded1bc63b9874a8c9b19343784fc38306066a7e0c6f11f7f1d8c39a46fb86f21bea730c50f0a1a3982352c7630d49001e00380030a1e080a386c3c11e09194e329870c9f7b139c1c947378c9e1cda7ddc505095215aa379c64f0de53ee61cf8d689f6f16bc6b9469f8eca1a7a37dc4dd08560e2a122c3530489195e32b86fa9f6b1a7c3b286a69f5b3eb46aa4fb38ec61a727d8c4e11ef93ebe27485049f5b13846cb466b8e9a19aa7d5c107021600b2084c109020a00b21b5c34d06d53ea6053825501953e9e03481bc9edb1b343b9876686bb0d141ae4f2b81be0a122c6c6230c42082412445878b1a12cc2c34f259e4a3cac17482d112213cae7928ab9059e24ba792c2e305960b8448b4f2181be15341424e8f87860f1c7ac4e81878e3db273bc2af05fd06460bd819084f7061425c827b037d39d673a8f211cee3a3c1468f2a9ceb39d414c828b052e3a0273bc28f053639da790cf211ceb3c94149829d1ce93c9674582911e493e9612b8fa384c221b2790ce831e420a547aa4fa180c201940b44f9f84ae098443c4f9d83ce08a27cdc04907153e6602280f69f2f101c2088e4a9f2b3e5401880331a553e566508037190d) (ReplayFast.packedGroup 6 0x179423b512d8c7e15f42e1512b8c8a170a090d08506bd027604e8121027d44a609185cf0615449e2d282c6a23f0be488f51258d9e1cca891c1d91ce1448626d8382a23f191c7f9511da23a447c74481d51ddd447e0f181dd1cc944766718d0b03ae330288dcfab088d44662c882dd0b71445e16e80fd055b1644156505989fa41627bdc10d089103a653983c3078e3dea072c0e901ca05a288ac3e90881444e2e785cd15c144460ba83350c6e0b841ad50a384f6428a887c1a9049944361d081f2a1d7040c8754e75a1e639d2885c54d0b11404e0bb90130c7a1ab436b835e9fe305bc33686811fe1442610383208b2b040c2ca81530d920aaa843d087019144161f484448173048c1a3816f220a04e405c80bf220f19c433a811aa20b19f433c86750cb202ec08d510380aa069a880d00d032143fe324849ea1fb1384840436d86da148c58750fb82da04f286fd0df02790db6291836c95cf0a54679436d8a76231c4dd836d15ce43e619d901486db122404f816f069a048c2e7813f0cfa19e433f86750d9a19ac185826d158e0db416482f31296285403890f78236053c0624105820a0afa7f5c26d1fd543d6136830aa1e7037c14050f1821a111a877c0b3049543b61bf837d08e943ae2ca82aaa1d3007c07750e78d0a1c1a872c5cf0b9a2b8a871c2f31fe6187c31090d8a1c3425c09f50df8d021b4a86ec20904911b5636a86d2a1b71cdc25650d78352091c122862b21ad43660d4824b21af058c16250d587d23f22861c33b2185434e02d807ea1a319ec09f50cf81be03d2866c4b1097a162213cc20d04f1276e4ed83d0a1970d7409f90c98d021b7a863c0a90191431680e84df0b1142ce8598382a18742f4103836b02aa056485d50c18c4e427285fc15906d509e613c802ca14f048c85350b783d6092a853c331216d428e15d8284a10f19ac34447018e3e1c02559c61f0c4a181a557c6410bb6181a555c59f0c612a661d58a8f8a5a0f422a8c5510c6108de2968236831b133c0c68a818a0a289e39b86929313188412548898a2e085a3a7c5d9091a181a29dc88913122abc3a7809f0a76289c8439015151e09840b78329066e2a0455982072066057c84e8527153202a455589dba09e03223a7d087202a429c547453ba10e405454782610c7a05bc29590a3217e0ca419b86670cd619b45408ab30d5a1b743a785db0c82404c3b5835f0a76181c30181fb039e124480e822113b606642c450bf814e095406450bd840e1874310832102be427285dd09d2173189c19050b78b9e0c3284dc7550db12aae2ed83d107520eac555848d213542d60a5909ea1671a6c37750b18d5a199a857c48d093d11862e983ab08c142b6105851aa157042416250a9815e0f4a843caaf210e0d04547832511122624853c2610c7a05c404f909f01522a62852c5e508f541c62949070a1470954053909ea1430114051509f86ba4214064427f8bbe04ac13f8322a13b081c124509b826611e284cc67b0d0d425e341876ea12b04fc80780c8a127085c111509180be06ea7f8cff1027d423e29483d0a11b04cc2f28478a11705c4844c63d06b9421e55785231565421633686dea10701047e1507181520f4233bc6770dbd4166294853aa09f1bfc33350438a5a08e281ac6ff07a540b6673841519e540a6065866f0a75403e335867ea013074473850059dca0f1c6b1405b80b601740b4466f8cde1d427f7c01d00fd3f8e1a6836c9fa317343af4fc7816209127dec0eb0aae0a1a07bc013003e03da2e4c4d70b913eee1a990709f530df46ca4ab982fe41623bdc4cb1f751de61a9902c8eef0614827477586fa40223b9d06b1c6d117e24a845e8ee300d4814476b869640d23b4c35320850b5e16b8ab88ecb097c8024763868a403a3afc4951fdd1d6e0ad8fc68e9b0dcc7de472b82f63f8a394c5990b7d1c962678fd0831b05ec0c6435f868a0d7a11bc34b046d08060bf8200840b05fc102420382fe080a1d7c375075d1b8e0bb8fa8871f0dcc1c7439586e60e52156c3490559069e0be81a6834b05f40d241a382fa068a11cc34b04710aa61a482a886130d1c184423b869608ea0c9c17b0325063e0bd818e83ff05fc0ff419582f6065213bc18104ed09d60c0827486b70d141ad4359868a0d621f1c37707c50e461b9839087270dcc1c9439786e60e5a1efc37707bd0f9e1bb83e687c30ddc1f0445d892a1172230c49508c10f4624c83d08d0b1b8c34246e18dc61b82365c6e30d9519be371866e82a71cac0a946818e561a0237ec72b0df91c1639587048dab1cac392466d8e5619b233bc72b0ced004636a80108d6b1b5435a469b8daa1a6a331c6d50cc5195639486548e331ca438c46658e521992387c7290e1d1c0e3a687028d7f1d7c35f40d98ed603623aac76b0ed11c7e3b5871e8d9f1dac36746bd8ed61af2396c7730e5919663b986588e3b1dcc38e46ff8ee61bfa366c7730d991b0e3b986c28e931d243aa47178e921c5a359c75b0d651c563b287148d631d94358468f8ec61a3a325c7630c951c263b187088c371dec30d47338eea186a398c7790c351cbe3bb861a8e5b1dc430d44ad8e5e12b2347c72d09591a3639984ac8d171cc425641538d1a054a344c68b02a51a1634781528ce31a240a946598d0a054a06cc67101b1004632c80108cab1954008464b8c96)) (q (ReplayFast.packedGroup 6 0xd446418be7185d2d565aa8c5716bb2fec6048b5c9833022c10b4c09a2d2319c02b8be100760d441a98c1b03aa064434c866100e602fc1de8b8918e2023460481bf0026028a604c4b71fed2fee1e383bd171231c45b0c03d16b302340514b5596c245ac5a78b55169644fc0f581c1181e30dc29c828d200e063a5aac03b169e0ef45a88c3116aa143c5a3913f03d62fec5ff8539051a0704803819496ab0ef45a8917b0a7a15145aa4b5180762d3c5a8913f038230225aac35106a630640e081b7037244fc00e84b716aa0ee423183c516b1306601d835106a630645aa81910d321bb41c183c5078e100c5ac914d1679306601d8b4f06a20d4c02f81bf096e064434987370a0614e460b83c5078e30645f78b70a2f70ef401d8371169e0604346869b22f607040c8517b86a20d4c0db81b9227e007425b83b716a12d3e8b4835106a6139427381bf00be2d3a8b5cb6122d20d441a98bcf168a2f4c5f1913f00be139c0e08bc7037e14e425c85030e6a45ac8bbc3bd17a945ae1b8818118622f14287916b0d1d2d861a8835316c207040ee81b703722f3c8b6c01d096e0ef41db8bd496c345a45b0916d188e2f4c029c03b22d2064434c86930cc21bb439b838300a614e4609405386a20d4c281850909ca06fc029845100e945b62b78bcf077a2f542738373030230c45e2850f0e9a1a2c29e916b8a8a2f641a88353078a0f1c5ee8b6908364536231808d07fe0ee400f89db896e06fa3a6c03509ce015c37b86610dda0e5403a844d070514d601a83c7077a14d22b7c4e700ae00cc2b7453589ce015c34886990d26193433087370e9a01d4039850302e602a429c853513b530c61a78353185b146404b8216981306443498c150e6e2eb629c850296c3316c6358be30076139c02b856f83221a4434c86930c9a198439b839500ea113c28242d796da45a41a7835106a60b5c25784c7096212cc27084dd037206fc0e08053003a007c02f821705122d841c2856f18d6320c6188be318120dcc27381810066143c0c886910c9a1a3c1ca8545086e40ec63d456f869e0d441448353042e15bc6158bc9185e2ff41b984e702f600cc28781910d22193434783950a7e30b22b7c34f06a20a240b286230c5a06042a084470b7e40ec8a68bad0ade10246304bad8b5e0d3c1a9821709ce2eb42828bc521b61cd28a6c54118ce2f8463b8033052a10e420480d7032645b41f150db89ce0dcc61e4b6196c22d3c5ae8b45168e2d24287837309ce16bc0bd85412073436c2825007944e140a61ec50f0d1d2eb627385050e7e1a6c1a8834d006640e43958119052a2eb22b7cc6717a630ac63580330a820a542d7856f22921caa610c1e7200d2eb617f8c20968312e414442d796da45a41a7862306a218b41a9834d22d62d040db81b922ae014c00f84b909ca171c14482d7184230ec8a68c3d22ee15145d6514d88422e8a5d6c403072a1bd43298ba30842453461e4b4196da0e948bd8bad22fa2d028c0c34f06a22f9a8bed16b22f60704311815b00ae45f45de8bc109ce132c2d785050e6a19341ca8439176a106424f517d8c46056c8be517f8ca61bd28bec425093d2eb65b69169175945ee84091798c46056c24f5177987610e461e51758b8e24328b9c499015e054a8b8c0750cbf197c8b7c693032145ae8b4834f06a20d4c82b838b0026005400b802f009a010c02481b7037e070425b84b9042e2d943168165088e40ec1a7835105122eb41b98bbd16822e3c5cb8b9f176a133c02b817b0106035c8b58190a2db1c3c34c4c2d886e40ec616516b8caa1a628b4c35106a6459e27b8069037d45961d983b5096e00740df5163803a028a5fbd0b303292fce273838e97df118c7f64bed89ba10947cd4beb869e0d44075855705112e4e3a2852496db2db45c94be9951a09545124be78a9a0a0a5b6cbf317ee0d441a790f317d218a4311834d16da2fb430182930bda2a444c58bc386522a0a5b6cbf3069e2f9c5e18beb0c52188c1a683430c02066410f8b6d078e42045f74bf38df62fbc1e28bf3229f10a40795143804603d26d1c50f1b452fd626485390a112f9e8a18be917ce0a4414a8b9317da2fdc5fa9141869e0d348a780f297eb45041a8834d05fd2f9e5fa8353069a2f9c29c8a8d144a0954443497d92fe25f4195898aa2c3139c02b8394a2ab139c81751518a8a453606b83e2a297108c83d5141831607c45f5c34f06a22fac8a08be8a2931d2434b4beb97d62f0c1a8834d22960d448a8834d14da273c1a9914897d745345c98bf7069e0d441a690f322aa2fa41478beb22bf454c17e5149a292286a8a8c351069a0bec8a8515d89ba010c1c5515b8a8215ba8a8d151069a2fac8acd15905a60b64481515991c20b544e9515786a20d3417d515597ee0d441a68bf522a614ec17e85b117d5454e311862d0b7d454631183510c5a0d348a18be922a22f0c8a68bf7051e2fac2df82fca2a3450c5f48351069a452e146914aa29f15f41a1514da0fe2e4a8a5c2fb17d545261278be6a28f01048a2c4df1f85450e1a78351228343cc5c9513f86a20d4c02f81b6a27b0d1c2e7872ca2771b0c36b509f8c7a05dc130909ea273061c0c28246a26f0fdc22445518aaa154286ec02d0166437289ac09f02de04fa899c5790b0240aa898c2490496082c0d684c4951f02bc547512f8266) (ReplayFast.packedGroup 6 0x1e28bbc2a50601432e06f9026a0070dfc8014b8f8a062e3c03950b58912027c0b78635066e098485a90caa2db17940998320a2d7078c5d65169855e09ec142515980b206928a6c6cf061545066548295194144862d78452a207176423950f38d22064286dc4b9037942ce2b5852309fd414e28c83b89ef7289c0c84c8383c639ca255c4ab0a4931de0ea8df898c30c3c1434c319f920a125fbc4e700ae0e4a5f1c2af03792f762ed860297b313a48814bcd89ce14125e0c2af05092ee62d38f7a976b00dc0198c9484eb0834097831a84e3035c148827504e206525d8c4db007606425d4c1c303212e9e231905296cb00ec890417d8d722f540be8ba916ca2e7c5da8291174d064e26d803b0326014a5b2c6b9175205f45ea8b6517622ed620183ba97632ec45cf4b65979a0f145dc417d82fa2ea2138c6b70d2105f613886b917aa2d940be841102fa2ee45e68415178105f610e817d172d0eee26d803b17ed05f65cf83bb02fa2ec614a8bc087772ec45e683bb17712ec65da8bb082fb136c01d837102f92ed65cf8bd90d221c241e28bb90bfe124c22c8463176a0f9606b83e497b3136c01d8053032207245de417d832a05f43484bcd869e0d345b4c5ff06850f962a283e484e32da45d341fda2e61cc20bec05302fa0d3c1a8835314de29ec510827103f90686029817d069e0d4c0d04bc980a605f41a78353069a09c41948a1f034306840cf868d0c96142c040821696d31ae45ea8b69175100360068274971f09640d24b69973e2da45cb8c31077a2ec25b4c29100a60d3c1a98307143a08b45cc46b9971e2f545e78b690d722f345e486290c460d441a68bdd05262f8c5ec8c61065e09b41938ab5157610a43034c61979e2f341498be317b2188c0ad8c610852127a630cbcd069e0d345678999866626625ecc0450806101c83d8bd897bb0d3c35c8bcd17aa2f245e78bdd178a0c1c029835318c228725eecc3122ed1ae65ea8bcf0d722f2c5c78351069a2d148a082fe968b188c1a8862d069a16fc17f470f811a118c1da46b996d21ae45a2870f069e0d341a14b45968a2f22387cbc90e1e2d165e6828b00a60a9c1a8834d14da0d5c5e3470f9792014c153835106a610445ee85ff17c60a3c10e8a1b18c22f122c1c4b1097a160a35ccbc900a60a9c5b48351190629bc5e48b69171e320c63b82c90c460d44316834d0d72170c48646b980a60a9c2118bd90a8a035c08c8273168a1ae438783e308722f4e1d18bd29907014c153834f06a20d4c1a6828b051e2f345f18343043a2f145e3822d145a28bc171857d146d31de02982a706a223fa62dc65b0ddd2f565ea8c5b069e0d448798b8e98c308b45e34c5b8d1e46045e0834f06a20a0414184bd06a6008c10b91810d1e014c314862316ca2e5c10f8603174e2e645de85ed045a14e45334c379f6606925eac26b17aa136c26c8c5a9857005c604c0230145301629e828297ab1a3c5ea8bbc97d7008c140468f869e0d4487941fd834207f43474193832607160e181c518192f561a7835121e62f545f58bb5080e00ec1c186ef0d361c945cc4bfb897a0a0a5eac34f06a243cc5d44b6d96da00d40188b7696db2d2c01c8b3c96bb139c2814b5584b2098447a4b518a9640ea29ac54b09890b5e01d90b30321014e16b8b6d0a6a014a5a7c6f70d152d1e1a78351110e22741368892968316ac81745358a6a07a489f405385ae014c5a084cf099a2f3a5a0cc5709b62f82029c2d700a62db2338c6c70ce11d36130825914951cae8ac89ce8b93015c03a455d817e01ca29ad169074d148625c81b88a3f12f42c245018a960384211903a80a72d540298c710a02147c5f08295185d147e638855b22d20d441a6851f17a62f242a0828f0a6a2f2c5a2855d0382457a28fcc7122d20d441a98295007645346154501979e0a54613405396aa45a40298c4718ae2f3c273850116960774019872b032514068b48c4709ce44fc0f581c1181e30dc29c85b1031e289c280405396aa45a4290854116ba147c5e985c903ba014a2e4d169077a45ec5a8850f1862301228fcb5d0a820d441a9851f0a6a2d142ae81c1036e45b40dc455d89ce06041b883bd17aa30c45e2850f0e9a1a2a29ac55b0c4618b41a9834d227e07ac5e38bcb0b8214e42d88a65161e0954463451f8a820d3c1a883530a3e07040ee81b7037244fc8bd801d096e143c10b8b468a432d542908be1185e00ec5f5855d18ee07045a0452186e245a429a8bd3185605ec01d8beb0aba31840e0853f081e064c34886990d2e1bb43a487710ae22d3c290868e8a6b172429a4b41881e42cc0c945c98aba07045f5834f06a20d4c28f8bd90a7e103c2e481bf09720a2406f8b8e8b930dc41a7835106a6007400f805f05122d1425e8771042e1b945e2817f21b515761a7835106a606dc0dc801f1681147e01d817b09ce0dc40c985c90d321a4c376873707064554281855d0a3e1a3a5aacb5518122fea395c6930e6e140c29c8c0e8a6b45a41a88353184e30ac5e4803b0a6a06dc0e08c830e5530268b4835106a6302462d8c71179200ec8a6c535036e07040c88c838382139c34987370a0614e460545358076017c5a481dd0a6a0642638c34f06a20d4c635c283050212e4633c01f037d30261a783511811316e1a7835118b62f9c6134c0998562f9c6354bfb869e))) (q (q (ReplayFast.packedGroup 6 0x88a864c5330a26088a6cacd9509de0e9a0a1c33324fe43240a152b5896214ca571c12502462b8a959c171066649fc8648138a5630ccc19a89bea55f1c0c33f52ad92ce0cdc51452aba556261c1948a7ea5570ccc193899ca54f4a9c12b92a986660cd44bc52a786660cd44de52a58c5e189c3109298a5470c8c1a152978a220eda938d29724e14a862a6901aa53f18bc94ec089010e05a294dc26d21d54a6682281bea52f13c40fb513d8b2244f294ac0e101dd438e8718432a5270ba44e9529187d2113c530528f88a22972946ca39146649e62e68483024a49e2945c2dd14354a2622888b6a50f114457d405d80ba043a58bc8b715ba2c5c24c9274a50b124487f528388a2223a3c1c78305ba1df2940c7050dbd49fe0b8833306b549f60c2818303dd0fce1f98558855303f48dd826d05521aea93dc4b9097a14ca38fc49908c2174c38f5279827a425e84b9030a4ef055c2225275865a02e2939c3eb0889490e2439242a4e306fc0fb526f830a0624160526b821a49aa936cfbd1f9149ae8308532a27b44f42e783310ece17c238fc71f0e6549a689483310246437a7eec0331fba3f52933c6db0d7e0a82932c5391c35447e0bc911ea3bb44cc8ee5263813e350a930c37f06f61102871c18906fe155c262475b85e6438c0d4875aa4bf36f492ec3bd1b81496e2a58588a4b317fc2c3525787d6110292ac4c524a70fac7e441d383a6077c88e5251802606fa927c5670ac6282a926c7672061492e170853aa447111c9118440a49311843808a98a48f15842b18906a48b173409292438be2425c09e52418ad214ea91fc5630ac2275291ec6c7055533660eb81c319b148ee7de84329cbf078c0e581d51cbd48e622888a4a46f125489242a98d860aa2184c023003e02d2154c6cd055208b41845235821a0b1a919c1d51b8d48c607f80b8a24b0d2489249e181fa03fc4f0522f835207c22e0c2f50b8148b6449889d01fa47c2915d1e922b148a6666829519fd489e0aa8476a44b124421a5223820e0ffa910ce9703aa347290fc0fd239d487623c8473025a40ea8e0d1c11b8d470e8e18dbea43707cc0d482ff03f14866273818ca06f40dc5ae521781ce05a290ac74324273a3c6bf83bd1b054846099812b07fd483e0198fd500ae3f72906c7351f66456261bc10d05892e4e61b86908e832e4c34a40078e821d1c352869b000e06428acc4ed22b145be358916e8ec705c419b8762a283450465d4145a40e05060a081450285481e2b186350cfa1a043ae876d20621844903520b88fa43fa904c5ff21fd481e29c85b8a40b41bc8008244a407480c902882705a220a2902c2dd05d221f2901c8950a760b3c41b5201a40214ec53882dd1215480690082e905a22452900cac7059e252a032c065037947fe24590fea3fb3ef416351fb91d228542278a0ea3f304cc19151f780d206ea65eccbd039a33328f3c06523cd478605891e08c1713a48c5860b0a0544ee31d817522754776313862123b946562b1919486db0db459d51f58d7e19f281ac0a9206947ce41c8451117547c613691cea3df188431585c6a3db41b407951eb9f6a06928f4c6a10dee3f828f3c2b5037947961e183d0a277445c89d835aa3c719341ca51e1811609128efc4e90a053f1e3a18fc6a06f40dc03951dd892218028edc6210c5616fa8e8cecd039634a26c7cd8f23a20b8c170894aa3a314ec177890a9b1f2c3c54682e9125936366c783bd1b19352e8e88e930786352a8e8c3c7077a353a7e3c5331f8e0eda8cfc03500aa462c8cf8072971f015437286ef0dce3ecc3318737171d09c62a28270a1bb44e486e5131a05644c22cac4970b29465e2cf91d0a2d713448cb465f83aa197a89fc4c922d5428e03290a28eef44fc3bb477586a61dd28ecc41509ad475e01b8190a2e70d2c8b9501384c2404a54cc0af1531118609484609fab00cc7ea4bd983a22f625dac03b176944de2cf9136a2530cc4894506d8c8241b23b8c3710ee1421605481770ec6421406241d3a23a074c0f08ccca3ab020c287820289af135c1c151d388c60ee28e8c4c309823eac016839b088d43c62d390f0a39f164415551cd840e45b28e5c08b010e09228e4c5110771471e0318168a24744740f2c1df03ca448a1eac0af0a5a0f528e2c4e90349470e70182951c81470670582951ca907160e28052a37f154414347a5830a0dec27b8ffa8f471e8c3d284c4a37b05c40bb8175104146ee13682a087a702a429483d2a1ff05e487f51b98c42189c30051b78c7e16fa8dac43922a146ce2a58400a36315345e051af8a9a16128d6c4df03ce3f0a8d5c001070546a637b8698a34f13747cd51a5807a022c05151a383d2451a8d0c1e70335467e7d9865ca33b0abc141519b843e180a8ccc5af0ad542ce3a990b2987b05fc2648c3c8a3b0a1419144ff8a3a13fa8cbc5eb0ad546562b38b2ca327008c0775191855e06da8c7c6bf0da1463606f80ee8e4b00dc3924a819502064282bc4e120ad46068c086e6a31713a402a81d103493f562678fd4a313133c0c851878bfe162a873d0e707a1461626681dd0a09460e83783a6a3031cdc27f517d8a9a318606f8286963315346304b159632113c58a5053897a100204bc09720a545ee2a68286928b16cc4a24237815e08da892c5d3224a3faa84dd09b0be1197e01880bf0cbe) (ReplayFast.packedGroup 6 0xce404f8d7c8463405488980fd1f3e0b741a48627166e4bfc0fe912525d622ac42688770db61b5c19986c7227630d490f922d04621964135811d063d449680a8f9f08a244f449a9124a27b40542918b22a24b4cac4525113a5fa444a81ac32d065e26ba544c44f15113d467a783bd1ea12c5e01e80a294930ce493c484385fe49c22d6c32b066e210a0a2c14526524c9c0a285ad16aa05cc04d85270c5611442278a4d162e0c9410f833f149240d4878810d1f920e347de82c325e64c3c5288ad515e2048c85492af027140d617f9308949305cc293862b04c209643a6930f147641b409181570272111c5248679071a40d258bcb1716aa18849938be905d2026c3139291105e2bea58bc9350e9916b6993814526224bfc59b8b55013618ac228844f208216b442688ab116e41b49598157024a441446145ada0824c9c6158fd726224bfc04d85ad25e243c47e48845114a13bc1f4849111463fe445483ab090239122d6d3110b5924d63138621105f124430345ad85fe4992100c74d253e2bea0fec17502da21120a2c82f028a07f480a833b043e3f8c1799321264e149c6158fd7050243fc23e927b256a16147b5891f11b624d44a68915093218cc89e41fda64e20bc0a282010136149c315916318563f5c2288fe3202a05e487f82f3064a087c19d92a503e60a04036803d07464b94223927b256a03ec2c2925303fa4b5c8e086330b5a2c5c4d9899d136a263c24c9125091626da929c25925ee3dae29c91c084030b247f1414596aa4c9c4178be905d2026c0e08c2b1fae4b040a292f50ac64c04991844f149a49ac92990d5096214442c282011ed62c241d58af0a603026c5aa8be9028a4bd4962817308a2113c52692f3261e2bec86a927916114bce12a92f312e90516174826114aa051498752f594aa095453352c196aa4c9c5f482e90136189c17f929126122954987821f0672383a94fc25514b947c61308259260120be9609327202a0cec10f83251fc60bcc16481790136149c8b192a503e600f4051929f21fe03ec23e83a323e220d44178821104e20a441c882b0c72126489ec563227947c629391f125ea213444e81fd11264cbe0b692dca3e323248f88850828b12240a2532da65a2292960d32716aa4c4498e844f20822c8c59b8563265e4b047e48fcd0aae4ad42c28e1ca5834c4498e8b370c4e4c2410f81970436028c044832125814cbe9938b55263a113c8208b23166e158c17f90f109de49ec95a8ff90b0a0e7c72483bd1c6d051619c8144a65b22dc995c25710e14c9e7cf932726530d0480a53279f3e0d549749327202a0c941b6825925f14c9e29d884f119605b47f1901505e60cec44a889f264b09b487f847d24d12c8e59188aea337189c310919aa61307e40f8805f25494bf6984826125f9403e80780c4a64703cc8ca85871c394c86477825912154c7e12c8a36a2030ba45aa4ddd84c209544ba83331c1d08060b9809b04c2095431d8975066649fc9598e0f0db60524091821d043e19d46ee8db90236143c10084d50066440298ecc2b1fad4a4613082550c7625d49598451023a049452e8a6309164a4423b531b84ae20f298cc44f25cd4c5e1168ddca62b03ac1ff5313891a1802988d311262622b4174882ca6270b841718836a62314ec44082ef104d4c269848ab6a61f26ac986c25912d92956588825914a94c2e2449134a22722348898892a613096451653078ac6159c45d53058d8643aa981d303066a0cdc41f530390a20ccc445530188a2292a97fc63b0c7222aa97ec2551469444e12b886a966f2cdc4344be997d2098412c8a1e966f221c12b8880964721ec12b88c8962f11f40a08b170cf21a0424586ff0eda2c8c88990309647299c5918a99166d07f60fe80fd14e14be62918a68a5ef148c51442a98ac60aa297ac62b25ee113c97c844701f64bd48f8d2fb028219f490386c7112e47c445052fb8a46222a97cc52311814bde29188caa5eb148c42852f384aa289431d82c908a2113c17f8a5d149a4acc86a812514c54bc612b883d10d221c443990d52566049443a52ef8a462952973ca4d208341044394a4d949a096412a8b02949b29341308a60a083229c12b88bc9f3f4b9c7cf8b0f04aa29927cfcf9f20814b9e97388c6a5db245412c88f0a5d3252c47d8259106d2d569748b55105a095c41252eb9156221c93f884ca5d324b441a825511f14b9e7cf88aca5cb30ac8b180a3021e4a7a971c0e108594b867de917d085d009600c80250145458e0099162a5bf30ac143423b815e08ea96ec26d24d14b6e1968ad68553173c15452d98c5e485e0719216a5af26f45338b2325ae2ba20feca25130e2a5c5388ab103fa29fa96bc347024605b424c92d683fb0d2c0b681230c6607f296bc0af220d4b566c483c71ebd4b4e31e835aa47745ec91d41fd8b9e164424c81fca5a318ec1ad52cf8b121802966c4ef0739117e5448a771516117c54352c78a9a0a12962d2c7254e4b12955d2ab151a2b5419689aaa597139c89f4fdf80663f7a491d2ab12454b2619c8b12a58f261c546833715614b16588833913554b0e2898216a56b12bc95a52c19c1e4a9c9328923962226ac1988ad4923324641368922a57f159c9238940a237498488d52bd864e0ccc19a89a0a5770bfc0f382c6a1c7153487152b98332138a95bc1870306)) (q (ReplayFast.packedGroup 6 0xc9480a51fd8b4e47f293cc59b0b7d048609080caa4e709844b952718bb2175431291b70afa15ec91183991ff5498e2be91b6a4a718fc30049c98aea46da03cc59b088d01de03c800100ed214e42989c910c609544f9420184024cb2927c4f30c612fa625884bd24c52cde9279252938f2fa459b4853938e098412b8852938f271c12c885aa4cb191424f52638bae4b3a92bd139005a02cc02f824aa4a714ec5048569143149364fa886504c228528d9c435236610ba91cc17706b947ce2968a8f23e608e2888c54b07f1426e19a86372136444291bc515076548c667783c119d547f608690f11f9244648fe4c1998320882916c18b0451487e30e86250b7d47fe31285f3236d47de11b8a8f23e71c1435751f183aa44da81bc0570a7213240f19036a0830dec82051d992ae27dc19889e6a147038c85141fd82e607f28e7c59f24e5467e16e921ea29b167c92b50a98a5a42a289ec03523b144de26a91d6986f169c61b511989ee47da873c5111fed4326083913697930cb45e4506b8932439a6cac9351b29410627784c4a01316cc2db8f1e887b10f42004f559bde10546fd431781260c5c07381348ee71dcc83584071c9d19de33b8358997b057423b49eb824a048c4f54a73997a29ca75ac41920ad3a9620984091c953a666aa81c71ab9397e64581c9193933666aa81d11a8932f672f8cd9197939663b9906b080e3a926eecea303a239726adc4f10375340e1de8e6a831b13a40e4818c99f707448cf4cd18a7e150467d4c358a8215c2574c045083a41ea539cae919e229cc65f4ae995d2402472b4ae983ba071c75a4ac799e2076c65f4a7383ba07246684a559d2e396c0e88cc4949f14fc2b84a4d949a345c66181c919a529365268e8d03a23962526c1c703ba3afa51ec05700aa356a517c557262928ae2698e989437392c2078e3292e718f41af493586f60de41d348db81d610ca44fc207067e088244ac37f00360de4015889181de10ba421c0e10ab1208627785328e671afc8dd472f8a220eca367c619254e0ce49874149a39e05241854619a5ea098452a448f891e1802074ca73079203a22d6c90d24250db6091809f25650aa62278b0684631614219419f915e0ce4440414d80b2069a0a2c14d028a0bcc7f141459f3e2d5415485ad250e067c0a681450b5a4c3c1548be916aa3e7c174893506da0c9419f92e704622b522d6c2a916aa3e7c0cf814d028a09542278a4d06da4a3a154cb551f3e067c0a6814504c2096498791f117d22d547cf82e9126a0c9419f82a914764b9c118c497246105165aa819f02e63e7c0a6814517d216b497a92c50ac618649879279089e2c241188a4c8c3305cc12a8975089e114493c8a4d14ba435453145ad96aa3e7c5f4817304c2096452a930f0ac60ce42279279149a293c118d0d50d9d067e5aa8f9f029a067c11892891f3e2d54227904106db0aa419f8934846305340cf823116aa3e7c98c82a9821a051431590f11f9213bc7de8fcd25764322118cb551f3e0cfc118833f1f3e095c49a845110e108c649a9238833f2d540fe8f9f029a2c8c59b8523109a4b1422888b724f2113c46190d5208105462d68845066222620a6c1450a4e08c4192819f06760d04154836d029a4c8497683490b220b4430c88db123e253413685cf0c66054230cc259119e23cc47e826d0b9e44a487f86cd08fa49320a6c173029a1864538898f1592158c93c8ac323fe1b3e079858724c518660b9825912d2286c5158a3905d2048c94691ff145e121c903813c829b149c1a482dd0b2218643998821137a2674319826d0b9e487c36286c70d9e1cbc0a6830a904305cc30a8ae908a249e456e91ff15c1185607e82dd0c291cce4c38a2514fe2ac40918c350cf24c2a30cc5910a4e18e412c861912ce25ac228897123fe48dc4b9461984b20b740b9861908a21ccc93c90ff08fa481c09e8123147a122c520473384b24bda30cc0fd05ba28a4523861584da048c93a921f0c2a4534362436da5d20db498f8ac686db14ec1aa861904b20db230cc0fd059e29144bb8a6904da44a493a86d10c3248f2154c5272406210c154883510522084413882b107218e41a4859104da173c0a8d1290da21b3c363873302a2473a154c8430552210443e889702da49e444891ff25050aa64219203112a221c43b889d0552232244ac527108618e487f85230b22222c8f988a1091648dc4624843a5d214ec44a884f113e232c3a6c16d2649067e3138f9f16aa444c16e819f17d2340c228844f149a210c248874d1bba2bea681c19f17d20bfc5aa81731f3e444c16e8231064a189c2278a4d108611f468192f5264618cc2b1848b1bba4c3c9228b089bbb0954948809f12e9340e0b9826104b247c49878a55091649e45274c358d861b3488b822d214d067e5aa8f9f04620c940e08451033e113c820884309224cb2421c6210c56127c0ab844707360e8c421419f83fa444c16e92ff01fa2cdc59185630a464bac45588770db644ec33a86bf0eba067c08d82a31fba4462118c145202a3e7c5aa911305ba0bfc1188be9186a340c228893501e6377457d4d03828a40547cf8b5522260bfc1188be9186a0b7431592f5258a4c8c2b18d7d1eaa02fc681844f149a0e8c9849257203530d680a86270c42098498784510e9a30d44178a54a24b055c24f4c3585ba) (ReplayFast.packedGroup 6 0x3cd426483c31e5e14fc7048f2d0e863b542d782711d7213a40e88c3d0e9509c6138906e9c130f1c05b8e091e693cee23581349e7302dc1e383c9093a3cca627c0b7078e14e426483c31e5e073427485030e6a1a9462787431da939fe8d68f229cfb106c9794e7b9e5a382676e8cfd806240da67cc3c3078e02dc79791f30e86475476a4ba78a2a11a41dc4b9d81220ed2080c469246d02de5d383c307920e9405b8f431c0a3d1467c90810df613847a38e7d01b316bc98540b7874a2e9c1e48cfd1c16382465484c9016e381c007930f1c1a051c02792af1b6d02de5d3805700620f247048ba1173a0dcc1eb841908c6415c04b8db71bb605ec041850f1e524acc957864b017a02dc0429161020203643434cfd874a2e9c1c683c307921bec02684ff1e9a33f47a584d1001e3d2421080e120ae0e2c2598e7e89ff109c079400f8872139c1b985af081214fc859800f00160e5437a864d0de61d2439a84ad09fe15aa5d3c3c307924c9426483a5073e33dc7018f3d1e72420437d8427096613847a08e7b0b5e07747ea86970d261d2439b85090a461dec2048ba71e754c961cf8f3ea16714fc27384d1087216bc1f1870b0e121cdc859532386ee015c21c80110e220f8a975c05708724bac1f0532189ba162a73fd03b086e4c8496093231cfd4c8673e93211e714c8e79e9321a55e458297bd2af17ed4bce2a592c188c60ffa923c295053a37fa91fce2b05223832338c0fd0ce2467a907c329211504fe0918331027d45de25892f6a127005401e80412125437e13088829e5307749074c5798ae219c13089f698af097412f88ae98a7109492c4c4f845a47524bec97d257a40d44ca4c4b89d240e2623c21b02f930fe1a0836a9283109c8a149219296250461f883704c2097c49788eb21861d6c1a088dd1242245c29d8283065a09b429c8f28987f250432089410baa252c61f8353106e09844978341251e180a4a0c941129d30fe4a58c3f189624bc1a08c46989730fc192894b126e149c31e883704c202a43b392390dbe1c148f24c3f929630fc623c523129d30fe80a89370a5e2374824848d0922251c1d983ab187e03cc7114c3f925e3006199853a9283148c4a5493b886a474c219491d821a169c7e682c703520c0a0a3c425019b13741c540c7818e051c06647678152427a386c3bd0e19184649e8c01127e191c46c817921f2247480a8fe31fea0c941a082c9120e244c4a0826d0c6a173c89486d10d9a1b1c3b390eb1276166c24f847d0be2156c2df430b8c220c2a600d01511b20d0419d8941123a491c09185cf064a18cc46c883102de30049794c278bb6405a607c3412569300624488d8979f12bc25c858a979316ac8bb4149865e05225bbc2f50b3a171a5b6c569129d2d2e91f89dc946b437c71b455d89b6133c7af42719f923e9a0d1d0f1223230da0d0c1a317aa309c60781a126420d3c1a8835318ae14e45218a3504da28920d1cc0f00a6068c0d08c01181e4c848ea86a90cc2026c029827116962db402a855c84e306846008c0f26424754353869f00a645641d18c4683430d3c1a98c2d189606841e18b768347073462b41a186a60d3c6168c4b06ea303c029809b043a086c5ea8c3f179e05f461381c309aa0a440c786910d361adc0d183c118a646945a5803315d2313c2a281a08347303c029821b179e070c10e8c3f01362f54613829109aa063c3488fb30d3605f41a9834f185a312c1ba83c118a646945a580550066068c5748c4f01ae09c45e489668343035c0d092c0a643014c1168c009e433c8498fc03f01e909ce27482a7039e141439a8fb30d6e069c0058272a62b0b3c8895037817e40da987c43922c12e4e02480a28947020c251412d825a03b2251cb93094612848f5d1eb04052e4e0c88b930d22129c3528202a617133c0ee8fd5144e2f325c9cb93032111be237846d085d0526168826d0b9e158c0a486bb2375052636186cd02911cce39986d0a613055c7f953018b36110297fc57f0aee131297ec3530a6218c264fcc8f193e0a5464452f3813e4382098c13125e54b5e01e92d6a5ef12f42c550e1a1c217c2099c1330bca0c7a0a1c2e102854bd6026838aa5e704b401652f188262eea976c4150826102462a846318a1464e00a9192a22b0fa48a69115088618942d1815d1f5613141d8847aa14b04cc85245dd8bba178426252eba2fe0e4200cc019005203c28a1c01522854b3e0248b58a58b011c7e1512197e64b148904715a59e4b92207c40f25ca1c2c38a9120a5d3191493c5121892e448220ec41d174d4b9624a84970a7e0f7a96bc08d00594b3e3848712a58b1c5c37a4bf38932125c5f9412780ae0e42042c6a5010a0814093864aa583151413952bb8b6e142295ac64306cd2ea626d8ba8a5671a447ea52af8df21a6c7ea51f3815e47ca920c3510b3a18c287bcfa1037d437e6de82951c0119fe0b9809f028219f433f86750cd643da36ac561166e2772186c551050504a62e9812908c21b5418650a78246437c853481fa482203c40f85670fb549062b0880d0ac61f522b0c56124814a9e0389140930b122423f8984a53f3c541e18d6e8a9f154c2a78630a52302c4124516fa2de09927b6c6330b9e429c7b685f0a51f15242a38630a51b137c2c552898bb60c8a821c0af20854a1e2cc8597098904860bb8120a507)))) (q (q (q (ReplayFast.packedGroup 6 0x6c3ed87eb0eb63fd482887cb1f86161495341538206430c3fa802b09820a941448153100a1fc424c879c82a703f40b7847d02a61f4419c82cf0f2e1f4e04f81408f2f19f433a811b00da24d2369c0fd0692426487d415381fa0d240b7847d02460cc496e87d3093202a432c86792269040e3fa810301521e7a081d0c30fea11f408187990eb641443cd81230f5a0cc42e7816f098200ac25a801b050e03bc3cb8fc31fea1eac2c286330ac6450487080bf1bf5040e0a990c30206048c3cd415389321e7a081d0c3069205bc3d6879b0206054c369912904da1e5a081c4c1096a12fc25d837b06fe03ec08184430f451fee31582468ff333640ee8e988fef4ca423947f5a02a1e2c1a087938a461e4a3f9c0270036028c91b47b386fa0dfc881479d8fb609b43e2802b00361eb407780fd059e49d46f44701a11e1c043af413f813e04fa3c2c569248511ce3c287f30ff2009c00d837d06fe4abc3fd87b301461e743fb85d9091a11ca3cec785013e14a4054837b06fa0dfc1d5812516fa41ac3ce80fb01fe110c3fa47fb8ff2148c3fd52b38cda031a957c1730f3949de2cd9260a4ab055424f524d8a521ff291bc37906fa03a291ac0a90ff947161bd837f01fa03fc3f08bb9100d44b68bd8fbd01ce03e27fac2f50b3a0b0c0ab8ff48aa7154c1fc5091866e25f25e1c97d257a2f0a749c5d924c60ffa6c9c017002a04d26a7cd4f053a48fa6a7cdc9052636da6a2c54f07fd2e261e38b8893bf277c6a780391d25277e01b803b1b25237e28b8313042d1d2e3b2874b077e1d1e46f81c30e8d237e6ae81d71a89095e12b89d290470b8416789de84af276412b89c08a6b0dec1cc853504651a7e46f825910450dae34f836a85af136c16b4ecba1223b2a79bcf3704be097441650b38a96162a765ca8d1d96221a4eac9d504be220a848d0911102097c4e9509184ba098442a50379192096c5884fdd84ba229279ccf3911d13d362ce912c9e9318fc2e34f47847e088a76ad2971da9147e258851e9e8b213412a89749e8703ac7e44f4182b218841244ed58e86091a538ca711daa0b541678a8c9e7b100c0794f39906a096c4964f379046239413088e89e670fb4798c10704653cbe2e3863f0b153cb62a583fe9d2f135426984c91d2d2dde3238b769e473e7c98c8b549e433e7c5aa845104013b5648582cb125928de1678a369d97096c4ec4ea3a49a3a8c12f825d11593a8e463825b161d3a2e7d3824a9cf722dc73d8a069cff387c20a8e2a9cf7096c57d4e7984be09844f74e5d86722b625eec3ed0865272e4e5825910c92ade3218bdc94e329c448a82e1156d396e71b84131c6513ce279859b07390026116850f238a00241014e0983da451a67cc22d1bc933d698a8b54989f19142e34c3d81c24c7a612c5af1d8d249e23184328ecb1d9472d81cd1d2d1d960eb81c31d891d2e3a581d703863b2a3a5cea3039a3972039c4bd00e51d1e0e68d548ccb0dec1cc92548cbf1d94332865e8d3f0564125466584a2093c455465f90ee096c52843f786f60e64083844507ee131232ece890b5e3a2a32ac61f24ed1466114808b044112b63088926801b0c1c0068204887b19141eec59b0b8d0dde31f860304e718948db42338b36111206ac5231521034e2a0828f04e502f62d39234816f118c51740a1841e178c191407384161de2018c0d50e8e02dc1e382331cf23b7405e81c1226e1a6433286610d221a9426a80b7078e034c67a803107863cbc1e480bf0cbe01cc08b800901421d0c79a8ed50a72143c6d192690a4908ce05e80b7078e08cc79181e706ed08ce05b83c71dba0f1c05b80bd0e7e070479a84c90a724aea06ac0b7078e3cd41e380b7017a070434d91371cf2198c0698cf51dba02fc62780771d7204640f38f2281a702f40e083c7016e0e8c7968f3509ce034c39f869b226e39e40f480d481a713240e085030a723b7205ecf39078e02dc0d083c31e5e3cd405e8cf507463cb427382331e6210e41ee84ad012210f41ca800b07661164069871107c2100c7908e0081a702dc1e380bd19ea0e8c7968f3509ce08cc7988439087a0e3c0698eb90992003c79b86ab0d3633e439291a31cf110f605b83c701a610f475c44ad816e0f1c1e18f2f07ba0eda21ecedd0c9a1cd437c869b016e0f1c05e8cf51e6a13241d18f2d04663cc40078f370a721c945ae8e7903c2010473f43dd816e0f1c05e8cf51e6a13241d18f2d04663cc40078f3707863cbc25b85191daa034c75c90910456475435286911c0241fc73c87251db90dde75c80d3878e02dc0698f34812b02541da42358e2e114a119c0b7078e0f0c79783c91e66118c1d983c7016e068479c80bd19ea0f0c79783c91e66118c5ce80e507463cd425b84bd080243c482380d59d72034e6278edc817b3ce41e380b703420f2479983c31e5e01b405e8f3108c62e7407283a7076a0ecc04a84bd087a05a205ec3c7016e3cd473d80b7078e1d2c79b837707ae00c479a8c2518520f2479983c31e5e1d0c76a827102fe020c2878eb903a2015406a84ad0d4a021432591d501a60f7411a82331c0241fc2148e7913f23f7405e906a895b1a447ea8e7920fe380206ac05503a213a4287808302fe0ddc01884c9187a2ae4256868b0cba1cd4119869f0caa01cc03a850517b2035405e86708e970ddc1eb83c7016e) (ReplayFast.packedGroup 6 0x441bc837f004e040e3d8842e804f11343f94011804e0042055c37d06fe0f641d58e4280433b941de8ee880230084081848b0922004423e84c1005612d425f84bb00363f0c07790630ab6406c93b911f0f46205c40887d70fa211ca010c103015649dc01040ab86f60df41bf80ab100e1e8493084430be24714312815d069211ec3c3880910161ff40b99235249a0eac1b7906b024a0a82055c0ab102a0efc3d540ab898212d425f84bb08a21e8c1dd826b0155117611482230676085a008c0110207163c08184910916117431a87930f1518d634283ab0c6a027c3e085230f8918d61bd837d06fe366c21c8da0820703fc226849708fa0df41bf880b0ec61e1c3fe816f013e02a429486351012429408187ed101e0d1c0919099027d18d609283ab16fa41aa2c7c37d06fe1df43cf86350f42163c08187950f4e027c1ec83ab1b4118d6248858f8f5a148c3d4401180420044150926106f60dfc221837d02ba189423d85f10692163c3dd87b50f821f143bf8495075618d429485cd01521cc4382908e86df202c291880e854312443ca836f0f6d0046010926106f60dfc221837d02ba189423d85f1069203ec150826b015605b41b7801109221d5640487fd101604941d5924d20d602a43c3401180420a8413580ab06de49841bd837f088605741be862508f6058c07d862b0be249dc5dc847d08ba0044342c81d0a46206222ec8010a462012008c16d069200421b7c403077d02ae1bd926106fa0dfc221815d0c4a11ec2f883490b1e49dc23e802b06f2006c3d587a70f3e1ea431c85290e3e1e6c18f85230f5a12442ff87dd0f4100461bc837d0756277c092849506de004439187270e061b843428a8f01521e043c687830ea9004609281810ebe117430980d722a241ac38880ab015a0042010c7b90f12204c3ff802102de027c3b7402184c20964010476f8152148c06488170cce040c37f88110756423a3b1c44d0f6d008601087cc85430a84114413b813e04ea3aac0210ec64b44194909d0fe11b261d58fd08be30dec1bf927717721e643f484510fc212443f385230fd50eee1bd837f08860df4930815d0c4a11ec07d8bb907760efc3d387990f3e0d243d487950efa14a409283ab02de02a483543bf86f60dfc221837d24c20574312847b24ee00ac00d84511036200c07887c30f1a027c1d58d3a87770dec1bf844302ba0df4930862508f649dc5dc87e1101a1e844048349092a1edc3c3816d024a48d433842a188fa0de41bd837d06fe0c943ed82a11772498422192770c4a05743d8847b077617fc21987e1101a1e84404919f0d921a043db812521f50eee26084b506f20dfc2c284330fc220343d08809101e207c8cf85cd0c6617c43aa86c485431f6c15088070f5e0dec1bf87b70f0e027c69e84391a710a86015801b01de0efc16483bb098212d4831855b0bfe1614150876f0fbe11cc3ea8811103a1f9487586c30dae1d8c3dd476f87760efc831855b0bfe130425a858505920c943b784730fbf0be4828893485430b24192847d05ea11cc15087d586fa0dfc85283428edf11f422c82a18ede1f143d6881d024a0a848fa90fa8edf1dbc2e687bb24ce1d8a3b7c637213617c43ca876f0dc21d8a3e8c5cd21350efe1dd84c1096a12fc25d87d50f460dec3ef87d10fee1fd45e183bf1a712f0e1bd837d1c711fde21c837906fa0dfc69e8e31077e390a3efc37906fa0dfc3ef87f708723e3c6d583bf1f011fde1bc837b06fa3e1c6cf83bf1ef11f7e1bc837b06fa1f7c3fb829b1ec636041df8f568fef0de41bd837d1d223a6c1df8d4c8fbf0de41be837f08721fdc14d87df1d291fde1bc837d06fe3d9c6c283bf1eb51f5626084b50f62418c2ad85ff0b0a1f543d887f706f60dfc70384391c051fde3d89063098212d42ff858500560a143f1c59d189d1f561dd847d098200ac1be837f0faa0a141438f4d214a205c40885cd21363f8c23947d5877600ac00d80ef1bfa0b84167847316ee1f8a1ddc7b107761f6c3ea47f3889e20321ddc7db098212d42ff87d10b0a49dc3eb837b0fe610e43fa83bb1b7d1fd61bc837b1c591fce1bf83791c620df41bf83bb0fbf35441df8e9e8fb7100c015837900360dfc3ed87dd81e21dca3edc403098212d48c347d5a0c61f523e8c4290f5d1f3e2ce82c08f97171429d47c9892e12541f347c7828205bc80747b3a1222f0a3d8c02b003603ba3d7c02b003603c2251c03709451e7632383668edb10cc2ff842e8eb73f4c1c144fd8c4a18742e1414d89da05320a9c6250c05009e013801b0145040e24687b2804311cc3f981030042054a118d247247d00861528021097608c40de84fd0f5d08c6260802b096a0de400d837f1fc60be43e1879501de11443db8491046113f625a801b1f86414453944498c7211220a9c10302a611ca224c0a90a52097c27e902882a7054c3ca4289856e06f20a9c4c10056430c14387b11fea1f0c3d8837b06fe2ee422787b8820711cc3f987f508fa1304015801b06f60dfc0b787f72186040c0a9828701de0a243ad87df0f9e1f7424c80a9065e0d1c09185cf027a19e434086590eda03ec07f90310fc61fa42cd84488eb713040158287096a0dec1bf8bb90eb63fd482885850f3a01c43e4844f0f8d1e7625a801b1f8600ac07784c1050e45043eb8797889e14ea144c4c1096a)) (q (ReplayFast.packedGroup 6 0x4ac4ef831c80b7016c66c41e583ca4472176c10305da0b7c173892e85db0bb429d4e5f820e397a73dc5a31cf50bb617882ed12053b767338f09052a3b727f8c34f02d1377625b839c85733774664410f8572043a7f7c40926453a061e08e6a9b1b36341e18e809fd7238447282e311d53f7677e8ce503a23ac27e9c59b021d35860188d609fa304646534fab9c060b0a5bece03058d28de5be8fab05d228da7d5cfab11f5397e1f6844287ef465c1fb90c8922b24544a6894b0292247a2efc3230bbe397a7d7d28f0a9e10ca7a1cf431f993e5e2ef83229b2718947cb446d8f6e16fa18ac31508da364a7d5c2d111e13e5e28d8e029f1f17948fc4f8189be17127bfc599037d368600e8da09ef341cc0df4f678a9e40ea7b1d28f2035170632385c09e9b0bcc0fc4f399a9a07ca79bd04521ed3c5623b80e898cf319c1424edf8c7e0bfa703c5f71c0d3b0e70186309d3f189418882c29d370d4c123824900c23a4274cc63f24813a5611e82c69d2341140de47df9fca1f7a555caab0b46131243ec881104e0b5443e4e7b873213e273cc8bb110622e444781491135397e2f184c49b070d4c3e6900080ef02fc03b45dd9b060f046c343f38bba0fca71cc0e52075381e2fe86309a7734dc1de8d3a9c0716942d084c49bb70094298852f0f8a476a28ac5150c6136ae0a385c49b4f16ec2de86309b43008c0874d8b9b1216bc6c540ed81da02ca6cdc119195935ae04780b493130d941b381591311034e2d884cb01a5354627c87a69a9f12f4142428989ea0a226a6d167074d340631f860299b3043c0b44895a27a16bc44a86e699a31edc3d44c898c860daa3bdc5af082a1dec89e4c3fa51e131261ac2af22cd2f8606f802c978717ac2f78efe977304942e690e09753137420f90b2971f1e9c3004b7d8a764a2c4774ae7826a05a2563d12f1859286e366844293bf154414249c9853a37ea49ac12f025600b244ac7370a0d22461188dba8427084c09790ba90a708f40b4481f8316205c0ea81d71a5120761878fbc90371904857455781d6155c5e0441789963eba206c1e309d22e3a205c81b0816393c20b8e308817102c2068e369037286c72945c18b3a170240cc17105c2046a40bce731e3e07746794477876e0ed428a847683cb0b240f281d3158d205609185cf21c1003e265800e90271a4c39b8b5c902312e42c4480f880e0b5a406c01321d1202e41482cb1059202601f918c900f10e4400917f22a120161148223041e0d0a401c03f01dd200621c8fe08fff136414a8c348ffb1cd4326930e839f0d3c32085db0f9907160e281ce8ff31eac00847f7802a3fba3fac03d21a51fce31b8489013e050a2b8d11921e100362a084d10bda143c2b887530d4a1adc00647df8fbe041c221477b8dd61b9c3a487370ef5170e2cd85c28fe3351c6b082951ae5048631e81208fdb0e7c76f47eb9de2399414a8ed88fd332fc5738ce0827f05bc244813e8fcf37ec6f482951b69172622785c880cf019c8e347e5813e3fc2399c7331fd51df62e7877c8fc317fc2a5921120791f7e22090f10b3e0a121c9cb4f07251f7618a83428a5b0374077423b8a5a08ea3edc48b093e055c88247d7809a038421080f48fab47a40a645098a9a137c8bd8283002e06a47e14075806a458402b86f90c9a198c39a807508a24552283c5090942141a3e8c0c1022e01da3e6c4ef249d004600890ee80e7004403947c580224bfa3e1c01125ad177600885dc8f83004488a4131802204c23ddc01124ad1ee600892708f6f004494347b5802242aa13cc01104f11ece00891dc8f63004489947af802243723d6c01122611eae008902a8ef300443bc47a98022402a3d3c0111ff5042600881088d9b00447d5402d802200b2262c01109890c2e36d86d70d8e1b3418547a38e860ed439792908f430f0c1e38ec2839f014c5f081cf179505860b086308f1712cc3c546c988fe1b223cfc3550f651e6e1928d4e891f1764247479980762ea23cac06d22451e4e0bb92728f1b165c4e440b3802200940594615865a18523c5c4b921c51e262419244828705d40a1400789aa001a2cac3490b291e1e19390348f0b0b5489d4783806235da3a7c6410e9d1e0636f83588eff0be43ce477d82461e123b7c621217d1d8e122862102b23fca3aac40108611cc63fc8e5f19111c061d58700804b009495b46058bb2181238fc2c1057e187c98446e38306061c110430b86160aaa368ce17080e3842139c57d04e51a1604690a08a0b13a426781c90a09136e26d84cd1ce1197e2cc84f88c6b1bec07445f199a234042a28d248b1f0cc454844c18cbe214a25fcd6b078e3c0225dce7b1cf23f7442e44b59e6e3ce223dc0110aee15fc898447385f2303a1ecc21b03f10efe37190b10ed50eee2ce82c486ff196433c813886fb191c19d836686f71c3478a43799b4e3dfc1e18d9886df0d1c31c85290e3d0a866d98ddb052a379a081c2e505e214ea00dc33120cd00461bd837f0036110c0ab801124c203c630f849e805748f436840278c8630fa00dc01100560de400d837f1122009c008802b06f2006c1bf880701e202ae7cb8e33080a38c2013c0110056006c013889501e243fc3228473093e46f41a2815521da02ac22680ff0eaa1eda055c7a70f4202ac3cf402780220de41bf80270f56112c08187a0804f) (ReplayFast.packedGroup 6 0x40942e284c1096a3b2c25d83530c8a4914920928f2076024c368477785ca01744888fe3096a3a8c22884ba85cb01747f182e500ba17142be8f8112220fee3a584c085cb01747f182e5228e01743fb891109820bb4111820b076e484a172c05d1fc610cc201805d2096244476582ed1d460fec4eb82290446207417243fb92223b2c201805d20961fdc01283a3229a43c414282e500821eec315911a85cb28d48e0911d0cb9024e172882280bb1fdc1fd8777202a43fc0bc805d1e761d1a02ec09312221fdc1fd805d0eee412c3228b7721a60d341d1893b0bc21d1a49dc5ab0b7e165c81d877313aa28d48e191c109ce447469580390a72402a3bbd1810e8f34ec237c3c3078e38ba049c3fb0c8a01742d582c90fee009448883a300da10dc878859b00f2491488d85bf02ca0d5487f9015005e01042f0847d0eee0c941a08e97044645dc049822b0e8e11bc6a581910d321a5438c86b308ae098c33f88538a462592237c86312c219fc474405d87f6412c3fb802512220e8c8ab893b228e28245bb90ff08364c0402e857d0aee16f42dd82230452465c1b0833b0f8a117497e8ddb0bce197c23788529413009426082fb1bb645fc504924d0f8928260da865e9407133c540493ba2ae0fec82591db086a10cc322848b24f23ebc200474b8446476411443fb86060fec3a592088f430d04114474b87f6451c48883a3060243c418187f721fe122c1da8d4b0daa075c29c91fa8dab391c1de8e470786365a1fdc93b12220e8c18090f10606412c3fb83fb2106416c25884b320761dcc4ea9015076e0d041bc8d3b0f422cda1fdc30121e20c0c1a6817921fe1924501877307f640ec7f5881b0a9e49ec7a383790e961b52501c303069a0c044ea861124ae0acc15791550e96280c5045257946a470488e83c71a5544760eb82d6927724441d1830121e2412c3fb893b13af420c259911c92770c04878893b086a100c181834d093644743c58faf24f63d1c6a5874b05ae28d429d89d7089e2382488c7f71221493e28a83b2a3ff12f41d950538a9a0c3c1415047a3a612f4960493b886610d449d846320a507168ab81c49fe3039c0718ff1050528965128dea8eef411c3bb84af097247fc2c5524d8a2e088a48bc51507710b36166891693cb040c16789e4a48f492c6f74ae7869a0d8419d8ae6a413161c904901492230e94488901502f243fc25f87431e76088a6b7cd6f1ace0f247824d6f878a0f1c6b749119222491c7c083a504461d0c25f524b878e34ba923c9112276460617d83510bc2460289dc3a5097f44ec25f4911874a0c0c176900485bf0b9416f82cd1221491632290f105f60f72921c4111bed093e127825d04a6287a34fc69f11d148fe2a6858aa47b39f4231841b004645dc1dc4f819f02420a66cc64319b1249e4938434a46f471c2c55235867630b28e3d27b251d14562888514a1a70d344ef8281238e0a1279dd04b0fee0d3402090d306763cea908c3f5046509f613e82c6a3f3010c0a34feb88c60fea7bdcdef007234ba4eac9d5153d28966da829b1bf5093e546824f1449141628284cf1ef50bb61768feb20564a4c4fa51f59d320bea8f4c5f5243d47769208e90a3b3081c1a1480381c2200a46dc0df11b521a643489d910aa09644e0486990d2094412f8a2490d3221c1298868a38f430c93d51c5861e0a1a8cbc5170a26369a8c3d04b100546068ed86450b8a487c92082fa85b70b6c47f517fa2ae369a899c3c716e53b0e01d91328ecb0d4476147478eca0f1c3a3513b877a44ea2f0d297076e0ed42f08da68243029c0905155a52e2e9c318513b8786359a89cc0391a5544ce01b8d368f771fdc82587bb0981272e106802c90f321e44e55009a0123bbc2d78ef0938709644e15131a262094c12f887aa26323241288a6690f344c4129825f10f144c65328251118d272e4e58a14a247380c3da4a03889e280a825c0172095447621a84330916100288ad11909ee4812881ce290522382a805c4cd23020e0a006c29300191df6197877c88f7009423d4e938baa3a4a3f0c41b0fc1004689c801080e712c4039478b897a1e2a3d6c0250f591de601287788aab155480542138162084a877c463083212c41dc802309660ffa876c07d00f600940164475833a11d2369c16d0da514d629a8078a0b305b49214e938c4a3a4a338c3490ce102160bf80848c7318e482c43bf84aa0efa7b6c3311ed9429e19890a68c1707443054279831209e2875c29d1c39424e2089092a1d345b48015093882a394a049c33b06c2424c04990d2a1c705b45244fab9f56061415f50dd8c961b941c150c984460c3c10b4fb1a59226b23d0c3c70f420f0c0e68fb084771ab437f823b151e07ec1d4851a861f088c18782288f6b49bc3da476d867e3ef43b650bf85d22bf285dc2e305c224fa859c219254542be1068322a1570cfc10b4f69877a3da284dc3c716e142662a6928c8a3b008c097851ca1230f1c682506787863da2831c2f90685397696d853a8b1f163c53b47878f0e3972828d16703e541163668444a03b086c80e928c99330f1c1de8c988127024c10b50358f3e4762818c1d51d4d3d262cd8f48a0570bbc9254aab955618c2814d2d90501403e3db9262a0170c441414ffb862246fa66cc5d90c6111d60299044826304c423a409982ba0264084412b8642))) (q (q (ReplayFast.packedGroup 6 0x1f40f74f69874a07e27a0c4f7074d39d62668e749d7f345c0e58ebe9e4f4024938853a9d7b3c9c7b98f71100e3af26b5d2670a752b460eb81e31941274611e8d6a865727444ee832b13a5269e4d3832d15a139d601a91d8801307340044cd99cea3da2586c61d1e81168e2d18b0c842b0d3466c40b18162085255bc33d156d4076083921080e700940394be183122f827f7c53f1fdd0fde25983f69ff705bc84a439386e60e4a5dcc21f2039120e2418bb89e83189c7fd4a3786ce3d041b2443f946e480412c9202850b10fc0b440e7850a0a0c07390328c0b19042468604a52306a461b526f84b22262875d26f0a753da67b492911b760a646e44f699c1e43ac6dc4e838c3e3da22b6c56d1d05333e82286cd199d49c69388deaa5230a5c14d8e2a9bff37fc707528b85820afc943c61f224949de1ce83a6a4eb3b8c77882931db149ce0d882c4a4e337ec14c8deca20344047cf526f91ea0bbc477526792fe0bbc4685261a42e0a02586c39908812a9e553844f121d11fe586847f135d2a065408dc8a397472c051525784c24c3281bc1d11b952c362408489161911fe23f89a898af315c81b8a169f6f0e7c8784ef99f6e35c2758ceb11e35364e0d58d928f5f06ac3d74ef5852a3b82758ccef1cde4c2c7874c179dea3ac477c88071db5304e0298c131002305a92ad1db0cbd457e1a8915e97c7005c5e084b917c51f1e04f87c6a49b3c1c16b8e70a2630d3c140502980fa43b472dc2090165333e30f8e5a8fbb0d0c1a787dc990707ac02e4c6b9216209c12c88ee964744c44e68a1704b2219a3eec1690fba18c24eac42d18d6100230cc619164509fe3bc827f016520ce22889d48edf112c41940ed848a1dbc123408f87e203b2031c08f00c602d2635d2e30869207e40f8ea91906333a121cc6b061a090c81443f18ef20fc4059c0b30489364e11f87ae865f364c4df832f133d491612f924499b707340f18cda9997078c0eb8ccaa0a30bcc82849c39386278a415c8371056052441c524592ea09444b0520992c6027c43251fb9f3e4b9c2258200a00340041254cc583c6075c66251d9881a1dc2367c435085a0384813419f938e1b3c0cf51518c8a11b2718ce0122a238c28c3c035194133460c381ad047e33428c0c1f305ee459a86fca9f21be2a1a8bfc2af18d545261938954a2872a1c567832d1349424615b82fe924744548484151924640d462b825f02a1424e0258c21108542463bc84b92409420e6a382d71acd3c0e0d481f298b7316c5ec47fba196409c06d82c681db09140af816301d909f63fd827c880b1014781507983e60c0a82fcddb048d412e88c83a69087091c3bc82450c56189c05980df10853ec66ed879f8166092218cce6f1e36077467740f5a28603d408480df058d09f63bc824502c609f4059416185620acc18c816102d11e1e3c3879e9d9b0e341e9497da5623ec23cfc29d1a52071c7664787853a07740e48cda8b1f163c4be879f0f0d163e3cf858f12f9401e6f18fe5085d19967d3866520dd14ce2998630a00720341ce44d9976a13640ca91490ffd3eee8748fbc9cb73da4222453388ea14ca232c4651f7506362d7818c98f710542038c7a984b30947624c438b5e310a18cc1690632396a7f8c98309022a722a9c5d90aa5239631388e49fd70c7418d861d24a93f46186927b05053ebe00f8be29557187c312862b1555031e04f80c69f0310cc7f2879a9ed31894315862d15553d9e7f8828494a714ec48282ef150923d650f8a5305d223d27acc9d112a60ca44e94b4b966e2d2c29d4f4f8b6616dc6d74dff9c560a3c6ff4f3b869e3d9c8524efb81be46fa49fc93f095a0b8c483480b901621f273dc01f016a485a6feceff0bd63bea6c3c5151fd9341e1de8d06833f4c0c0cf884491d74244648409982c602623a0c741078e0f146c342db852637f20dbc8eb078a3da2081c1b702060b6a035c15d02be01aa4f2c74f236524462bc8581098923fe493900291d73d741e08f5891c74a7405147419eba0f246bf472b92223b92108c54f07f1068e0d180a2836f06dc16d41a3811a084428d40938346024a2b9c741032110ee1f4843b249d024e049872a8a2f3f446f543138626145c2f3456d85ae3d3a10ac21504990b6616c8e1089eb13a480344499c060b0216fc03519550b6620a8e1c85a701c40b98448846b1bac2d7823484af15cc252856c836f06dc47582d111c506de17489e48127024c12b41a385be068c48182d311fd068e17582d914d901967e48fa70882110c27a80648217068c0db91190372042c82f4e63851e398a72dd217050d0b361428fe51e61040e08182e70599364e196833915d5354689783429a770f1c69f4b31a126396a3eac4390fa92bde7de879a916b22d4418844f11712a062048dc2941339542048e4c93af46e46a849d5889a2cc2448c89113aa112c22784ac93ab24bc2268afc91232c14494845115ed1e6e3cd8890939f2894804853a927718ac6c942dd895e41e216dc53b05b614ec4e782dd11c101fe143927b237d017602e803d22c601fa488c2d71cc9239673d87a680bb461c1d2805c9047191432085868fef0c0c17d86450b3a16fa3ddc98b0a46261a12bc8e305962392127c24f04ad0bc68cb87c485b70bc416d477784460b963a180e880bb24441d1904b00ba0b943bb8fe323de) (ReplayFast.packedGroup 6 0x42ba030c06113a118a63148b0c8a2314447e34665a0a207e20c2c1850cc903d61a98cd08033006407a4d43a30207e2095c34f02550fde26183f698e30704922424398e2090a1f9c4b907e533662be92529977122c9324c7b8bb24c4a2e3c5990b8d1d7e32285c70fc63dfa309c0a9024a0eac09d86790dfe1c741e886130ebd31160b6816f02e220b2621c2ff1e060c0a5f0c0f300a1274e4e989f713ba0ccc4b24131830e44bc61681309033464c5f0467782ea0ccc33b8818982b15fc2e24bc3845242ac11149c3980e38dc4e183c71a85270e72a8dfb180e38dc5e18cbb13863724621911c978737ec72a8539182a301c71b84d3188a078c5e183bd078a37247248e5325ae0e0c73a86e71bae1cdc0f38b5d140e390449387a3223131166fd8c071c6e07541e382d71a86310e1de84030ee62cc47248c2f97de118c25e8c2b07fd30566038e37007600d46e489c31975301e2f783a5197517be2f78dfa9787395470e85c50b6e04644a545ef9caa078c5e18d43099214e41cf8e4116ba474439a87391b9219343a2821b261e379c727850f1d6a149472985ef043e38aa5e1ce5519fa0e7c7204b4780ae3f7a409c03b099e075c40991888adf07742b741d9823207648b849c39bf601740e081e91bae395427484c90a72140c39a86a51f6600246f3821b1a860f1c1d28e3690af070402e47dd806607448c486930e6e133c27482d7230a11449604655851a35ea1f9c59f07e50d961b2865506cd1ae66fe8bc324a118be76d8eff051e3b8a316c3ed0c4a18ac28d8e82880b104420246238a5e42b20c9c9c310ad059e93a828b053235ea0b2c9ab24ae21120adc09b069a0d4c1a78629168e30bc0d0815b0d72087c342919702ca454c7cf858f180d05961de8c1482b7056c5a38b4482b730bc0d08b47069e0d440c5816519b2064c34c86ed0c46056c24f8ae918f62d920b2c15b0c46059431781670c5a0d348f687dc838b07040e24c2f8c46056c24f894192824282603cc4318892ff631183510c5a0d348ba4b478c46056c8a7849e8c17014c1a7835106a60d3488989c70c1608b45fe8c070a7209b456a8255168d182e1a8834d06a6444c0298fa304da2d2461784c90a72182a7d1c34f06a60d345218fa31475276e4ed8216a3bb106c7b0469d83a21a745ec43fd8fbe0ff285cc2410445407e21293208aa3407c28e4285850a18c20b0c6e3242e0a1c0b08935217105862a88160831b0a540c65161806e43060e48504a06724d481946f1875641c437886388ed343043b44f65a04a47bc8ee4aab9a3e07647b2493b9556110204cc09912760b127efc1d51fbd17265e685c922c14b5e7fe84630ee5474626781dd10263f52706c4cf03ba015c8b84d7b9c1a00c498e8d7aa1d7118c04b50bf83da01724e9d0bf06720cdc4e950bf92a60cd44ab4cdb99b647424e4cded139236d285dc1e706050b6e16d8e1c94d729ac16a8900a15b175c85648f5a1d623d417182e111f524fe49f92d7217642fa96bc53b05de2a1a964c7ab2585054e30f8152818705dc0614e87877a3a1a960c055038e45c22b9c4d50ae530fe40884df187d4af630486071022137c3d352bb896e12c48668b8e9a37346c71983c11c5d381670283bd1c013d9e0f8805c9d5313f4300465d8cba16dc2d98ea8939f17144e7416182c23d9a7d7c4b3095e3ebc5e04dc39b8636f2936d26d01793f4e9208fd2a56f0eac958c6670dfe41c2957c42921fd4a9e1d59070a5470974175835ea3cb1b7c336870523ca0322913c03f009a0e9a102c50f040944e6761913896ff0f1c1de8b7ea3d7088c28c820d0685463e27691ea99130d04644512984da46ec8c7912899eb33d44e347db89160fa43ed849f0c4a489a159c63105660c32852c343092642943a18f8ea2e300cc8b84ebf9bf207746534785912e22bc4658785107104ee0b7813a99a73afc0f181cd19a54a6686590b2a52718c415b92989ff30fd42494c67895e12cc63344ef89de3fe2933c419071546de2cd91b6a4a317b478e51eb845a01648f5522989a2132478f49d78c0241544eb41a789d2069a647c031191d188631086270c054666271846ca2bf0d34704915ea32f19043014f2f9e5e1712893c4dd0b7a465c61f51039a96075464a4c99817a449c1ce4c9599323252864c5db1a0140de6fc9037194d1486157852117813e4e29c8e509f070614034802c902312bc4084cff89a613242688f84801b003467f4f7da206371a235c46b01293d2e1e383c31ef9136614a84d89bbb00746ee4d279a4e365c1e28dac9a4f0f241e38f8299ef132c8cc4ccb9996349a663ccf7198d3cfe9148d289a433a747c682951e7d33de67b82951a413a9e7538f93052a3d2a5fdc30f17f64322756c8630a46219a755cead1d6e003475549c593da271412c8858a443083c1105211a3fa0c02670c1d11e3d02c61a8924f076a0ecc15b80b099bb33746728cf3001a338215cc3bd0571480e1e38d40a4030f1c6964cc5998a488268dc3c5077a391264acd1b0786325226dc4db1cce133c78343ed80460fb482247dfa1e21f7a898c2911bd1277e89889de9b07360c12551bd810e02d26abcc8d03a2355a84ad1bd11ad40c67a081f29ef342547bc4d27a062349a8ecc15920d940f60ae903ca12b49441c54f7388ea06fa6e1c4071b853dc60b980c483df)) (q (ReplayFast.packedGroup 6 0x2e620adc15b20ae05f20adcb9902b6063460e415b978e07140ad82a716e200dc60d91890d2219341168c0d02fa014c0ce8351069a137439882fd221a304a0c6cbc702b6306c5b880370d1e302c0c68052854f014c60d815b16e216ac8b0422d85922ff20d0c5af22c105f6116817d21360682116c17d02b62e620bec22d0136056c4a28bd502fa0a9c527860a854f08b404d815b02fa2f544a2835106a60d3410f911306ae014c61982a7184508b61a9834f045a30b45bf81a0845b014c0ce8351069a0dc4251822d03e60bea116c371145a014c0e68aab178a08b459e87351f6645645e94b3d80a6128c51681cd09d206841a8834d16820bfa555c4a306a20d3417f8053145a13a40d087990d261cdc0e68b4089472cf41b88a2d00a607345558bff16e62f2c1d1822d09452cf61b882c91571128e251805918752ae6029819d1ece2aaa1b8c371069a06841a8835319ea44ca555c053033a0d4c1a681f709810dc60d08371078e2dba1b8c371149f07b48af4371945a014c11684e9034213341b8834f06a20d4c1a689c71f46444c1368a4f167a2d246028ab8949f28b40d0805319f602fc5ea860a945b06845c4815b1779280e196889886af0d5c5cb49458136056c623435780a608b45d1805306a20d4c1a68357145a0a9c5cf49418be617e423a47ff8fbe3eea3acd0ff05fd1d5e2a6901e8ea7086480a4731883e496a388d2c504491bc603291148bdf0dc402b90dc8ad7097c378454183ce3e9a275ce3d1ca233f46fb43938a1a0e4a22cc399074d0e262738bcd14061cd400091e284af0e246f784b1082a095c3ab86ed227a135c1de8ca71ef60f146f98df717de0e8c1f3cdf5001e37c212bc3e70a82087c1f384eb071237bc20a84c70b5e156c6f685ed04ae15ac93884a90a7e11622a0c389248d13ae1c48def082a131c1f385af1bd2456c1498ded043e492a22ccdf51fca155c1528dcb0d3a42fc65343e78712156c27143e580ba329a1c4c4dd138616bc2708db5073e0e946f8930b194d07661cf8df0838f1e9c30340b7897a02dc1f381d9038e033c06f84ea83b302dc726804d03b1071e1f283e70712071c0ec8c06838f0f941f183ad097a0e240e381d9884e433a0e3c40909aa015c0ec8e1b08b2475c0e081c71f5e37521f2c4bd016e0f8c02b83e7075a13548408541019e301c7268a0903b2386c1f28459887214fc348864d0e1220041ef8dd508b20abc6a783b28a8342041f384eb87c60eb401b817b097a301c7268fef01061d0c6f240b7883202da1f3c4d507c612f426e86fb028e109400a804307ce32e402b8bbd03b2386c2f0910a87cf051c02186fb19720f8c1d68425097a051c00b8e7d002a2e9c37d8e4d0062151406b805709aa12f421c81d91c362ef427583e708b21cbc1dc8da7219913ae388869b07cb47c46fc43e387ca1bec1f143e5875a0e7c25e83c909d60f8c2a0806d009a13447c59081084e13848778e9d1f1210241f291d71f9e07040e38aab1a423ebc76443e587923e2c34886970e121d24867803107ca3f643ff4541873e0e9468f44eb873e3e321f1c39f1c7d0eb61c080851f5a36940428d5520ae13ac6bc8541075a36a420183811f5a36b41cf8d9d236a201c3848d5d0ea617bc6d7843107c645aa275c08507023eb46d283ad010a355427585ef8df63502275d057219610c21f1c5b3184236221d6c0851aaa415c2108d40832b43bc20c838b002a005c82340d189aa1c4434d8194810b12f46a0804d0df636bc0428295231a35e2042c39f1b3a17bc37d8daf09aa03441d2808500ae3272068c4d50806109c2108dad1b5217ac29f8a4f0ea61d64384869b07c600140ca4085873e36742f78373031605ec5c383a9074a4bd464e84b1096600cc0ec81951b121a4434c86a50c9a3ecc33083911fc20e541d684a709d635e43a183b71abe0204042864b040603448f980af03aa1f4483545ef886e10e46d48421207e12cc97a45418a8215146d7841f1b5112f625e83bd07860c1c6cb8ccd09fe35021d6c0df1e562f041528731029a3572183c4bd077a0eb46668bed060e0e946948bed263a17ba355c51901450c1e1cf8ccd12821aac18384d5199a250471f8049097a015c6048c77080610644a28e4c98ef33347cd84af1f960c1c26a89411c7e01245f684bd0a1a33e421b90f118ee00cc0c880a30d22020400e808b0d4a19346f282031fc208ac0df8dd499f3015c18384d5097a40ec7268a09128b14fc21c89450d2200cc63b8190860f0c1c666c4bd078239441e083c3263a36b24a2c64d0e120e441d583de860f12f41e183bd060e365c1d6d31d1c690c1e18383ad084e1aae1d28cb8875b415c1d28ccc860f12f41de83c31b924c7425e83bd078637245f685ef1b8e3ad41cf8e4d1c7e10e41838e0b0d561f7c1d646aba34237e46ea81cb043633e491543ad8b8a386c08c8944860f0e7c71f80571d6a393421c9057080612f48da870b0de60e441d68eb51c9a0e7c71f9057080646d438886ab0436379410f8205060e38a2618cf31186137267d68da5a102350225ecdc91b4a0f247c884bd1e95293e2048a4e9b934c7472344bd89fe391a1fbc4bd07ed1b8e371903299a3061c9644c7b899a2d72261c17525450fb600b83ec87e7130c1f94c278c8231ea586c2f700b90cf619e8c2693a30e0489c412f825e) (ReplayFast.packedGroup 6 0x14e46084bf983c630425f2ccfd18212eb6976841da3fe10725c6d04d17552d8e20a823494bb0e4402b8b5e846b125c11a84d6901f203c1cf8c5d14ba0f1c5c64a5d94ba203c1de839f18b9203e6368c230c9a1cd44078bf909da321460f8a91899207445d6480f901e2f94548905b16c5308e5f98c849523126424b80570722193439a8c8509ce44fc60f480f901e2e345488c22901f203c60f4a5f8932125c093480f952231741de8c7514be07547fe83c51902118c4078c7c97ef07540c84a9194be00cc26a8c8503ba43cc64284990c9a2fdc1cf8c6c94bf2d8c52f8b8d1522308e1e38c5c9523297c5c68c85073e31b460f87250d2219345f9405989ce126424b81c900b206448d4839694bf297c1d28c5c94bf0ef452ecc75011a42844e148138a72204a52dc3c71d09295e4658b3b16724a9c5924a4b95222ac45149013111528867a092769407101c726497182de120a47bc84514062202438c8f712e221c452582e1144125c66118a4b10e321c40bc8a5714ba297c4b890ff103611f43098a5a94bb148c52e4c2394ae297455c887094df158c4e1410b82160742489c3a92119241e53789130596241a537c2e105aa29ba60ec6310bb22f125cccb891731306e7fb91a71a35304e54f9195165513e60d881af0f4e30120e3cab309f2071a403cd751b0a36044038d58981b3a944e14c0ba382450498591c293df0abc2aa437f91062a7c5438767152505864fc8a0713de1d9c42e411182220dfa029c05302c10a1602982849813014c61f493b80a624ea603c0531ec90ace02982b2980b014c9494bff80a6449a178c05305e12ff6029926091c7014c471453380a614ca5f7c0531fa12f560298efa8423014c1084bd380a6361a21dc0530875245e02989169797014c71c451580a614525e3c05322a92f16029924e977b014c8e345e180a6178202dc05300b52e9e0298e069747014c7b14b9f80a63cda5ccc0531d212e5e0298da69713014c7d0406780a6019a3fac0530fe91f3602987cc861b014c1864b8780a635125bfc053237d2dce029929c96e3014c9474b6f80a643da072c05301c91ea602987a896d3014c7e2463180a618c20b4c05302d10fa688283e919792d3e81d854f80a649ec2a74b498ace270a5a2c28d1c012d0614d89c280ff014c03f80231cf52cf66da8df11bf2329c57fc4d50add2aee196800881cf039c8324ab982ee098429480a923ca1e4a555cd65078e3bca539c061044129b614989c2949f005401187ae937700544dd4a2d85de4b4250fc3f50259272e0f38199032e09fa4ddc0231cb51ebe3d78010928b09ac7fa481787da3fe4222469d80a648da317c47503ed034667383c519dd02de9198cb8810b12f4738862f1e0e0e946788033073e3c446fc86fb102e021478d81950d0a3c6405b84091dc20a5406891b4810b18bc7838e7107924b3c042462f878e35c43428df889974ab450f431b8636163a251c20716d1095e12b8df882cf059c29d425784ae270a1b9c415138507460e0805d001907360a489ba801b07341e3837309960dcc006840301e632e20e6c1d114e607040e681e30396066c76241cd83a229cc0e084a3039a066c66a44a394e607040cd8d1c801b074453981c106e6128c66984cb193a32e483f8cdb0436432c0068cde899707440e68c8b263a328a251c1d114e6128c0e6821f1915128e539821f19390dce0e88a730382408c0f184a283a329cc0e081d106e635c4251d2c509623fdc183437389460704539819b078e40820e8c4a3038229cc0cd9021099629cc0e0903720fe128c0e8819b20420dcc10f821b21963aac7ee4373a06e29cc0e0907f082a0dca251ccf114e607042518cf3228a011c3178d568947156c25190368c5f066c1e38ce6894707045398cf10336339c81684a309970f1c6ab44a38436087c8658cdc86e733cc6708eb686af061c4e5417f83ce3ebc7e140099c520d5c2658cad02fe36ec0048e1f073e474471043578a7237b20bfce291bda002470f8539099632b40f1817f1a6a33f4251417f8992002470f84e1009e0e7c1c5821b1c42377c1b98b5d02fe143c39a873906ae19343a28e27261e149471285eb083e270a265c009074a387a004c4cb195a002434e81e9078e34d41de862f1c451e662d789c28d3b36ec6f68e29099632b429c881307463882004cdcf1bda38a434e8dbb0f320ef43488e230d4a3ecc00487431bbd1a766f68e290a72373c0e684d30d3a377c8ef87018e6a1a947d980088d3b0f1c10d8d348997132c6dd83c71a6a0ef4711868f808e2d62317d2c509623fda305d0b10191132e6f681d5101e0b5c1e383c5077a38942018d351c4e30bc71144a3873e38821b8d20d18f50d5e273804917da499c4e18e25099614fc5a7930e852f01348c6428b852e0a2c6db4335866a0d5c536833714e90d5e19c833315750cd64c6897b066a264a13fc20704fd0d4e57f852315f50d466da85391b8d0d3e2408700869b1f7c099431b840e0c6c0af8768854f13a434e422d80a6012447141ab835602ca0fec519162e08a20b3c1670c5d06367a18f8282fb30c46ca415b89c23e6a029c17d00a606740c6815b074a07cc8ab415b831a2ae40ad41c5988a07f484a418da2f205f4027814702fa066c029819d168a07dc1d2817c82b7056c1168b451819056e0be815b0856))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aec26f84a917861e8c07444c78a9a0cfc14380230bfe44b425491c901d10b1619f917d0ed90ace2a6833f05060b141c982bd09ba17ec2fa924103121d94159917d00e60af41a083a503ee0bb42608dea858b153419f8287002e03342ff84a909ba153419f8287031244b401191c90afa1eac2fd807f02d60a0c7de8fc9003e4b3415280e322fa0e9487f82c5233a0c0c0e084c707920f0c72244c79a5a131c64b87d51935131e51e84c70d421bdc69c88011a79131e0d3814d1b390b16293862b058a06746ad8145098d133646e88d705c62342263d29f1bd623d498880a70ed61abc33683c9019112a619f84a58a9a4b7a250c47503751266066801716a1044601287aa800b00140884497800a1b4a24ac0050ce1115e0029106883b001484340b9800a02e220ac0050d0d103e002868887c3001432c43df800a186a1cbc0050e590e4e2fd85f50c610e460fc81f3172e42421c7cdb5007637ba11acded226236d20f0c7cd074d049e8668fec823337bc1de8df2819f18fc7544075a0de360a02cc23d13b500e63f382af1449002e17c81f8800b00140058499082a2eaa005c00b00b2002c01c871508fa106c11a400b800a12645d783a309322efc24c8b43081e2edc203800b00ea04645d240758072125424b87710dca3ecc38483e10726033c5d092c7054a0abc250400b892e101c22a8495092e1c4c38b87090dd60f7c2528382800b00e424b80050016078422b864d0dca049c5ab8c790ee201d45db81c103ba41fc5ed412780b20e3c1c8812700150e460f0800b081e115c32686e5177e13342638382871f0784005840f08ae19343728403070613345df405980720e3c02c41e180b21074002805903c24c745db41e180162fcc32686e50dea1c5c01c849703c2100c2118b6508a62e442db8e09174907860058bf30c9a1cd42738391072e12645d285b7205e07845cd4499a63a01621cbc059007a00e4704907b17210e460058bf30c9a1b945b28411187a08d61de82348017002c01c800518a201645d5838f808a452a11ac059176630bc5dd412780b230bc5748234801700e426e800500b21bec7cd841f176d001600280590016100c98e838e80170014005870b0de6049c005870b0de60e9422b412797e63162005c0050932125424b839307c20f7c00580cf095214f41cb86f90dea196c38b8039092e114c1c8812717562e845df83a50b6e2d0c5d292c717820a94250cbd91729049e01c842b1852378c093917c872301647cc838f80b200e48d38baa800b126424a8497080e0e3c1f083df000a157a1c7c499092e1c2c32986f30dd60e3c1c884a12355157e00584a50eb60e42263c41117750f5e3ed861f07ad0fa622092870885049e01c8499092a125c2148423225e3f2458e4059824e0f1c02c43d78c3a0fa202cc059175601641cf8039074a0f5c21284c687af0e7c1d283d7098f415c5a18baf177e2bfc5c843d7873e00e424c8495092e100c20f8b43176e2ebc1eb92eb1742033c8bd87df225e2c721ebc499092a035c975841483b71f041c54059824e01641eb839f18aa0f2409340598072016437d8c4880b3131c2af8c5917e6193439a86f90d36139c264864f17a200dc02c91d717e2076c6418c388c9f316401c91a3152230422afc3a7098f1bec01c445797e6297c5af412780722d9c09386fb16f1049e0938b6707af453c01c43938a8a035c3e440778202126c318403980720e4c5b383930072115c5c18077101e0e7c1d283d688af01dc21080390726131c5b58457074a2cfa263d05700ed115e01c83931716077401c839300ee2e2c40784d1073e16bc5bd8bcd1f82297a1c9c077101e1264024931d08ae100c1d2905707160e7c26392f116862efc1eb85af176e2e445d78c2f02f600cc0ee921909ce015c5d9855f0725115e03b841d263a203c8908415873e2eba1ebc3d70812193a03bc0770cc6115c20a4715878a2eea331c07700722de462a83c1189a1a145d5445780ee0f145dd83bd0d0a31ba20ed31d177d105601c8127878a2e1203bc077024e4c745d54235877a2eca093c12700ee4c7411a840f806a2d0a11ac80f082a08d45df412780ee4c74407841507462ebc8908bbe80ef00e45bc8b67007201dc5c18039101e103c5c54077807201dc1de8b8080ef118c20e4039901e125c01c839f074a049c32780770b5e114c389864d17e60f0c1e4845680ef126424b8c6916be015c1c886f90d362efc1e18421079201da327c499092e193c37a866314ba31a2331c4970b5e2fcc229871518c5193e24b86530e2e4b9422985af18f1049e2018409024e318c5ab8c7920ae16bc9858bda824f104c0938b5b032a0f0c5a941278826100c1e18499092e01dc348864d024e115e62f819518c901de03b8c7f1faa415c5ef4077832a3ad46398fd517ad00e601c83c718b100e6407807700722d8a03bc80f09a2125c03b8b4d074631245f985af0dea193438b873508a62f3420181c1171901de407845700ee3f545e84457892e1a6438c83c3189a16bc229840908262eac6288bad18a901de03b8be5189101de4078bf9092e16bc3278c390232115c38d866300ee3042327c5af17f2125c3278bf1082e2eac39e804b0e32114c201840920f63142327cbf909ee01a40f381bb0456307c60182191822310405f864e983f475435387370a0e) (ReplayFast.packedGroup 6 0xf5c21b840301e20e7c01680610b5649943228577083610a404a83a318623a5c229811900c61bca030c0f1073e0a1403084230836346a030c28500c200b4078839f1d2e0e8c1c6855b08760f5c21b84031f920c5c23e8429093600243d5874708de30ac19d8fe30602046486982c903e61bcc0ce806308aa114c08b83070b6a0e6c1cc8537130e26f44c781491339018e38980630e1200d4718439b822e0e641cd83f51326148c4c743f58692445c2c886c50d960f7c35e83f52376173c2e98aac873714ec4cf89910e6626e21ccc1410cf21bfc1cc8ae314ae43948704399828219e437f867d0d8e445c1cc8ac9157a0f4c44b43998282111c3c4920715850c5e7e490ff05fe03c41cf82851f9243fc48681b6850b10ec1eb839a80c30c9480a8060812b040404a872f173a0a12050c03b230d018e38987170e121bac1c18e3080c3018417f80a080c30f5c030815f1f92106c87f8423004a169c1f680a105920c94016843b044214640fd8317026a1da40cf8235149626146fb40619f92106c24f90ff021a0c9407883a3005a10ec0b4822100c601840e890bd1e0640d2050c32501e200b41cf80a1021a3f2461b842308360e64539816887330f5c04a8d1a81430c941b4843b014210a42118de3093e187c30e844502ba0c7c2c740a1864a0da43d5402d887603c41cf802d0c9243fc7f190150836087c7e485410142406c8e78bbd02c61d6a050d0ff085219241eb859b178a1d1a016c43b030603c41cc802d087a49942bb87c508360d0c1198c31014110f621d92a12036473c2a4815d216500b60c180f1073210ec01692650aee1f1420d8429186210f417886510adb163c00444439dee0ef4779402d88760f5c016839b8a3e0eca016c43b2542137c0c180f1073e0e641cd84430436011c316802d01122dcc2ef810d05fe24342c78f50888703c41cf844308363f2417f841b1f9216b2221c0f1073e03a2078c443088218ac31283e90852126c212930101e2058c0ae90f1229a397c21d83d7080618d480d851f076615b416486639fc624322b6c56d0f822e7c02e81c121da020433191a50e8d198e08c850d05ae4972286ce2f0a1a198a2b6c2ff242646943fa8b170a3a07042c783430ad91f067f190b700b9120e0b6816f105220ac41344478c6620542418a7c888743c41eb841f083643fc93287c081e3110c223841b01e118d621283a681430574050443b8c6a10ea3e0c90d05fe1e5e3a08ffd036d18d624883d7263a464c1da863520da055c8308025092219045c783850d9e138a21dd06d02ae418494287970afa10ec3d5c90d05fe010a21dc4910c8243c47e48fb70876346a3cbc025092219043ea922487af122c1eb470f92164a4455287970b3a47bc86c46e981e60022373c09f213d0c46318831116fd195614e89c28b8347d418144a785361952206c0490d550fd64ce852313410dc601e8041045104a64ac895f0252255216fc90b0a46243a096c8ed0a4623a2065c0a70196413c54740d98a7212f2021c0d91b7213540218e11074a170206cc8130086384482b8eb51c3610941cf80d91385010e269837119560b7c02186ef0d360fd40968db887eb2fdc6f5412d825a0dc416f8cab1c36010c373873710260f1c69984d31bd6103496583bd1b9a384c10d8e150e1e1bc2096c371078e34cc0fc812d011a1eaa096c7ab078e34cc023837124fa070416f8cab1c36010c37487450dce1cdc2698deb03ee14e4965913f0a0e384c25385ab20de3e0c2928ffd0d9a17a444a83f5025a4a844e143719c360e8c709837120b61f02409c8131a660f2470c48139c32204c1e28e109027386496783c11c29203e4dd8ed486e30e8c70983a51c220dc470d87c19b72204c6f54371874a38441d18e13078e34cc6e68e1b1bd6074429c837104364c5a3d5c3bd1c29010e269804307050366709800f1c2d010e06c8403008638441e383bd078a34cc70a8e19185e1b42021c9c320ae03346dc804309aa1706655839f1c2615bc70d40d98806156c16c90571b720e941cf8e1b19560364709453d8b0e2cdc284c0f31385074e2b489c2837b16ec1c985750af61eaa006c1c100ba00340e0850903a60bd487f8fa7004a01741d3853d037a203405b453d895e12dc8a884250f81074e28481c100ba074a284c1c1033601740e8853d0a12170483e45098336017486185091fea41f229ec19b00ba412a0e1c53d1942070c65140b795a202da3edc2e915e517e62f985f90c61105686884148fab0e145c7470d8e1a3c023e4c963119a113c4ae47c192822f3a3b6cf4702891d6e10c82448e5b2d046e2471b88062f2c3b947198a2212fa38ad3010a96488a385c49321fd1be69218dee8deb079c88c46f3997232bc88e8ca085730ae452a46d385da06da350c5151fed1a2603991228d0f0c3c1a146719a560f0c6e046639bc238b48c78dd08cb33a1c7424653806632ba327cfc9103a3f3230dc57b0aea1eac74c45fb945e1f82056c52907560f3484780ad0729157e92b931a8a7b07540e58db0898f0c9428984c72556097c12e88f68a2713041038220898f3d642638957065a279a263c333229112a673b9078858b144c31842b38c8220ba0c4c18905660b12143ce33079234da0c4c54d067e0a1c00b80cd0a9a0cfc14380230bfe44b414185fb0bea062426392410b12)) (q (ReplayFast.packedGroup 6 0x1ba41968add156e430c19e82db10e20d2c053845701fe3f245934359829e03e445b862d127a03cc185c07107c9096e38580c395f6053c07c80c31279053e0a78afb04b64ca4596425b86b2053c88f8afa829f053c12d830b06b317a4188cc130b0e1422185c25b165618ec45b89b5165a2a7c19986e9067e0db456e425b84b62cb4142893d136a0bdc54f80f3157e0ccc0158009067e2b7212dc93d136a22dc3f98a9e829f24f41708a9e818726d445b809f05d622dc12d8177018619ac36e835906662a7a061c8b704b601c4061814f06222a7a015c12305c205c419980fd04da0c2c1ad860d0c1e00ac1fa462d801a12ea30fc3930685184e0758b7e84f709ec7cb45fb9696270a2e9d075076d0c66665831881e317a407845b58672002229ec4df25890dee7f28fbd186e43a21a2c37b078a1c3207cc0f9068a27ca07cc0f911d2276443187f312c103e61a280f9142e03cc4748a0713e62764170804306060bec29e8025067e113450787b923fa17040de91da8a7b0d144f9896101f2276419986e8868b14f44b040f982c225842fd90ff13e60d1443188e902e6100c2da809f01f210ec5088a0f13fa049407f80a90ba610522fdc4910b6a25822e9c33313b116d650b89d910c614f44f987f311d114f680a88e9068214f44ec833b13da285c0bc886302de499423e932f24d225144f1453d93b2285c15a853d21c6113c50883d7141d157e2cb855882cb05942af8f4484ab3e945218255113916b610f901483db01740f68fe28b47435c104868885e3366c70740299d06333c01483eb05e105fe0bf801317c50c2617b87e2812b02546ff40e581ca0c222ccc0250f620e4a0b0c47d02c216622cfc957119a167c17089528b3f20ec4b08ab912b1058609b847d0912219c04f90ff13a627dc4338a010ece285a09bc59f0902121423e80f911ce28140b69285087628444f88a0d10c209841a280ff13f6027c0548767026e107207cc5d921fe206c0aa874f184e03e41928161094e108c17683030085058642e809f02c1167e23e8599919a254c87f89591076255c4b082e1157114361778ab88a0b2b1c04b44d9923a0bfa261ca6d1bd90a4e4e180090526382a253c49119b10fd619683f485b7106c2fd41ab802606aa04ac09505b50fde2cf83f688ab274422a431d8bc60c7224cc41f093111c60198bf688bb06248d7403b8076194a220c1751459101626e873087db18f4261402980520fb21f9c4b307e50fee5de84c48307060c95e4389830630221bccfd30c6102c639780b0862b1204309431185c219da0c3c18717fd0bc601287f885cb061c17842c59286098449442bd93be0af418842c1875a349a15ac2b52652258c4fa8c0113ea285443292090ece27fa15aca150a462862045c80d008a206202dcb61060e0e9402d931d0231016e58b808b01020e9402e818b00b607ac8f08221263a07ac0e083a3056a1a4c39b82c1058a447420183731a3617fc2c382f916a90b0616082c5858a13a454842c59d82139c54842c1899e00ec88e844d08a214141c48dd2856b2ec4286405b962e0224043808b22c630ac1d2805d036e0e8c02d8fe30569016e1d181b703160924917862b093a016c2208ae900850ad60c581f10ebe2d540c581f11e463e7c24e90f108a216bc5b7911d040247742d141e1880a3c5c2038f04826b237417089ac808b011402582230e86011400b804d097d04a680c81e081831fac2538e631ce502ee42c89e704c227b200bc0bb008a012c1608379002e0bdc17a83fa81770de400b859d24c603ca00bc379009600fc1628f0305820c0c00b862b058a0b041bc82b70b4a169c8009226802f0b04025804504520d841628223040e0de40268017002a02ec31386290252030418a813508e203a2094c1631d29030612582b502d102ee1608045009608a41b186310582012c02282c5217208a407984030f42088c10381fb064a00fc0268017002a43fc245874308fa2b9c8818c951a9604a407d8ead0176030416b80bf13d62dd420a42c58582012c02280150452088c46f84d905ca130422e836305890b96022804b009a08a400a822311be13640a2863109360b9226cc04b05820de401f82b703e60134022804b05820de42d382b7044607ec11484c110d221e491a87a1067603a459181d108fa158c4e28f6d0f910b0626c804500960de401f804d002e12e42d291c51e820b0226cc013008a013401f804b06f2088c114864f24ed0de6025803f0b3207e42d682ff01e64abc2018017202a0cec14093290b320704025803f009a01140178759044628ac23e874303f6352c64a837903220b5c34c87830cc20a5426c87d10f76429c2918a7e8b5b1664025803f009a0114009822303e628843a192e9229e03a22ccc5991fc6012c02282290b320c041b1803f009a004c2d692790e5249da2d6d14f21fd166617d80930096013402292150445153e3128e9f17aa0b0a18ec20f063914de25784b90b323cba237c9d108aa0e947ca44559d8636f21ffc59d0f69063661b818d22350c262a783fe81cb0c240724453876637741da4447801e35a200dc5cf212e006a21ec52311d90fd609190f4873700e46e54399a3de197a18bc7a322c90a6662d8770850b03cc02141179ed61f9a078c5870ac2270a04ac2991385018e3ce8989087d01867f18f22805b) (ReplayFast.packedGroup 6 0x2e4c04081c1045626ec0f592cf01360b2418385390992051c0038ca523a21a8a003c50f000e080c29286a90d4e1a9432b86b10d220994133818f08e205dc6599085164226cc52483ae828f132429c8e611b66080c3538737073e2d746df412f9856087c0688b93025e1634527821d0c56051c4dd81eb1885051e0248fb1234e16fa097cb930112012496780d1263a087c10e8c2b22c6026c0b2812f05ee2d544e3911301fa0c1c0a38515040209ec1ac91e919b109ee1648dc500b614e46a18cb723a238f20a3c1c5064a0b2423e81470282476c90f867d0cea046c03681f3025217f4602412f825e3e7c0688145263a087c615827b0c3229bc4e3427b867e19044e38b7f0f324702097d1a7083e2fb41cf83e91e4504a61a1812f04f62f02068c0d100ba087c144931d016d034609483190512034410e85a3068217dc2fe84c10f9a48148db83028b4703e402e931d043e30ac8b185a306c20d8c19d81171f7a2dfc1408fc9056208b46ca45a388ce0a22094c28901a217fc07c812908cf148c62b412981a20a2407c85ff0252148c5914129851203445f6805d06760d8c1b080f90bfe0c6410e9163025245dc7fb8539060d04a620d848b005a1bc40948d9520010c66068805d06322fb41d3446586823b2a18cc31906821fda18cc3190fee4c7410f8c2b06c20d8c11681170562434a18cc05d074d0a2602e882b074e0c642d184d5263a087c415838f03221a6437680d100ba087461591630fba0a2427b911923ce20bc378841b1e5a119c24d849d08c91f766f78ca71b961f746fc482f9eaa2d946f7482b81a201240a3931d1056095c7cd482b81a212445c980d10092051c18c931d043e30ac8b1849d09362dcc1bc83030676045c158828086f3476c90f83788b47087c98e8db486334c7410f8db5263a017475f40d180ba4c7410f85a31056034496783192462077425e43199d0239ba068c31901a20f1473340d181a207746fc482b82c24c746fb85a38b46017410f8319263a3944414c53901f1168e02e821f02c20f141e08cc5259e12f40f181d71991045e225811701f1009601285a288af009422b436d804a0db2316c0250c590fee01283fa80530094014418d804a063240ec025233106f601281bc8c37009430d41db804a076a0e3c025038d206e01289d689f3009427c4817804a205a40cc02516f9204e01289348133009404c4449804a11223fcc02511c91fd6012900e8fd7009474147db804a45423eac0251221177e01285de8fa3009450d4765804a1d923e4c02520891f160128e0288db00942364535804a14d23e1c0250f891ee601287c28f6f00943dc47b3804a1eda3d8c02520811e9e01287b28d9b00943d8469d804a1e9a084c0250211183e01286cc898b0094262459394a60b8434e4583a5de2942225c0f90a462772061c89101862ae458a8932858b3f8c162844b0df637aa225c58320090b16448850923f6098412d8833058a112c49045839dca00841e28ffd1fee3bb424685828a1322d428485928bbb17741e490668b27183c418454382ca2aec12a40d38086034c4e144d1877203a2256c0570992134468787c11926339429c84ad1986075c39286930e6e0e7c5ae8d10895b134468787c11926015c1e490571a2a0e7c2128419095913463e083c7192512b66898d11001e3462243c4870281034e6e58df901a637a21cbc907095a2ad41678a86855703f42c983970a860aaa02bc7d10f920e9468b87d10136002437d8f7709a20f241f18f7500ae109c82b8e8d1dfa02fc7ef47d18f8236423e4c3c71edd1f0698e80088f770bb4049902524811ed61b982d68f53137422e4389a19a0e220bfc1e702fd1e2604f90c68f0305c4194835c8ee3027c09a450389b64934281873d0e7e1bb434d83832312399a145c0090516010a3b7c54d0aea42ca106cbfb044608345f54769981e0d04808822502b208841248047235a466a2d1c197033206a42d14763865a02e23adce3b0812270a2b6c3430ad9132e95484ca8e670cfc86447318a462c4a38bc04500a113ae2758cb684df09bc81c4713820211ac1da872f173a05a400e802306f11c466818e668ae713247df85728e1b07e415a41158df61712002c11500091c2e7da91d484ff163c13f819e8dd74a845bb8be68d8b0b8c49b46bd86e636f2147cdeb051e37a234ec7db14a51a2675083c31aa519de82d87ce8a2b100c79086770c3218fc344857b004a113493292e702ae14d42cd80790a2a0e7c68d4689889a4ba49734677880617a42b489c301e219148bb8bbd0d3a4a3426e8d1b1fee1dda12ac255147649bc12a8ad48cbf0dcc51a46538ee610cc18546518e220882327c40d045103065128fdb018117ee07985fa8c6b117495a91ae899b1d8c12342cb859625fc46882d512f50b2e26688d70596234a266c2e1059e263209acd6b099a0ba409a462d8b1243342a5893a8c1f1dbc41b460d94b635221b6d1af0a3e0db2284c44d08a222fa18fc5850b1e152418f44578aea04443d443f58fca1e021f2c04516d10db6224890c86b31864244816486230cfc557430b9fc64ca412d830b0a4622ea185c2f901e64ca41aa84ad04b60c2c2918a0a861718b4185425b86b2096c061831106821d3a12dca9f029e03e41ac8b2b05ce030c12d89b51652049445b816f127a0a1403883010682))) (q (q (ReplayFast.packedGroup 6 0x71e0e384c1041208a48508008838f03e410c853900ad06ee25681e300ad06964dd877907ee065c0f740ada1fe122c29188c7109a230c41a90e3110d015646581c70e4e015441c845121fe22ec23e848b11662314230833b1141015646488391196225c0dd81c7115e0c943c284410db61c1c3b0844f1182114445d83d7118a22cc36386750dae1b7c07e81750c761d442c883490a520f7c15585d1015a16e40d280550236072c31c41a58aca222a02ac8c107ae2314459852907561e443c7811b00aa069427683cc834b1744345868d0dee196c7f081a522e6116c1ea40ad91820f5c46288b30f221e3c27484fb0d161bdc05641c791960c9437081c7115e110441c41c78d96225c4658839233e0cec445826d114106ee46582d1111506d60ee8fd5144e15ca033d27700ce0e9a0c7c23d0f59053e82481c68143001c0fe403b814200ec6de408d996e15bc71e406f800e01bc04680470436458c371408d80de176c00386ab22c630ac1b8889f011a07cc0a3814f0c8230120a7c1f3113e412495287e11f91023603780072442227c046812924d60bea046c06f000e40542ed85c080df001c8b18c2b22f601bc094808d0a7a146411088892586085c5cb84b705fa06ec05e408d80de458c003808d0c8207f428c822103e622249618c04821b450c004408d825230ac8bd80470436079c0cc80a3017a02340a78edf0219053e02380a3011a04a4037931d000e41245f68119025f150c4e34129800e4052086c10d0c4a146c3f5410d8ff218c2061c0071726012420691ad137501be0378c2b22f64ca426c82fb0b7615ec2ba84570f5a12dc0b1853481030a44700406f985645ec2d380bd021a06d403786430ed2082c11f87d5042a2e1c222406f821a13641198e930c35016e0618508800f01bc10f931d01a2001c1d281c1059236d46fc805b194e135434886990d2600cc32686610e6e0e7c2e48df080b736d46fc805b1faa329a037c0d1185604a4037822b043e001c98e8db5043a087c98e80d10382001c6f7916305ae0ef41e284031eaa208c0408ed31da2496404685e08103136c1c781910d221a9416b8403078a143c10180811bee2cf408c8bc709e64962094c21f000e03446159163059204bc0948147a2d245fa097c147025e053c10f800709b64c741c780d1038237bc6fc85231b6a064416b869308061cdc2c3817b8b56141a0a7c12f028e001c068931d043e08748b182c9029e04a609481f2829f07041c7814f037e13942918f550a05053e3f3832505920bcc1a181c51f1e26142918a8d130e0fd4443412f828e087c003931d01a2026c09781f3033a3ce417982f702f600e40a7417b843a0d0c7c7821f01a207cc00391630a3e161c7f68345093a00b4510414f956228a44c5888b014e14ac11c816f0c15051e10f800701a204bc0f98d4d043e0344003931d025e07cc15b81191bde0f148738ba71bed04be164812996c2016c388400781a24c7410f8c2b22c6001c017833f025204bc8bf81f316c2053a097c02f0682458c615821f263a0344003812902ca0cfc12a89c7064a04bc0a282ff16aa051c2d38f22828f2e9c30f8515146a470488e83c51b8904be16482f716aa444c13680fd0056382c05c8539115504a61a0806f03e6310c51081bd236d01be0f59028805f00bc10f806f007a03440f9812906760bcc17c8361000e4c7410e83a70cca13dc902812f18560a0451a853b028e1e6425e402f843a0344003806f007a04a417c821f03e60d8401781c1263a0e9c33284f7045648140978e9706aa0dcc16b83830dde1ad41a88264828f43fc7fe846309161dcc54f8523154104a6037803d000e034410f812922c628840f9412980de00f400380d1263a087c10e8325068604a40f941438c32271c5378f9e825330ac04d812905ee4ba46a691b11f1e3ff468d859b0926106c23d8163088904a616484a924363e3c5aa835902ca18644e38f9f0c66438c0a08143240e2c22037c00701a24c7410f821d1856458c0518089011a01bc19d814702f607ac0948a4f1e06310c313855125d104a619d8129138e17943148e051a36497c14a84931386106c7e48d4c82f707cc0a7c2c900b6497a0a3c06f0676028c0468087000e034498e821d028e091479182f71b422dcc24e8d1a828f03440f5800722c62882037c0a301a201bc1a1836105e636845b9406f81a2418c051814700de161c1a18361005901be164805b000e4c7401d80d120c6023404380810382087c10e8325013628ac0c886910d2a1a94359834306aa0d841798b7317fa03ec037814f031e43fa0a7c14f090605ea0a7c1db04b225e44b3814f12ee05244b441db90a220fc42781ff029221020bdc17b04c607fc1a581db08fa346a0ffc5231141076e0918523082a222c11782a082f709640a78523147229a447e86151451053e50e81ff054101be515803b02f602040e0809b04d245bc1a580a7039a053c241806e829f11f40a741cd931e26f44c381cd133901be20a8123023e29fc3f7891f0c9601bc8a0418f949e063c31586270ab20fcc1f58492831f138c3d6414f886a2cc40a741478146023410f8007263a497a097c02d0b0d001e068931d043e08748b1832517260124097836106c60d0419d82f305f22dcc6d08007028a051c1d281f2828f459c0df8c05095e076c80c400785f2) (ReplayFast.packedGroup 6 0x15ec2ba810d0c7e181c192825b022221c405386e7021a18fc09e847d0c0e0c942be825b13620f243b3413d849609042be93290aea15ec088820104b621c409e88a515da05bc053817101923fec3338123024a1bfc5678af920e2123448941718afa4ca409e88a5013e092a09ec24b048215f499485750af60444100825b10e205c484586df0dae1a04356824f116208dc0fd80f3001204f48348189023a4a2444d424f849609042be85750af6096c99481110402422c3f286de849709042be93290aea15ec088820104b621244d289b102ee18f41ae87670dbe1c141e19070848315f412d81812652090442489a513622ae417088d884830c942be93290aea15ec088820104b606041998aed114a1d3c0ed8af8830315f49948983110606041928a9304b6437c3a78a9d03b74adc11c412ba48218c4095820f0f6506062be89832652220c04f837e821b15f499485db0bb204344c1888314f62a1c12d90df0c7a060436f86811fe20ca40919134821b176c2fa857d265203cc08681db00110436079810c83b70c9c4cc41bf864e0ccc46a41b9864e0ccc17088d48303260c3c08a7a812715fc2bb84c50a160b9482e857d0b56082c107828304821e740498181037e017c1ec858f03b506062d5857d0afe15dc82e82e5098a142c105820f050609043ce809303e207dc10d913a812701740dc81d101263b647778ce31d5e3ba47718181099213a41ba832b04de0a9a120c57f0aee1314172857d043a08647f18804847305bc3c440f1880603c2101c61d040506ae00f81aa846700347514145828a0042117c18b1815085e1988814842b06a427c4107820e205a01ac0350bdd080e313854e83ff013c6d5418d8b4e06320edcef7078635920e5c22303b608320c9c87121522bb20b6c5231259059e4e386190ac63e7a0b1d311050905762e2900902cd054621682970861042e1cc87c281773d3c6c540a590fa202c17082cf111901d62cd80790f6e057492984790e29006e7398d73226e00dc1e386910d321a4c784864d0cc21cdc1cf83a51e26172467940118176004400d89c100ea006c12c80f880eb006c00888548037004400680a5067614ec03a8251104e006c227888480eb0044052800d0a7623bc227807514450296008824e80eb0cec8fe8301021500be2f480f30b0e074c45c401ba4223f8a008c011064a13041a0833b1646006c017883d04a62132017c00d10f218cc2b1802f04a622742e78123106a438c82c88c3089e096c1eb88bc805f21b42e78123104a18cc2b190e320b221d4227887107ae21ca00dc00d10f218cc12f825118e205bc521877d04b623e4871844f14c60f5c5304011805e003415a832509820d0419d8b23138a1a7c0b6920b0035003600884c11fc600442608869001a01d416482f5032602942ad8151064a0d0419d8b23225227120a8c0110177405426040a58022130405d901500221304079801701de3ccc006869f05ea064c07e82c900ea05b4434836106760f944e280a504da1d8c091859510bd02ee00884c1001a1a7c17a819300ea21a405d834106762c8c3a689c4817700442608869001a01d42da800916460cb439989c480eb0044260800d005f03e44a8825910750046008802f03fe01d405d81170e96382426f83a702a21944491834308b2058c5cb852f022214d40ae876e82c715242f184c482a3081c7048150822f16ec3c681bd0af604441128b970bf2082410585d909a102ee01780bb243e476c08b863f1d323a6c10582191039045e8ed921f017601d400881ff0e960d0c10c909d048e057c0bf90b2817701d411282070022487c680805d02a101d600881ff00ea0c94263853d04364b1490f91db1a02091c7d7831a80eb07fc00380750a7a0044110805d038d01d60088075005e07fc0038e7f097610cc05d821b008e30ac7d840bb9d96144c57b407581a207fc02e802f074e01d405d84f70de20b9407940bb802207fc02e807520fe131c2dd802f074e005c4dd87c90176376c07b92cc8177091c103861f038d01d601783a70022476c03a82710c7e02ec12340d1802e4a52008c1ff05ea191c861805d005e0e9c7d3807300ea16ec08b80d10c622dc4125824706d632242f381630432087480e910517c20042068c1ff00ba00bc17a8ddb01e60e9c7d389bb202a3b540688746822f017401783a703fe0bd47d389bb001a03e408b8ddb1b2a03cc00985391daa028c36a4117805e01741d381ff0c8e0bd47d380750b7601cc861863116e240041258c890bce2f3c0ac8cba80eb16fc90f91db0b3601d205dc20702a100be0ff811705ea066c2ce80bb0976498c3a5802f081902ee05d81ff022e2c340cd840301e602da05dc0bb03fe045c17a819b0e96066c09bc007081902ee07c81ff022e0bd476584b503360b2444f84c7038a072c05d8123026e43ec33d86d925a6216c3b181130cfd045e101839f001a085407c8647218607fc0cd82c902f2405499490ff000e112c111843d03b6045c2128ba906164c0422689e112ba217c3b189e8842b13fc87f420385f607fe2e29025040615fc0ff4203850a080c3f180928407080c3238ff302b247bc5bb8e8a8407409402e85c5074e13740ffd1ef0c8a1f8c6278e9b04161eca0a8c1510686071e0dd81c683df0a04141801f21b5076e5fe82410619072e41d826112ad)) (q (ReplayFast.packedGroup 6 0x24692c90cd0ba5007600e80230122043c0b4413d857212f40ee81c919ae0ef466a41338ffa4b2a08bc02b23b5041e2c98a530d8a249207dc7712621020e07d80e70106041c77241118d0a010a083ce851ebe075c29c855d1ebe0e8c7ab84e716ba1cd439f873b0e72010c326869b0e921d1489b91891afe00041ca843708723d6c57485011eba3d8420985eb095633da041c0e701f6020c10d8f5f07463d5c2738ed71dca416c75d87011521020e07d80e707463d5c6bf905b0106416c1d18f571ebe3b9475d84e71522484c3a0873521d619344008f5a81073b5c28780831d763b940e8918e81f70e94073c04301f634140838cc109c24c7484080e6820f062c0f280fb1a0a041c37d8042820f342c0c58d0d0b8a16bc38640fb81f6010c3428d0681f70e0447540e799220f2468440d59afa0f247a940cf80561712057c7af032e0e1c38b407980f202bc066c04b005647a492940af80f2100c0798645000a02bc4e1856925d20332057c40322ee2f3c60d80a520ae13743a583fa814b0a1c2088d3a80f3100c079864500f202bc3f18285189e171429b91ef014a0b2c2cb802b013e407c249856d019e458c61592770f723cea067cd370e8e101c2318d3c815f01e420180f3000a02bc249856d0bca033c5e78b9701aa039c24c8757214a04ca073c74701ce49dc00e929681cf320c28840d5979e458c5f68bb9014249da067c9c30ad20336498844d160d02be03c840301e600ac3c6848d0fee0fe43b9905715020e7c1d2878d0056012c2d5800503e608bc19f919c80f3100c2cd80f30c8a0f74974802b22ee124c2b6810700f20c2496381331f1e001c85290eb17521d1a03cc6450b3600ac2b68fe905f643c47e4923d17521d1c41080072399001654680d500f22a1c440897f150a02a4073809f090a12343a78311064a29dc48180f30f8e0d1c0918d3f000a001c1424079951a039c03c80d4815702a41a740798bb201e4253853a80f3240c1eb8a8880eb00ac067404b86ee00ae015807521fd00ae03a80af027a012c015863f0156181c03c86f9001a04340de81f880f301d4057863f0156181c24f815702aa012c2ba857b0afa0e7c7cd80cd00f2005424c847701f60cfc668822281f718c45cb839103ca00340b0929e815704f40258075005615f42fa87b70aa6193c055404b8afa415c2bd804b1f8611cc03a802b0c7e03ec09e90490c0e40948d68181022e086c12340fb8afa03cc2bd804b1f8611cc0578075005615d407d83930222060207dc59b0b76460c0fb404b8096013c03a802b0df2065c00640af815e47bc03a80af0aea15ec088802b0afa03cc07d81710303043437c41718afa4572086c9c70a2a2d5207dc2f900b902be2be915d015e2e5c2be80f300ea00ac2be87b70aa602aa057c075005615d42be8f49015e00348ae81e1207e1be2057c5750af615f479787b3204a02bc01e81a2815f15f4079807d00ea15d42bd8f2f0b3a14dc01580cd0df203a482e84730446468c021877919e901d603a85ff0afa1ba203ac0af0aea15ec03a8111091a03ec468882718d6242c48281db121103ee2ff9015015e01d431580fb021a20fc4c38981037e2ae2086c02b089a03ec2ba857b00ea02bc08889c7091a18ac2ff857d06520604086888502e221fa0c0c57b0aea18ac2ff857d152a29e40b8d22305b61ec4618831c821b08e418a866715462aa437f8ecd244503ee24680af01cf2a2c542897f062a2202057c5750af601d408885270c5600ac0b881c501ce0ccc196848d03021134086886f1152228c4538899069604941d580af05b6111407d906a821b0ccc2ba80750c5617fc08681fb05b6064c57741fb866615d403a862b0bfe0c540868b0105b6064e2228c3120790606492882d062a24aa073c02b0af615d403a81710c7e15f42ff85f301e604440b281810b3e16ac246872f01ce4aac4db89b312ea1efc3de82db0756390c8fb91f307b612f4264850f1895039e24685750af601d40888165038a18ac0df80e7107a212c423884515324a044b940e78af615d403a811102ca15f407985ff0326268c4b783272026010c4cb81fb05ee039a0dfc2c9189d064e24685ff08fa15d42be8ab9050a26a44b682f7075649248fb899503f6039a0c0c111038218ac79781d105f60abc2508235002646b20b8c5ff202901d62ff85f3172e01d431f836680eb17cc31f85ff00ea15ec09540758be618fc318859b00ea04f42bd87b3172e49042ff802b0afa12348888171172e060436890570c9d0606318859b172e1eec1c881f703fe460a0b8c48d08fa01b49558043059605c467a87a30c4505c605280c70cce19ac38e86dd08be483c535413d8afa03ca03ac57b0be618fc318859b0bfe00ac03a8327066604ac4cd844d037d01d62f9863f0c62166c5cb92410bfe00ac2bd857d025601d44d3410d865a2b4c18a8acc80eb0a14165832d089a246a015c10d0c7e00ac5cb92410afa4ca41cb8284805715f42ba857b04b64ca401588a515da044410089a5027a11f40b886670dfe41c41d48193071a043403a921d09022be20b8d32904722292015c57d265204f423e81c50af615d4086863f0c0e062419281110402096c438862b030218f41ae86d70d5a05c442488b11062410c11b819d03f6127c0aa815725120b1c44d802b111d05c62be813d08fa) (ReplayFast.packedGroup 6 0x5b20cac04100ba07a40cc884282d3017485f804702d202ec80485ab074a01040f48199108606540b384910d9d06560f480410332210c85f806d0e3e10fc0b6c3c7010505a685f83a5008210d4219805d03d206641f88491201216ac7f18166824f003c1a241118ae20742010c0210222401206ec00f1add026e4e180f11562465459d4085891a12440158127091a17fc04b8224806f12343974017a63a03cc2158423085235bc0748017232603bc06e847680373a5c0e881910d223ecc16b81f3249a339c75981692181003e0d1809b02da003c6b980850036351c75a839f088e35b200dc16d1df2006c1d28c8c8037062c0ee80331a5e013421390cf073e1fc490c8d68801f068c04d816d010a13241e181ab006e003c0ee8fd50d221a6434b86930c9a19843a487370b92006c0ca839f1e1a3c4c2d7853f0812141c2918cf680370e7c785400f8786026c00781bd074a0654675400f801e0e941cf8ce8801f06ac0c581a3013605b404284c9001e006a0dec3a519d906ae04d83c3037e06f40d581c909c242040ec41c9873e39a20dfc1951d6a39aa0dece6d09c242046fa41ab8346026c0b68085001e39cc87e89c28347026c212905723f21bec0b680851b6a34bc65383c31faa37cc348839f032a19346f8930f1be905b65f68136810b026c0b6808509c206aa0b6c6fb1bf102166b88e71010a44dc348870901360f8c25e81951e323c7c2048df9236a013421390cf1dc1026e0b681370df637e40b68047026e0e7c37d8df102da04dc37d8db502da04dc1d292cf2462026c0de8f291c1a474497b83c102e64ac4863416d82da068c37d8d2e834705b41cf8d6903460b041d28c8d1df24c2c6a3416d83460f2478d839f037a05b42d783a51d6106f637d8df6834706f437d87d7034506f60de80471a5d06f61e48df6833f096c58d8353157222ea09bc19f008e04da0cfc3a50302062c2e29009033d06060df81811cca39cc2d885c5074a067e0f2870c8303067c2db85c5008e415c1d281810346108428b894b0a4606f460780fb1a5d06061cf85c5008e0e9475a84270a2e20dc46e809f030235ca0cfcef1033e3ad4775839f001e3b9a0cfc047033d06fe73884e1008e35c41e48f1b035742046fc41a382da068c6b68d71001e3ee20d1c3c91e2e3c6c1cf800f1e1d067e6b183c91dd906066b684471ae105b66b983c91e39051619282291a5e491c270804f1bf2270c1e48df7073e499c1f3412f800e4c744e4401b9e3e006c1d2881e81870c3c05940c18182011c27186410c06012405087a50c0a190430185d502a6488c8c140c1808e0284060874f232e175c7f6813c8183001c310931d009203e4320874f232e30ac5c385cb0ee621744ad8a05015627e2059c2af03dd012605980490682087402380c3001a00ac00380c08187017418181e505da0c0c24880c300221e9c8ec82488187058477640b3a63a012423283410166001c06740b380ba011c181851703ca2382044c0470441021e0238c1880a7131c0e3404989221904025874f1566014c00a8049122e405418186d280a71aac023c21f008e051402980870922451430440878332021c10f805300960514023931d16b2405432082b309221a741a2839f029e079c0d880c2810f014c10d8047043e4c7461591630dc6021c80a812e810f014c0a2821b008e1e7c366919a80a7087c98e800900a6011c10f80a30b5a163c109819e80a702cc023821f00a62d6422140538166011c5ac8345008e028c044808722c602cc0a2821b043e4c7480a849d0936163c471827504260c84851878b00a6189c1bd9025174610ca076c16d126102ce02380b30145030e4868dea8167030c05981ab03320e7c0a2821b008e087c98e802301da0c243228181243e11b48ed81a283034054963818081db405407692a103033fac2b640ed88621ae479387ff05fe056c7db8aa70a75030e1cf821f202a02cc0a28403008e4c742128419093a126c61580a322c608b41bc8f2723420bfc1588c1704ea163a059c21f202a051405983a503560664023931d01da030c8e58c2b014600946ed808904264b1c18f82f100ae14e448a82de81db087c80a931d030102ce10f9015016618644e3821f263a16d40b240b3843e086c0d580ed03320514023931d01660fc40f381a90b8a06fa059c21f043606ac0768199028a011c98e80b3011e079c0d481c9086102ce0a2931d0862086c10f8047016507260ff87aa8167126c24e8c2b0146238c05982130576090a0d5c1ab0a7a4c744e141ab8356087c0ed90150391076e80a8eca839308cc2b18c56837b145c80485c5129d06ae29e931d04ae4b120adc4c31bd105160ad81ab09be086c023821f263a028c61581c903b6012c0de81e10b12151c2a481fb0bf2051480a80b303521eaa0fdc607202e163409741e18a7a06aa0edd09904ea40542c741c9843e1f020dec04b218906ae0d5815b808e4c740ad8b59023106ae10d8047043e4c740de81e103921dfc0c0856d0356272c40984fd064107260f0931d043e086c0de804703b606ac07681c90c4e15b4409910883c34c7410f821b037a188402581c903b7405479041c981da091c0f381a9037f243402140ed81da079c51b41bda63a16b40c9c23309762d247654181833e00220b8c2911af505a65e48bd8821f2dc41c4804b2519)))) (q (q (q (ReplayFast.packedGroup 6 0x1840038641009203cc16482ff093e055c04890550c0246e416385db0c2649b4606805a81232fa40c480bd058e206431584dd01d20ecc3a183b701221dd40118b4e80eb043410040618192012405d8061074a415c0fa807521fe0bb2030c07500c202ec024864101f6040c06990ff127d040e32080bb019230dc08540fb817603240c486411fce4a2c48640c980ea1904064804901f6040c082810b9fce2432081c04909ba0e7c87f862d121a0b1207dc04901e601d406480fb0206010a07dc0c9009203cc03a80631fc607e44869057043e1d02064c641224a012432080c9058606243008c27040628bc8958fc901f606bc0d8806324ee415c7b440fba37219040248341181a1eec02d40c9a0aa16842ce80c901f6012426e858881f7012407d8105a19a06dc7fb874081f719047f382ec819316740ce8049035202ec607806102c6071449f88f51b1e029c086852b0ed61abc33680fb019102ee021806181e60126248806100561604836928502d6055c02482c9121a4c4417680fb020e02ec00281050bea06249458fab058606740d4862b11ea440411d8667218d0416942806100560124176890d059241b40ab858109220acc55992730d3902ee030802b250a01240839311015203ec6c78491213e0c9455780ba809341b40aa8061087612440248105021614040878c2b000e2792087c06108761244320906d02aa042c280802b0eb2055c2c080e9021e008c8d985d90e9e0ec40c487d50eca13c440c410f80c212440748743087641b4015928506061d640ac9297221e3c8c06e410b885e4c748c98f14820b0184015928500920c0c32084910eb216041cf8105000e412410a814e820b107c1cf83a5085604141d68c871a7a34e4099800e820b0f24275404980c201242158042809301040308641250a10ec2bc802b0922100c3cb81b70e821764873868f183a1d0c024862f0b52435c0e08f230e55038e61580ee80c3124432086010baa175c30483412372123c1d9906d087609cc0ac89d5074a0e7c1c283871036038c08280230216088c124818b0336079c03081808217086446f8c430f5a0bb42ee4105880203bc21840e398564c743aa40d38c02154c20540bb826a40ac0dc83291201024e0498b0f115a26b42918b13091a190404f80051cba02ec57e848501e634fc0048007008e010c3968be9183502ee4d680931cba2b5c456809f02de02ec1a383d7160a24bc07f81390cf20f840548af28177024c56b81231359024e5878731091a0c42031c02100c60d441d183a501260084031865d1b7a371c6df83bd09ce37048058b6108a9024e0108063074a1af2031c09500822d043e540418086017403680830126070416b806d010600841c0860d0d0a1962010c0211c12018c020809388060a12020c0410042468c05d8e0900c601b40418047078e0e8c40340418042382403184df0082011c1d2854b0b12106c3a0404180820e940108e0900c6024c05d9147234601ec06980472429034e023900501c6409406991ef048e042c0828fe3138d042e8f782471fc60952082c26d1fc6444a071c0311ae9034e40983228177024c03180211c12378c02140938042382403180932196010a049c0211c1219dc0108e0909be416c15f844902ae4334836851e80c7024c03185ab0042137c70491a30cc61c7c05d409380c616ac023802109be38241d280410a9a451c950845d00f6162495a8225121a09e424892e080c7011c01084df1c120104031914700f6024c069853b121a1174112808b026a09e400481b91cb9034e0108e09228e01ec8d1854d008e137c1d28041019e47bc812909901a608940718be70c8a04aa071c3bb04f2038c630923a81a7008470480cf2132468c1d280412196034c5f3923b00460ffa069c21901a6008470487e281a700848d18e0923de091c0679099204a024c2a68047074a33d4803851d09160ed425f409389be303c31a837d0dd5018e0108041228a011c01084df1c12010403d81e900c607b405d890d23de409406786450b8e2dc42c580990126089205dc7cf08924a2c1b684912199026685988130685018e0f480211c12026405d871f00c610fc10c84cc81773e7c012890c813307a40108e090f9e0e8c0108e0923de07a404c8219048e3f8c67a409983d2008470491ef0efe33d4039810b0c8a043a04ac0430b66270a010c1ed0132025401083a500da416c02e90bf0332171405d8025034a243416c805a81773c847aa900904b624fc4388afd024222e204cc099043242fc1b4409984320254010805d217e17147938f21004a1eaa04ac0f30043010404a918d0042025482d90bf0b8a08640ae902701c2041404c898906ca018204cc047074a243490a40958042086404c83a50866011c82d90bf0b8a02540ae853b0176034c5ee810507de01844c4890d012e3a3a069c219217e057404a805d20b640a40f689c6813300841d2804111b6017403d83572475008685f8021074a011c02080d308663f9402e905b033230dc47f809881a70084020918c8043010485f80d30b8a00840ca9193100601841d187d08043034c85f85c5074a416c0b48fe3121a00820b4c105204d034e85f816920b6034a0b6c28f138505a60b490bf008201740f481990b8a023c0f68f9e82d305a44e181ed00da16ac85f8047201202ec0ca89c72202) (ReplayFast.packedGroup 6 0x26ba00ac035001a007401383b5076600542588fc323d500b60068645006a166c5e28027006e166c01a8645178a00740068127093a124c01685c3025e001201bc59b006a19145e28047006d00d605e83d700f200d40494079817a0f5c00e807906a500d605d80c1012a12d449688d7006a2492065c8af006a2bd205ec0bb038a02f400680d3115624b44d58b0300e2032c226825a8197007458888ab0c8a122c65d815915e202a411c86670cd21bfc33d813f15aa423489783a90e860fbc06583d122da3e3c5288527057a0932069c0bd001a071400e80bb01a6148c45789af160e01c407f80c70cce19ac37f844d06a6122c57a88af015241c41d4908d15b20d1c091840e81a7007407640bd803a024c06985230179034e496844f160503261ce906f096e3fdc09e40c188a2096c45282d315d902f615489308157173405540bb81f2007429189f681730a2c002409d9cb2026e32a8008812b025400e8838812b148c41a405b800a0074024809b0b0e03cc02d8095257e270a04ac05b013603cc024801d0b0e0014038809513860bcc2b385631582027c80a8007067634bc30a8ade80b7026c0798049003a161c00289c3013a01c404a82f3000a0074024858701e6270c04e816f013e02e45978b3b164a2b2c242805b01520c541a480fd218e2ce420e86670cd2048c37f867b15d611341e9814116660e34192834c817303c4291825a813b2db4308409ba1fe012400e809d01360254038894d129e097c01a8938813b122c23e8049000a0ce405d80b9056a01c44a3809d0fa502ee002833902de18cc2b1809f12e2085c29190f915c102e6002809b091611f419c87d3009202742918b34813b19e438e85230d922c8204dc48b0092007404d8b39062a2c9204dc48b08fa0bcc00e809b12922b1458f80a9202a0c9419d849702462b9204dc005024a11f4179816f02760c5433e86790d8e007455e8939069203f48cf83e104da029c56d90c314b1025600e806f21fe122c048c08714260c5450040878a4603e2037c049003a161c2fd4035847219bc31c4005812a2a5c04a808704b6024401a800500de43fc4c3847d09162aa436481250e4e1a0c9419134812b148c048c01d012227740438aa1156200d400280490a7601bc87f848b153615ac5564091803a00d4002901506762a0c7f1808715422ac4024853b05e629d42c890ff08fa122c54d836f1559021e00e8087006a001402484030b0e03cc0078f54810f00d40028049003a100c2c380f300b500d604380350c7a01bc130809106aa00743c9923907da40ac16a89d306120cd2043c6df0cda01bc01a8261003a021c4c582391535021e2918035812201bc0bb801d0fb22ac44c38337010e1b7c340866d0e0a1bf404f8489226a027409f848702960474092811f14fe096c55485e5091611e41d48a971ee20f3c1e584d30069021e00e8ab1130e0cdc31b809100de05dc1aa923908820d6c76589c70a76021c5384091803a243c485806f216a2342043c2f70e1d01be0378886810b096429586af0ed6067403fc1f1004207da03bc20700c101d602080e680df007497d405b803a01247f19015064a0cec02d8b4900de03c4445406f803a01240298fe3202a100c19d832500b62d24164825f0bf60bcc4e18561121e262c5418a7501fa02e202dc2c900a6100c07888cb15d6253c4df825f017217ec07e82f31595014e201809a809305e43248ff302520be4006800f05f243fc00681790c9201240298713004d014e24580f280930be487f82f502f2192400e80490e26118c234846b0916194c5cb8b99179e1442024c2f9006f0034013401d80a612748f6801c804f003c25f401d803a033c013800900920da40b18053091a00dc29d8043026a041c1998315161500de024836902c6014c2468043026a041c18a8037000a0ba4495403785c60bbc484402780a60074067848d093a012432085ff00c6009c19f8037012a14ea01bc5ff019e00dc02d921b0326273a02dd057043e1e8c3a340379e4201fc0b64027981e007604880850092007403a874722c6011c0508027018220440379276804f02440298049093a021400e80750e8e011c05083a722c61234320802705fe3c0c07291bd1f9249dc25c8811039e1c6c02d401d81220214029848d093a001c3a3803700ee11ac1da801d0b4e021a048c053093a009c0249057074a02146218f21001d021e01382fe810b02140438089801a003a043c0530096001c024808520ae11bc1cf848d0c82045c01592e90422127438985ab0382021c540875b09aa06443498737179a2822043c25b01b2003a042c053091a19040258007093a1c4c3a3405b8c06172c310825b0e8e30ac5bf879b00b501d60298085006e054c03b405b9306220c54e80ab1525014e02d8aaf00a6190430385d7010e016c024804b0c82060c114405380b61d3c02d864101120da403a804b0092060c048809703fa014c093409180b61824024804b0c82181c2ea858909ba060c559808906d201d41138bd30da5022602d8075009641da03ac05b009601243209015011201d40fe8c428113012c0c1407580b607f40fc40618112089202dc0cd21fe01d403080490c82016c3ac830317d242ec0d881a9056e14cc34e85f509c501d6030804901e6001c02d91a1074a43fc0668c4300ea037202dc0cd21fe)) (q (ReplayFast.packedGroup 6 0x30c048407b80f6062c00181f903e6001404e8fdb0136008e8d880231726004a04ed22d00f7062c00181f9000e01ea00fc9ef055e153426e81890f5246c42c585bd172e007c6ed8f7280f7062c00181f903e60abc1068223061e082c8ce84b31cee03d4831403d89ba0be417980c9235e2f9c212833c8037096c291819e8027000c0c5807b0036005c00981c103a23ffc05b8b3c802701bc00d8013007a000c0c58f0300ee2f9a00dc03d0316031c04d80048027027403d818b007a006c00980908037001404e807b007a006c06f80170a42032c05e401b813a0044002807b007a000c0c5803b1392006c8c8801f2361032e001878700dd02f6001818b149a01ba04ec07b007a062c05e80130316000c0f94013880600142ab82af18ce032404e80df219e004c0a340c9a216012c91f40bd807a062c05e80c781be3f5c11440bd8316000c01d81c100f607cc74b8c3503221a4c16b87371bde1bcc71692cb1c6900f6045803d00f602f4063845d1f5e0242063c0bd007a01ec2a6800301824b1c2aa82cd003e36545cb40c1855e024205ec03d031601ec2a6800303e627bc8ce80bd067612a205ec18b000607cc8d8801f0aae15340be8b9680f701ec05dc003031602960f2806e80f7062c00181f8807b01ec003803c80f7062c01e807b0f6a070492581d50186000c0c581c3194d01ee01e8def1c6a01ec2ab84330ee614e412d407b80f6062c6f781d5000607cc037407b800632ba01ec0051682010a001c07b007a000c0c586aa80f7000c91640639dea3c7a01fc40500562ea2001c3a510ae00fc03d8003007e018c052818b002e28ac6418007000a215c05d8c25017a0a546cc8f8523ae14e427a40bd9af616bc79a40bb800a030414a8d991f0a458476340a5802e00140c5931d01073b741e387f080c700fc42b806300f73cf416b4063807e4c74001800500da01d41468782807f00fc003818b007e000c0318e970192215c22a81910d261cdc03d82d70806020c07c800d02c249647c9408390ae000c01f80c900c6062c22a8e9703221a4c39b807b05ae100c0f580830b56496405240838316115490190c1240101ee0c58e9710ae38d429c80f923be07ac6e84063800a215c05d403f80060014036807501060a341e38e0516c234c2001c80910ae062c00182d7080600fc00383730312032c2c3403f90ae000c5d886930e6e0b5c201803f00c606242c385ab001a01ec05e80c70a0e280c18380eb0f71031e42b82d708060e8c1fe8539140502f65fa92028007031c003800500da01d45a080c7007e215c05e8e350a72141c10e87350e7e3784352869b2312000c10283050949032e5869052807f001442b806d0316032401f90cf08060b5c0658f09053601d4641931d1d6649340d08d668197215c064803f219e100c16b80df22fa2c641828ecf01963f5c6b340cb89aa215c8eb900d1b4503266f783c71a5e2d8408c40c78316088c3a18746818b0e3c6f78f550705020e002806d168a020a05dc18b0175030679a8d7722c23ae205ec5b71c6902ee32f82d7146902ae98e82288153276c111408181020022048c1d100dd021e861809e80df0074054806f091602ac0488eac80df01bc04340a9a1fe021e05e80bb001a02a400a8175003a03e406290890dbe021c06040c5803a274a060c96502c21f9205dc0bb017b007475640bb8152007400a82b501f202ec2868a008177007400a80ab216a03e2055c85301f1025646388931192052444e4049813e00740248649012a02a487c8fe3202a00141798007122a09645f7852312323582054c01d0259027e05490f9013d02a6054801d0b0502a600e80bd015640ac05480bb018a21ea05ec0a9003a148c47e40ab818202f40258355099602aa062cab914b1030605e804b017621ea05ec325003a02a4055852310f502ee29180a8815702a4055852312f102ae054863d04c248e436f866d216a08e452c40a98152007453340a992ea23e443b87f30009027e05d80a9003a02ac04f88fd009223ec7f182f3000a052447840a9817602f4024801d14d221ec0b980ab013e25e47f1800502460bcc51c826d092a02a452c40bd8176148c0248a650c6602ac04f8fe3000a0bcc0a4886b12d205cc871877d089e28cc43883d7146102ee4b580bb148a007452388f3000a438c2278a4108a228fc1eb88708177012400e8a4712d628ec52190b510d902ae0e080ab009202ec532801d25f102ee06080bd0a46007405d40c18b56070400282e7018223e42278a6100ea044418040c18a46007447e801d14ce21ec1698a58817b21dc03888f8817721ec03888fc8157005400e80bb015602f447e90b5119d02f6008801d01760054055809f07da01c436f866d0a46031c4bc40bb803a00540558177013e0044533800f0c6e017447c82eb00e20d7c67386df078e4aca055c8770a46007443d409f803a021c4e6409384fe002203cc04b0c7e0cfc18640379e0e0f1c6b840359e8e07ca016c00f2009005600a8035003a02ec0168467006e01e45898b0b115a02ac57940798a46032a016c47f115626ac5888af116122c3c04f816f0c6602a4364812507561c8439187270eba19ac3818683047203141e8913503be078c30b85ed0b710056006800f002a458c023802d0c8a02ec03c8c0703a101e68b180a101920e9a01bc9ab0a46) (ReplayFast.packedGroup 6 0x6401c80008067193c0038032807304ac046403384461d0c0924019803202ac003802d00320bfc00087d7263a3f24086808c80330064327806100631d0c0014019800e0064016c2230e86039a013ca35078e002a00cc2ff00020e140038019007e3f24111810d025a02040164019800e000400e813d025900060138001001e0bfc1818033004242ec0cb803120f603dc00c80379f92169493b4031806200ce002830305fe003c0008e9701e600e400e8586805b1f140974001803a0004013c051008e00b2000c00508060bfc18182a50002008402390bb032e00cc00b800f0076009c01b85af12fa2aaa013c52d004d00ee6798f1f1d6e0a647844027808e03740138101253100ce0008031808e003c92340018606070417f82a5080602ec02c8017007616bc02b8c830066105c39a873d1f661bb40a681a70062000488684d700c5015e00b803b01760c0c0e08057001e018c3bd8523112900e605d81c1054a00e41cd803b03e616bc20b87350e7a3ecc376814d018a0e846f841478e8636320a1c0c701f604fc319803d0d821afc38286db215249fc5788259114502ce0e380608107020c111409f80ea010402880b30f2a07e4414408d811a027a03bc077013d00d601a809e809308ac02440a9845602a2008c22b002105060c7809e827f08ac0b340af815e027a09ec22b0285000e001925e8277000c344413980061af2012c025013d04de1158254826b08ac1ac4131901e027a097c599013d00a6014809e825b1d2c04f412b84563c82093c22b0de9049600186708247293c04f412180060d4208fc9cb013d04764dd809e823308ac3af4117845604c2088c22b02c9043e1158cf4816302c404f410d84563c8a085c22b1ef104161f8809e811f023c04f4103845613ba07fc22b220103ee115861881f3417c04f40f5a126027a076c27d013d03ae421809e81d3000c6e140e78006352a072ced5013d01ce039809e81bf08ac41040d78456444a069c22b0401032e11592e6819308ac5aa40c784563e7a061d205013d03063bc809e817f091404f40bd848e027a05ac22b016902ee0018e708167000c74440a5835a027a04ec531013d020e11e809e8103082c04f407b8412027a034c23f013d018e0018e6680b3000c6da4057800632fa028c0031cc90136001829e807b000c151403b800639ca019c0031cad00c60018e68804706a404f401389e6313a005cd2b0007002c03780050062004c001818b03aa075c01180171e7d00c601880130006062c0028023002e1fa40ee80328063002c0374023804607540eb809c8047000c75f401f84563532005c003031607e4002800b0046004c0c58f7d00ae005c00f4023800e008c0188017001600140e0818b1456000c5da81910d321bb40098f3f007644f41e38dae8077004c79a82951f0900c601180070016480c71a4023800e008c00b84ff000a002c0c580131d4e00140188295079236ba018c013006235e2019c01300c5008e003800b09aa02746fc8d41017e2d1c1f1400b8382002c01e818b00d208a2005c023001600ec00b800706aa133c00281c10006062c5da803300a100ee00381c10316000c005803b00460d54267924700670e9c332822b0a7245ba005c0230316000c7a681f30016001c1b0804d0a5a2e240c5833b04460f948c980588017008c1b180050176001c01184dd0316000c00581f3001e1db43d0807a804707040118033007b48b498e80050026000c0c582350462020401e803b17621a4c16b85390e6e100c0da85070bd216ac2c34033804600cc034c18b081900ce011818b00063e740f94023800e00cc0028023002e014400183a7031607cc04691671a86034405940518026062c0414033800e062c00181f30046001492383a709ee01a402880bb044600cc10582091b26128c001818b00a2004c0748fa90772183c50f40338316000c1d381f322ce350c15b8b551f3e1db41c98587089e4b9c7e4841b0eed008e00380230fae005c0c5800303e6133c00281c1002600cc14a80a519e6327c2f88d250e4a14e406b86910d26088c04686b70e6e0f0c6918c2d060a09dc152916716ba331a052c023099e001401982950ade1f5c00b818b0446023427f80a481673f2479140a58a0a0e7c6cf83c31f0d00ce01980130006323a046c01d0e9500ce0e08023002e00cc7ea86930e6e004c6bd85af17e900ce7ea86930e6e1a6433086910c9a00cc00984cf0b921fb2011c007000a02ec0c5800303e6088c0118f03035a08fc0c382fe80470704001818b1f2a462434987370d221adc00280bb007e07cc26780b3011a329c64380a50a720f0c2a280d7196630b41828277054a459c5ae8022811b0704001818b1f2a46243498737000a02ec05e839f011a14e40bd8c52811b133c2b780031a720f2404640bd8006062c1cf8b3c8167004c05940bb800e004c4e18295016700c469840a5800632d204ec003197101ee5b88584807b004c00184ad052232a2011c0031961007e009829d02e1004e00f80030316029400f807b002600f404d8023026d026e00890c30166024201ec09d003f01ec0098003031607e40f98f4d000a007c05e80bb1fb6026a00fc01f007902f60c5800303f207cc7ce807b0316000c0fc8f4d03e602ee1b183610676090a011c0bb0046024203dc07b0176030417d409d8316))) (q (q (ReplayFast.packedGroup 6 0xc0108007074e004c0f38199032e04740398029002a0b743a980c2802b000421987530209004e0018021000e0e9c03781d10026147c26f8184802700040018021000e01bc0e8800506020abc043840319fe003c009829303760cbc53685af1af5004e00180210002001c03781d106020e9c023821906c6445486a80b10e8d003e0238f7b02b637bc697838304321b9435291d51bb1001e00e8001202a001c00080030336001419d800f00170c940e0804905f20bcc87f847d00160964056805480170be417982c9039a025402d867e800f000480a800323420e141c381310002021c0cd82f905e6001416483250432023c082826b0f52054423e800f009a1b0406c8681039a1f4c04a4003800604a40004003805a000409480050002003c0038003084a43fa003c22906c60d8419d81cb05e6026a001c7e7074a002a000c00301e6000c02280e30002000c00385c50852006400980210029004e00c8776800f000c0798003263a00040038003002e0064002801b002600840114013802e4ae417b82c9008a088c00980c901ae03f40e280ef1e66032c00f806d023619cc361929b026e083c3ed401f803e07ca009c0172572004a00dc0030032000400381c10806006c010801700470e9c32292e90e52400a00dc063078e420a009c223025a02043fa40078006005c3fb40038002000c01b8025001a001c02381f900be04640018001004a00340038047013e00dc011812114e1001e00080250006001c02187e3021d001e0018001002600ac00391770036137c3d98c4e80370004012800d000600dc01180130056001c8bb8019013e088c3a38777072e01ec8e980e8800f00040018019006e41cc08c8001004a00340018007008e07e403e91ef0246028a003c003003200040038013000215dc0018c15004a003401b8019013e088c0a0810f036241743a340138002000c2e24007804200dc1d390730025000e00c8001000e006c00680030042011c0f380270b7a00ac8bb928d074e2dc406f811d01ca1d1a013c0010036003400181e7000e00140068197033200c410c8032800700d400080270b7616f400c86a10005009e00380190272048412d401b800e006400080590042011c00d85bd00562f3c94683a70a962dc438c81e704e1006e00c82c9000e3d5400e801a800f000400c8025001a001c02381e70332065c013802b0072018413f814680730004013802b0b7616f40038021004a00340f38047043203e400c83a70e8e0d0c0818fe91789009e00380010032008402383a70e8e249c322927908a5001e0008025001a00640028027006a001c03082e5014240c201ac0190059009e00682f708663e040038fe5004d009602c8047248e00660008019022a006407980010032109c066800f070a100c00b921f0fae0e7c0128c21006a495490f8045011609fc2af8ebd098a04d40394035808a14b48c690b2804b4c7411482231aa2025c04681350275006600c8001019e171426e8025006a0004007800d004a018400c85c509ba001406780370aee050407d85b5022100d691f90570171009600080190b8a137406780250b16165c62740258002003c00c85c5007e033c2128d51004a08642e284dd006e47bc8128c4f0fc61ecc18b851a804b00047b4800c80330064012800f2342013c27080010067012c0494031a3b602f406981d30071009600c9057004a109400c803f000200ac10c91a101f2003c010839f026a38f47288cb70266392a012c001000a022417b80190432468407c800f01ae0c9402782c9073e009413587df009a032c98286ba804b487c00e8021216601ac04c40198c9e0e940128019000e00042de802b09ba162c5b88bcf011207cc17b810b006900961d2800704460e1c000808903e600642de802b007e0b942bb8425014a06cc23a81170625006600091db000e001404482f7001e002c03c8686801747048a0800b19fa0e7c8e14015874e203400940018002005400c80ff000900660008015059200dc0ce80190042363c29593110ed61abc382800f074e0e3485481068033000400a82c9006e067417681f9017601b42db93111b1e029c2958085077e0e94336892f00c60f1c7b8401580020b2401b800505da008c79240018002006403a809f008e00c40228037033a005406480c702560434002811307ae007409f802500c2025c90984270bb90096192803d0d761b0c15680d72326063200ac03101e600640208075000200140128077002a006401b802500c201a403b8031013e011c0208199015e050406d91cf003a460c2c7842701a900960008019013e00dc023807500660094037819b03c64b5201bc07f012100ce0188045231a006404f82190a5a01040198199014a177c00e83428067066c83e40318032010a00ac06f002a12d4059825d00e20c9c44e40198062006485d82ff000200ec0288033004203443fd880d006d01460308303033242ec17f80810f8a1fea01dc031002e0c0c00c8197033242ec01082ff0002086407a8033074e464c045880d02123262019c7d71f920432018c031000a000401981110b6a00e600e80fa80670c0c00c811f003a15b2018c005060600640cb90bb05fe066410c80ed064a00840008031074e0e34088801d028500c617f810d1f92007401f813c80330064079803900c200cc0184039800e) (ReplayFast.packedGroup 3 0x65c08e80bf017a03040af809d07160fdc033400d801a161c037800b04be270c983802f1195003e73c80f100a90026000800300120be480a83410b0e0484005c05304b50026003806f00ba02da003c01d000e000400182f900b2079c02380210b0e05146978009194e37e46e5821923161c2c6ec400780020164010819b000e00541d340078002000c0028059000e0d04321806f060201840c181d1055e0adc03485f902b5001e001800500b2066c2c3922913862cdc0e8817f1eaa003a001c01d0002405400080030042001c1d380150026049c0e8806f000a011c19d800b248d005617c82f500de15040e840138002)) (q (ReplayFast.packedGroup 2 0x464c406800106760d841f2931d0152020a003c003008a000403780ef03a2038403290ff09fe460a002cfe30001000e0008fe30002000c0028007202a004417c82f306760d04007858704b2002a003c00300b2011c69783c720ae37ba002c001202a00240108005000e0004001821906820d8400681e70332) (q (ReplayFast.packedGroup 1 0xe94111809701cd00160028001202a001c00481f30332000c02280012326203400b836104320f9405a80ea8013000417981e7001202ac00140098006) (ReplayFast.packedGroup 0 0x3000a03cc8c980030042000487f90a10916)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28064 : (runProg 6 (evenMask 217) (s28064,get4 s28064 0) p28064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h10 h38 h44 h54 h76 h78 h86 h88 h90 h100 h102 h104 h108 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4640 u103 103) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1045 u22 22),(R Z5291 u103 103),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2135,Z6310,Z2135,Z2135⟩,⟨(R Z3224 u118 118),(R Z7097 u10 10),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z194,(R (R Z4815 u72 72) u90 90),Z194,Z194⟩,⟨(R Z1282 u90 90),(R Z5530 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2357 38),Z6699,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3456,Z7226,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4967 u76 76) u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5738,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2669,Z6817,Z2669,Z2669⟩,⟨Z3682,(R Z7523 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5107 u78 78) u90 90) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z6071,Z1712,Z1712⟩,⟨Z3008,Z6973,Z3008,Z3008⟩,⟨(R Z3992 u72 72),Z7758,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4733 u72 72) u76 76) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z5424 u90 90),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2171,Z6402,Z2171,Z2171⟩,⟨(R u127 Z3250 127),(R Z7119 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4848 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1311 u10 10),(R Z5571 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u49 Z2509 49),(R Z6731 u10 10),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,Z7268,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z620 15),(R Z5000 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1497,(R (R Z5835 u103 103) u120 120),Z1497,Z1497⟩,⟨(R u54 (R u38 Z2761 38) 54),Z6855,(R u54 (R u38 Z2761 38) 54),(R u54 (R u38 Z2761 38) 54)⟩,⟨Z3737,Z7567,Z3737,Z3737⟩⟩,⟨⟨Z935,(R Z5137 u78 78),Z935,Z935⟩,⟨(R u100 Z1848 100),(R Z6119 u10 10),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z3057 127),Z7010,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4755 u72 72) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1171,Z5449,Z1171,Z1171⟩,⟨(R (R Z2236 u108 108) u111 111),Z6495,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7144 u10 10),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z370,(R Z4893 u72 72),Z370,Z370⟩,⟨Z1389,Z5637,Z1389,Z1389⟩,⟨(R u113 Z2537 113),Z6752,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3569,Z7353,Z3569,Z3569⟩⟩,⟨⟨(R Z696 u10 10),(R Z5041 u76 76),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u86 Z1541 86),(R Z5958 u10 10),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2921 49),(R (R Z6898 u10 10) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3810,Z7604,Z3810,Z3810⟩⟩,⟨⟨Z970,(R Z5208 u90 90),Z970,Z970⟩,⟨(R u54 (R u38 Z1932 38) 54),(R Z6166 u10 10),(R u54 (R u38 Z1932 38) 54),(R u54 (R u38 Z1932 38) 54)⟩,⟨(R Z3119 u116 116),(R Z7045 u10 10),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4180 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4779 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,(R Z5496 u120 120),Z1202,Z1202⟩,⟨Z2319,Z6578,Z2319,Z2319⟩,⟨Z3357,Z7194,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4923 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R Z5699 u120 120),Z1406,Z1406⟩,⟨(R u113 Z2577 113),(R Z6793 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3619,(R (R Z7498 u88 88) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5070 u78 78) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1644,Z6026,Z1644,Z1644⟩,⟨Z2977,(R Z6946 u88 88),Z2977,Z2977⟩,⟨Z3864,Z7651,Z3864,Z3864⟩⟩,⟨⟨Z988,Z5241,Z988,Z988⟩,⟨Z2105,(R Z6222 u116 116),Z2105,Z2105⟩,⟨(R u127 Z3164 127),(R Z7072 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1052 86),Z5296,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2139 44),Z6346,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3228 u118 118),(R Z7103 u10 10),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4824 u72 72) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z5536 u90 90),Z1287,Z1287⟩,⟨(R u38 Z2368 38),Z6714,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3463,(R Z7235 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4974 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1469,(R Z5744 u120 120),Z1469,Z1469⟩,⟨(R Z2673 u36 36),Z6825,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3697,(R Z7530 u88 88),Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5113 u78 78) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1754 100),(R Z6090 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z3015 u90 90),(R Z6979 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z4028 u72 72),(R Z7784 u116 116),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4738 u72 72) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5430 u90 90),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2181,Z6411,Z2181,Z2181⟩,⟨(R u127 Z3256 127),(R (R Z7125 u10 10) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4854 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,(R (R Z5578 u90 90) u120 120),Z1362,Z1362⟩,⟨(R u49 Z2515 49),(R Z6735 u10 10),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3524,(R Z7291 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z634 15),(R Z5006 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R Z5844 u120 120),Z1503,Z1503⟩,⟨(R u63 Z2814 63),(R Z6882 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,(R Z7585 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z948,(R Z5143 u78 78),Z948,Z948⟩,⟨Z1871,(R Z6130 u10 10),Z1871,Z1871⟩,⟨Z3068,(R Z7024 u116 116),Z3068,Z3068⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4761 u72 72) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1179 u88 88),(R Z5456 u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2241 u111 111),Z6535,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7151 u10 10),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4902 u72 72) u120 120),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1394,(R Z5651 u120 120),Z1394,Z1394⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6756,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3578,(R Z7367 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z731 15),(R Z5050 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5978,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2943 113),Z6905,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3823,Z7619,Z3823,Z3823⟩⟩,⟨⟨Z974,(R Z5219 u120 120),Z974,Z974⟩,⟨(R u54 (R u38 Z1944 38) 54),Z6182,(R u54 (R u38 Z1944 38) 54),(R u54 (R u38 Z1944 38) 54)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7052 u10 10),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4799 u72 72) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1208 u22 22),Z5508,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2329,(R Z6591 u116 116),Z2329,Z2329⟩,⟨Z3393,(R Z7206 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4934 u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,(R Z5706 u120 120),Z1410,Z1410⟩,⟨(R u49 Z2598 49),(R Z6797 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3635,(R Z7504 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5089 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1655,Z6034,Z1655,Z1655⟩,⟨Z2984,(R Z6950 u88 88),Z2984,Z2984⟩,⟨Z3874,Z7663,Z3874,Z3874⟩⟩,⟨⟨Z999,Z5252,Z999,Z999⟩,⟨Z2110,Z6242,Z2110,Z2110⟩,⟨Z3177,(R (R Z7082 u10 10) u88 88),Z3177,Z3177⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1059 86),(R Z5304 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2147 44),(R Z6363 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3237 63),(R Z7108 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4833 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1293,(R Z5541 u90 90),Z1293,Z1293⟩,⟨(R u112 Z2386 112),Z6719,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩,⟨⟨Z573,(R Z4980 u76 76),Z573,Z573⟩,⟨Z1480,(R Z5751 u120 120),Z1480,Z1480⟩,⟨(R u113 Z2738 113),Z6830,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3706,(R (R Z7536 u88 88) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R Z887 u22 22),(R Z5125 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1787 u36 36),(R Z6103 u10 10),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z3025 63),(R Z6989 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4047 u72 72),(R Z7812 u116 116),(R Z4047 u72 72),(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4744 u72 72) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z5437,Z1135,Z1135⟩,⟨(R Z2185 u108 108),Z6446,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7131 u10 10),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4876 u72 72) u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R (R Z5585 u90 90) u120 120),Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R Z6739 u10 10),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3546,(R Z7309 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z659 79),(R Z5011 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R Z5860 u120 120),Z1510,Z1510⟩,⟨(R u127 Z2850 127),(R Z6888 u10 10),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,Z7591,Z3773,Z3773⟩⟩,⟨⟨Z952,(R (R Z5165 u78 78) u103 103),Z952,Z952⟩,⟨Z1917,(R Z6138 u10 10),Z1917,Z1917⟩,⟨Z3086,(R Z7037 u10 10),Z3086,Z3086⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4767 u72 72) u78 78),Z87,Z87⟩,⟨Z1188,(R Z5461 u120 120),Z1188,Z1188⟩,⟨(R u44 Z2258 44),Z6547,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3322,(R (R Z7167 u10 10) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4907 u76 76) u78 78) u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1398,Z5657,Z1398,Z1398⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z6765 u88 88),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3593,(R Z7403 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z737 15),(R Z5058 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5998,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2953 113),Z6911,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3832,Z7635,Z3832,Z3832⟩⟩,⟨⟨Z980,(R Z5223 u90 90),Z980,Z980⟩,⟨(R Z2001 u40 40),Z6195,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3138 63),(R Z7058 u10 10),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4376 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4806 u72 72),Z158,Z158⟩,⟨Z1248,(R (R Z5518 u90 90) u120 120),Z1248,Z1248⟩,⟨Z2341,(R Z6618 u116 116),Z2341,Z2341⟩,⟨Z3403,(R (R Z7212 u88 88) u116 116),Z3403,Z3403⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4953 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1414,(R (R Z5729 u103 103) u120 120),Z1414,Z1414⟩,⟨(R u113 Z2633 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7511 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z761 15),(R Z5095 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6046 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2990,(R (R Z6956 u88 88) u116 116),Z2990,Z2990⟩,⟨Z3880,Z7701,Z3880,Z3880⟩⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z5263,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2119,Z6255,Z2119,Z2119⟩,⟨Z3200,(R (R Z7086 u10 10) u88 88),Z3200,Z3200⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4700 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1107 86),Z5312,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2167,(R Z6386 u88 88),Z2167,Z2167⟩,⟨(R u63 Z3242 63),(R Z7114 u10 10),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z244,(R Z4838 u72 72),Z244,Z244⟩,⟨Z1301,(R (R Z5564 u90 90) u103 103),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6723,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3495,Z7256,Z3495,Z3495⟩⟩,⟨⟨(R u44 Z585 44),(R Z4990 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1492,(R Z5821 u103 103),Z1492,Z1492⟩,⟨(R u113 Z2745 113),Z6838,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3730,(R (R Z7554 u88 88) u116 116),Z3730,Z3730⟩⟩,⟨⟨(R u86 Z903 86),(R Z5131 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u100 Z1799 100),(R (R Z6114 u10 10) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z3049 127),Z7000,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4750 u72 72) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,Z5442,Z1154,Z1154⟩,⟨(R u44 Z2191 44),Z6455,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3269 63),(R Z7137 u10 10),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z356,(R Z4887 u72 72),Z356,Z356⟩,⟨Z1377,Z5606,Z1377,Z1377⟩,⟨(R u113 Z2531 113),(R (R Z6745 u10 10) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3560,Z7322,Z3560,Z3560⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z5035 u76 76) u103 103),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1519,Z5868,Z1519,Z1519⟩,⟨(R u54 Z2872 54),(R Z6892 u10 10),(R u54 Z2872 54),(R u54 Z2872 54)⟩,⟨Z3795,Z7597,Z3795,Z3795⟩⟩,⟨⟨Z965,(R Z5185 u78 78),Z965,Z965⟩,⟨(R Z1922 u102 102),(R Z6154 u10 10),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3093,(R Z7041 u10 10),Z3093,Z3093⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4772 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,(R Z5487 u103 103),Z1192,Z1192⟩,⟨Z2295,(R Z6559 u116 116),Z2295,Z2295⟩,⟨Z3327,Z7177,Z3327,Z3327⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4914 u76 76) u78 78),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1402,Z5662,Z1402,Z1402⟩,⟨(R u49 Z2550 49),(R Z6776 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3615,(R Z7489 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5065 u78 78) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1627,Z6014,Z1627,Z1627⟩,⟨Z2961,Z6920,Z2961,Z2961⟩,⟨Z3849,Z7644,Z3849,Z3849⟩⟩,⟨⟨Z984,(R (R Z5232 u90 90) u120 120),Z984,Z984⟩,⟨Z2084,Z6210,Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R (R Z7068 u10 10) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4409 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4811 u72 72),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1273,(R (R Z5524 u90 90) u103 103),Z1273,Z1273⟩,⟨(R Z2345 u111 111),(R Z6663 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3451,Z7217,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4963 u76 76) u120 120),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1438,Z5733,Z1438,Z1438⟩,⟨(R Z2645 u116 116),Z6810,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3651,(R Z7516 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5101 u78 78),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6063,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2997,(R Z6968 u116 116),Z2997,Z2997⟩,⟨Z3885,Z7740,Z3885,Z3885⟩⟩,⟨⟨(R (R Z1022 u88 88) u116 116),(R Z5285 u103 103),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2130,Z6291,Z2130,Z2130⟩,⟨Z3215,(R (R (R Z7092 u10 10) u88 88) u116 116),Z3215,Z3215⟩,(R Z4544 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4644 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u22 22),Z5292,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2136,Z6311,Z2136,Z2136⟩,⟨(R Z3225 u118 118),(R Z7098 u10 10),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4819 u72 72) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),(R Z5531 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,(R Z6706 u116 116),Z2358,Z2358⟩,⟨Z3458,Z7227,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4968 u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5740 u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2670 u36 36),Z6818,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3684,(R Z7525 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5108 u78 78) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1736 u36 36),Z6079,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z3012,Z6974,Z3012,Z3012⟩,⟨(R Z4000 u72 72),(R Z7763 u116 116),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4734 u72 72) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5425 u90 90),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2172,Z6406,Z2172,Z2172⟩,⟨(R u127 Z3252 127),(R Z7120 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4851 u72 72) u103 103),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1314 u10 10),(R Z5572 u90 90),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u49 Z2510 49),(R Z6732 u10 10),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3506,(R Z7269 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z621 15),(R Z5001 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R Z5836 u103 103) u120 120),Z1499,Z1499⟩,⟨(R u54 (R u38 Z2767 38) 54),Z6862,(R u54 (R u38 Z2767 38) 54),(R u54 (R u38 Z2767 38) 54)⟩,⟨Z3738,Z7568,Z3738,Z3738⟩⟩,⟨⟨Z938,(R (R Z5140 u78 78) u103 103),Z938,Z938⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6122 u10 10),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z3061 127),Z7012,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4756 u72 72) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1174,(R Z5451 u120 120),Z1174,Z1174⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6522 u116 116),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3294 127),(R Z7146 u10 10),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z374,(R (R Z4895 u72 72) u120 120),Z374,Z374⟩,⟨Z1390,(R Z5644 u120 120),Z1390,Z1390⟩,⟨(R u113 Z2538 113),Z6753,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,Z7354,Z3572,Z3572⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z5044 u76 76) u120 120),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5959 u10 10),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2930 49),(R Z6900 u10 10),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3811,Z7608,Z3811,Z3811⟩⟩,⟨⟨Z971,Z5209,Z971,Z971⟩,⟨(R u54 (R u38 Z1934 38) 54),Z6170,(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨(R Z3120 u108 108),(R Z7047 u10 10),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4781 u72 72) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1203 u22 22),(R Z5500 u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2326,Z6579,Z2326,Z2326⟩,⟨Z3359,(R Z7202 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z446 65),(R Z4924 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5700,Z1407,Z1407⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6794 u88 88),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3620,(R Z7501 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z751 79),(R Z5071 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1645,Z6027,Z1645,Z1645⟩,⟨Z2978,(R Z6947 u88 88),Z2978,Z2978⟩,⟨Z3866,Z7652,Z3866,Z3866⟩⟩,⟨⟨Z989,(R Z5244 u120 120),Z989,Z989⟩,⟨Z2107,Z6230,Z2107,Z2107⟩,⟨(R u127 Z3165 127),(R Z7073 u10 10),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4664 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1053 86),Z5297,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2141,(R Z6350 u88 88),Z2141,Z2141⟩,⟨(R Z3229 u118 118),(R (R Z7104 u10 10) u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4825 u72 72) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1289,(R Z5537 u90 90),Z1289,Z1289⟩,⟨(R u112 Z2375 112),Z6715,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3464,Z7237,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z5745,Z1470,Z1470⟩,⟨Z2700,(R Z6826 u116 116),Z2700,Z2700⟩,⟨Z3699,(R Z7531 u88 88),Z3699,Z3699⟩⟩,⟨⟨Z864,(R (R Z5114 u78 78) u90 90),Z864,Z864⟩,⟨(R Z1763 u102 102),(R Z6091 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z3016 u90 90),Z6981,(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R (R Z4040 u72 72) u120 120),(R Z7791 u116 116),(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4739 u72 72) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨Z2182,Z6414,Z2182,Z2182⟩,⟨(R u127 Z3257 127),(R Z7127 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4856 u72 72) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,(R Z5579 u90 90),Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R Z6736 u10 10),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3525,(R Z7293 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z656 79),(R Z5007 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,(R Z5850 u120 120),Z1504,Z1504⟩,⟨(R u63 Z2815 63),(R Z6884 u10 10),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,Z7587,Z3763,Z3763⟩⟩,⟨⟨Z949,(R (R Z5145 u78 78) u120 120),Z949,Z949⟩,⟨(R u38 Z1873 38),(R Z6131 u10 10),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3071,Z7026,Z3071,Z3071⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4763 u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1180 u88 88),Z5457,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2245 44),Z6538,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3317,(R Z7159 u10 10),Z3317,Z3317⟩⟩,⟨⟨(R Z378 u40 40),(R Z4903 u72 72),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1395,Z5652,Z1395,Z1395⟩,⟨(R u49 Z2543 49),Z6760,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3579,(R Z7374 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5054 u76 76) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5990,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2946 113),Z6907,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3826,(R Z7627 u116 116),Z3826,Z3826⟩⟩,⟨⟨Z976,Z5220,Z976,Z976⟩,⟨(R (R u38 Z1946 38) u40 40),Z6186,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z3124,(R (R Z7054 u10 10) u88 88),Z3124,Z3124⟩,Z4252⟩⟩,⟨⟨⟨Z139,(R Z4800 u72 72),Z139,Z139⟩,⟨Z1235,(R Z5509 u90 90),Z1235,Z1235⟩,⟨Z2330,Z6598,Z2330,Z2330⟩,⟨Z3395,(R Z7207 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z452 65),(R Z4935 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z5707,Z1411,Z1411⟩,⟨(R u49 Z2606 49),(R Z6798 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3637,(R Z7506 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z758,(R Z5090 u78 78),Z758,Z758⟩,⟨(R Z1656 u88 88),Z6035,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2986,(R Z6951 u88 88),Z2986,Z2986⟩,⟨Z3875,Z7666,Z3875,Z3875⟩⟩,⟨⟨Z1004,Z5253,Z1004,Z1004⟩,⟨Z2112,Z6246,Z2112,Z2112⟩,⟨(R u54 Z3194 54),(R (R Z7083 u10 10) u88 88),(R u54 Z3194 54),(R u54 Z3194 54)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4684 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,Z5306,Z1063,Z1063⟩,⟨(R u44 Z2148 44),(R Z6366 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3238 63),(R Z7109 u10 10),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4835 u72 72) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R (R Z5559 u90 90) u103 103),Z1295,Z1295⟩,⟨(R (R Z2399 u78 78) u102 102),Z6720,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3489,Z7249,Z3489,Z3489⟩⟩,⟨⟨(R u44 Z574 44),(R Z4984 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1482,Z5752,Z1482,Z1482⟩,⟨(R u113 Z2739 113),Z6833,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3725,(R Z7538 u88 88),Z3725,Z3725⟩⟩,⟨⟨Z888,(R Z5126 u78 78),Z888,Z888⟩,⟨(R Z1788 u36 36),(R Z6106 u10 10),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3031 63),Z6993,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z4048 u72 72),(R Z7850 u116 116),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4745 u72 72) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,Z5438,Z1141,Z1141⟩,⟨(R Z2186 u108 108),Z6450,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3265 63),(R Z7133 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4882 u72 72) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R Z5586 u90 90),Z1371,Z1371⟩,⟨(R u113 Z2527 113),(R Z6740 u10 10),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3547,(R Z7310 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5029 u76 76) u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,Z5862,Z1512,Z1512⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6889 u10 10),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3774,Z7593,Z3774,Z3774⟩⟩,⟨⟨Z953,(R (R (R Z5169 u78 78) u103 103) u120 120),Z953,Z953⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z6139 u10 10),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u44 Z3087 44),(R Z7038 u10 10),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4769 u72 72),Z88,Z88⟩,⟨Z1189,Z5462,Z1189,Z1189⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6554,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3324,(R Z7169 u10 10),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4908 u76 76) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1399,Z5658,Z1399,Z1399⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6768,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3595,(R Z7407 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5059 u78 78) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5999,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2955 113),Z6913,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3842,Z7639,Z3842,Z3842⟩⟩,⟨⟨Z981,(R Z5224 u90 90),Z981,Z981⟩,⟨(R Z2002 u40 40),Z6198,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3140 63),(R Z7059 u10 10),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4392 u90 90) u103 103)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4807 u72 72),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1259,(R Z5519 u90 90),Z1259,Z1259⟩,⟨(R Z2342 u111 111),(R Z6619 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3432,(R Z7214 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4954 u76 76),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1425,(R Z5730 u103 103),Z1425,Z1425⟩,⟨(R u113 Z2634 113),(R Z6805 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,(R Z7512 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z763 15),(R Z5097 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6054,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2991,(R Z6958 u88 88),Z2991,Z2991⟩,⟨Z3881,Z7719,Z3881,Z3881⟩⟩,⟨⟨(R (R Z1019 u88 88) u116 116),(R Z5265 u120 120),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2121,Z6278,Z2121,Z2121⟩,⟨Z3209,(R (R Z7087 u10 10) u88 88),Z3209,Z3209⟩,(R Z4524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1108 86),(R Z5418 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2168,(R (R Z6390 u88 88) u116 116),Z2168,Z2168⟩,⟨(R u63 Z3247 63),(R (R Z7115 u10 10) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z247,(R Z4842 u72 72),Z247,Z247⟩,⟨Z1303,(R (R Z5565 u90 90) u103 103),Z1303,Z1303⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6725,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3496,Z7257,Z3496,Z3496⟩⟩,⟨⟨(R Z586 u10 10),(R Z4991 u76 76),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1494,(R Z5822 u103 103),Z1494,Z1494⟩,⟨(R Z2750 u118 118),Z6840,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3732,(R (R Z7561 u88 88) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R Z914 u90 90),(R Z5132 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1800 100),(R (R Z6115 u10 10) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z3050 127),Z7001,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4751 u72 72) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,Z5443,Z1155,Z1155⟩,⟨Z2229,Z6458,Z2229,Z2229⟩,⟨(R u63 Z3271 63),(R Z7139 u10 10),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z359,(R Z4888 u72 72),Z359,Z359⟩,⟨Z1381,Z5607,Z1381,Z1381⟩,⟨(R u113 Z2532 113),(R Z6747 u10 10),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3563,Z7333,Z3563,Z3563⟩⟩,⟨⟨(R Z693 u10 10),(R Z5036 u76 76),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u86 Z1528 86),(R Z5872 u120 120),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2884 u40 40),(R Z6893 u10 10),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3797,Z7599,Z3797,Z3797⟩⟩,⟨⟨Z966,(R (R Z5190 u78 78) u120 120),Z966,Z966⟩,⟨(R u38 Z1929 38),(R Z6155 u10 10),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3101,(R Z7042 u10 10),Z3101,Z3101⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4773 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,Z5489,Z1199,Z1199⟩,⟨Z2315,Z6566,Z2315,Z2315⟩,⟨Z3328,Z7178,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4918 u76 76) u78 78) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R Z5686 u103 103),Z1403,Z1403⟩,⟨(R u49 Z2551 49),Z6778,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,(R Z7490 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z745 79),(R Z5066 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,Z6015,Z1629,Z1629⟩,⟨Z2965,Z6923,Z2965,Z2965⟩,⟨Z3854,Z7646,Z3854,Z3854⟩⟩,⟨⟨Z985,(R Z5233 u90 90),Z985,Z985⟩,⟨Z2089,Z6211,Z2089,Z2089⟩,⟨(R u127 Z3154 127),(R Z7069 u10 10),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4812 u72 72),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1274,(R Z5525 u90 90),Z1274,Z1274⟩,⟨(R Z2347 u111 111),Z6670,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3452,Z7218,Z3452,Z3452⟩⟩,⟨⟨Z512,(R Z4964 u76 76),Z512,Z512⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5735 u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2658,Z6812,Z2658,Z2658⟩,⟨Z3668,(R Z7518 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5102 u78 78) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6067,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3002,Z6970,Z3002,Z3002⟩,⟨Z3886,Z7744,Z3886,Z3886⟩⟩,⟨⟨Z1023,(R Z5287 u103 103),Z1023,Z1023⟩,⟨Z2131,(R Z6294 u88 88),Z2131,Z2131⟩,⟨Z3216,(R (R Z7094 u10 10) u88 88),Z3216,Z3216⟩,Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4648 u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1048 u22 22),Z5293,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2137 44),Z6314,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3226,(R Z7099 u10 10),Z3226,Z3226⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4820 u72 72) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1285 u90 90),(R (R Z5534 u90 90) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2366 38),(R Z6707 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3460,Z7228,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4971 u76 76) u90 90) u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R Z2671 u36 36),Z6819,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3686,(R Z7527 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5110 u78 78) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1752 100),Z6087,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z3013 u90 90),Z6976,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z4008 u72 72),(R Z7767 u116 116),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4736 u72 72) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5428 u90 90) u120 120),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2179,Z6409,Z2179,Z2179⟩,⟨(R u127 Z3253 127),(R Z7122 u10 10),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z300,(R Z4852 u72 72),Z300,Z300⟩,⟨Z1341,(R (R Z5574 u90 90) u120 120),Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R Z6733 u10 10),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,Z7282,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5004 u76 76) u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z5837 u103 103),Z1500,Z1500⟩,⟨(R u54 (R Z2775 u22 22) 54),Z6873,(R u54 (R Z2775 u22 22) 54),(R u54 (R Z2775 u22 22) 54)⟩,⟨Z3739,Z7577,Z3739,Z3739⟩⟩,⟨⟨Z940,(R Z5141 u78 78),Z940,Z940⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6123 u10 10),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z3062 127),(R Z7013 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4757 u72 72) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1176 u88 88),Z5452,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6530,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7148 u10 10),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4897 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1392,Z5646,Z1392,Z1392⟩,⟨(R u113 Z2540 113),Z6754,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3574,(R Z7359 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z726 15),(R Z5045 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5962,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2932 49),Z6901,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3813,(R Z7609 u116 116),Z3813,Z3813⟩⟩,⟨⟨Z972,Z5210,Z972,Z972⟩,⟨(R u54 (R u38 Z1941 38) 54),Z6174,(R u54 (R u38 Z1941 38) 54),(R u54 (R u38 Z1941 38) 54)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7049 u10 10),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4782 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1204 u22 22),(R Z5506 u120 120),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2327,Z6587,Z2327,Z2327⟩,⟨Z3378,(R Z7203 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z447 65),(R Z4926 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z5701,Z1408,Z1408⟩,⟨Z2594,(R Z6795 u88 88),Z2594,Z2594⟩,⟨Z3632,(R Z7502 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z752 79),(R Z5072 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),(R Z6030 u10 10),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2980,(R Z6948 u88 88),Z2980,Z2980⟩,⟨Z3868,(R Z7657 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z990,Z5245,Z990,Z990⟩,⟨Z2108,Z6231,Z2108,Z2108⟩,⟨(R u127 Z3166 127),(R (R Z7079 u10 10) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4668,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1057 86),Z5298,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2142,(R Z6354 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3232 63),(R Z7106 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4827 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1290,(R (R Z5539 u90 90) u120 120),Z1290,Z1290⟩,⟨(R u112 Z2377 112),(R Z6717 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3465,(R Z7245 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4977 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5746,Z1471,Z1471⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6828,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3703,(R Z7533 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R Z885 u22 22),(R Z5116 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1765,Z6099,Z1765,Z1765⟩,⟨(R Z3017 u90 90),Z6982,(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R Z4044 u72 72),(R Z7795 u116 116),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4740 u72 72) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1130,Z5432,Z1130,Z1130⟩,⟨(R Z2183 u108 108),Z6426,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3259 127),(R Z7128 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4857 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1366,(R Z5580 u90 90),Z1366,Z1366⟩,⟨(R u49 Z2524 49),(R Z6737 u10 10),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R Z7307 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5009 u76 76) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R Z5851 u120 120),Z1506,Z1506⟩,⟨(R u63 Z2826 63),(R Z6885 u10 10),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,Z7588,Z3765,Z3765⟩⟩,⟨⟨Z950,(R Z5146 u78 78),Z950,Z950⟩,⟨(R u38 Z1875 38),(R Z6134 u10 10),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u44 Z3079 44),(R Z7031 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4765 u72 72) u78 78) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,Z5458,Z1181,Z1181⟩,⟨(R u44 Z2246 44),Z6539,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3318,(R (R Z7160 u10 10) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4904 u76 76) u78 78),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1396,(R Z5655 u103 103),Z1396,Z1396⟩,⟨(R u49 Z2544 49),(R Z6761 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,(R Z7396 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5055 u76 76) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5991,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2947 113),Z6908,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3830,Z7629,Z3830,Z3830⟩⟩,⟨⟨Z977,Z5221,Z977,Z977⟩,⟨(R Z1998 u40 40),Z6190,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3127 63),(R Z7056 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4348⟩⟩,⟨⟨⟨Z141,(R Z4801 u72 72),Z141,Z141⟩,⟨Z1236,(R Z5510 u90 90),Z1236,Z1236⟩,⟨Z2331,Z6599,Z2331,Z2331⟩,⟨Z3397,(R Z7209 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z455,(R Z4936 u76 76),Z455,Z455⟩,⟨Z1412,(R Z5725 u103 103),Z1412,Z1412⟩,⟨(R u49 Z2610 49),(R Z6800 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,(R Z7508 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z759 15),(R Z5091 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),Z6038,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2988,(R Z6953 u88 88),Z2988,Z2988⟩,⟨Z3878,Z7689,Z3878,Z3878⟩⟩,⟨⟨Z1010,(R Z5255 u120 120),Z1010,Z1010⟩,⟨Z2113,Z6250,Z2113,Z2113⟩,⟨(R u54 Z3195 54),(R (R Z7084 u10 10) u88 88),(R u54 Z3195 54),(R u54 Z3195 54)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R Z5310 u120 120),Z1065,Z1065⟩,⟨(R u44 Z2150 44),(R Z6370 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3239 63),(R Z7110 u10 10),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4836 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1297,(R (R Z5560 u90 90) u103 103),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6721,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3491,Z7251,Z3491,Z3491⟩⟩,⟨⟨Z582,(R (R Z4988 u76 76) u120 120),Z582,Z582⟩,⟨Z1483,(R Z5817 u103 103),Z1483,Z1483⟩,⟨(R u113 Z2743 113),Z6835,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3726,(R Z7542 u88 88),Z3726,Z3726⟩⟩,⟨⟨(R Z889 u22 22),(R Z5127 u78 78),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1789 u36 36),(R Z6107 u10 10),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3037 63),Z6997,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R Z5440 u120 120),Z1142,Z1142⟩,⟨(R Z2188 u108 108),Z6451,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3266 63),(R (R Z7134 u10 10) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4883 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1375,Z5601,Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z6742 u10 10),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3551,(R (R Z7317 u88 88) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R Z669 u78 78),(R (R (R Z5033 u76 76) u103 103) u120 120),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1513,(R Z5866 u120 120),Z1513,Z1513⟩,⟨(R u54 Z2860 54),(R Z6890 u10 10),(R u54 Z2860 54),(R u54 Z2860 54)⟩,⟨Z3793,(R Z7594 u116 116),Z3793,Z3793⟩⟩,⟨⟨Z961,(R (R Z5175 u78 78) u120 120),Z961,Z961⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6146 u10 10),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u44 Z3088 44),(R (R Z7039 u10 10) u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R (R Z4160 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4770 u72 72) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,Z5463,Z1190,Z1190⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6555,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3325,(R (R Z7171 u10 10) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4909 u76 76) u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1400,(R Z5660 u120 120),Z1400,Z1400⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6769,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3613,Z7413,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),(R Z5061 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u113 Z2956 113),(R Z6914 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3847,Z7642,Z3847,Z3847⟩⟩,⟨⟨Z982,(R Z5228 u90 90),Z982,Z982⟩,⟨Z2003,Z6202,Z2003,Z2003⟩,⟨(R u127 Z3151 127),(R (R Z7065 u10 10) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4396 u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4808 u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1260,(R Z5520 u90 90),Z1260,Z1260⟩,⟨(R Z2343 u111 111),Z6627,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3434,Z7215,Z3434,Z3434⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4955 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1427,(R Z5731 u103 103),Z1427,Z1427⟩,⟨(R u113 Z2635 113),Z6808,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3647,(R Z7513 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5099 u78 78) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6061,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2992,Z6959,Z2992,Z2992⟩,⟨Z3882,(R Z7727 u116 116),Z3882,Z3882⟩⟩,⟨⟨(R Z1020 u116 116),Z5266,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2122,(R Z6282 u116 116),Z2122,Z2122⟩,⟨Z3210,(R (R Z7089 u10 10) u88 88),Z3210,Z3210⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1110 86),(R Z5419 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2169,(R Z6398 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3248 127),(R Z7117 u10 10),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4846 u72 72) u120 120),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1306,(R Z5567 u90 90),Z1306,Z1306⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6728 u116 116),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3498,(R Z7262 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z4995 u76 76),Z618,Z618⟩,⟨Z1495,(R Z5823 u103 103),Z1495,Z1495⟩,⟨(R u54 Z2755 54),(R Z6845 u116 116),(R u54 Z2755 54),(R u54 Z2755 54)⟩,⟨Z3733,(R Z7563 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z917,(R (R Z5135 u78 78) u120 120),Z917,Z917⟩,⟨(R Z1817 u103 103),(R Z6117 u10 10),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z3051 127),(R Z7006 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4753 u72 72) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z5447,Z1167,Z1167⟩,⟨Z2230,Z6470,Z2230,Z2230⟩,⟨(R u63 Z3273 63),(R Z7141 u10 10),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z364,(R (R Z4891 u72 72) u120 120),Z364,Z364⟩,⟨Z1382,(R Z5631 u103 103),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z6748,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3564,Z7349,Z3564,Z3564⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z5039 u76 76) u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1530,Z5954,Z1530,Z1530⟩,⟨Z2912,(R Z6895 u10 10),Z2912,Z2912⟩,⟨Z3799,Z7601,Z3799,Z3799⟩⟩,⟨⟨Z967,(R (R Z5191 u78 78) u120 120),Z967,Z967⟩,⟨(R u54 (R u38 Z1930 38) 54),(R (R Z6158 u10 10) u116 116),(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,⟨Z3110,(R Z7043 u10 10),Z3110,Z3110⟩,(R (R Z4177 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4777 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,(R Z5491 u120 120),Z1200,Z1200⟩,⟨Z2317,Z6567,Z2317,Z2317⟩,⟨Z3351,Z7180,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4919 u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z5690 u120 120),Z1404,Z1404⟩,⟨(R u113 Z2575 113),(R Z6779 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3617,(R Z7491 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z747 79),(R Z5067 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1630,(R Z6018 u116 116),Z1630,Z1630⟩,⟨Z2968,(R Z6929 u116 116),Z2968,Z2968⟩,⟨Z3860,Z7648,Z3860,Z3860⟩⟩,⟨⟨Z986,(R Z5234 u90 90),Z986,Z986⟩,⟨Z2093,Z6218,Z2093,Z2093⟩,⟨(R u127 Z3162 127),(R Z7070 u10 10),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4424⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4813 u72 72) u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1277,(R Z5527 u90 90),Z1277,Z1277⟩,⟨Z2348,Z6671,Z2348,Z2348⟩,⟨Z3454,Z7219,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z518 15),(R Z4965 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1442 u90 90),Z5736,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2665,Z6814,Z2665,Z2665⟩,⟨Z3677,(R (R Z7519 u88 88) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5103 u78 78) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6069,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3003,Z6971,Z3003,Z3003⟩,⟨(R (R Z3976 u72 72) u76 76),(R Z7745 u116 116),(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨Z1038,(R (R Z5289 u103 103) u120 120),Z1038,Z1038⟩,⟨Z2133,Z6298,Z2133,Z2133⟩,⟨Z3219,(R Z7095 u10 10),Z3219,Z3219⟩,(R Z4624 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1051 86),(R Z5295 u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2138 44),(R Z6338 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3227 u118 118),(R Z7101 u10 10),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1286 u90 90),(R Z5535 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2367,(R Z6713 u10 10),Z2367,Z2367⟩,⟨Z3462,Z7230,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4972 u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z5742,Z1452,Z1452⟩,⟨(R Z2672 u36 36),Z6821,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3688,(R (R Z7528 u88 88) u116 116),Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5112 u78 78) u90 90) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1753 100),(R Z6089 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z3014 u90 90),Z6978,(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨(R Z4024 u72 72),Z7775,(R Z4024 u72 72),(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5429 u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2180,Z6410,Z2180,Z2180⟩,⟨(R u127 Z3254 127),(R Z7124 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4853 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,(R Z5576 u90 90),Z1343,Z1343⟩,⟨(R u49 Z2514 49),(R (R Z6734 u10 10) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3519,(R Z7287 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z630 15),(R Z5005 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1501,(R Z5840 u120 120),Z1501,Z1501⟩,⟨Z2806,(R Z6878 u116 116),Z2806,Z2806⟩,⟨Z3741,Z7584,Z3741,Z3741⟩⟩,⟨⟨Z941,(R Z5142 u78 78),Z941,Z941⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6126 u10 10),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z3063 127),Z7015,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4760 u72 72) u78 78) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1177 u88 88),Z5453,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6534,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3297 127),(R (R Z7149 u10 10) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4901 u72 72) u120 120),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1393,(R Z5650 u120 120),Z1393,Z1393⟩,⟨Z2541,Z6755,Z2541,Z2541⟩,⟨Z3575,Z7361,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z728 15),(R Z5049 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5970,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2940 113),(R Z6903 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3817,Z7611,Z3817,Z3817⟩⟩,⟨⟨Z973,Z5211,Z973,Z973⟩,⟨(R u54 (R u38 Z1943 38) 54),(R Z6178 u88 88),(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7050 u10 10) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4783 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1205 u22 22),(R Z5507 u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2328,(R Z6590 u116 116),Z2328,Z2328⟩,⟨Z3392,(R Z7205 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z449 65),(R Z4932 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,(R Z5705 u120 120),Z1409,Z1409⟩,⟨(R u49 Z2597 49),(R Z6796 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3633,(R Z7503 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5088 u78 78) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),(R Z6031 u10 10),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2981,(R Z6949 u88 88),Z2981,Z2981⟩,⟨Z3873,Z7661,Z3873,Z3873⟩⟩,⟨⟨Z998,Z5247,Z998,Z998⟩,⟨Z2109,(R Z6238 u88 88),Z2109,Z2109⟩,⟨Z3175,(R Z7081 u10 10),Z3175,Z3175⟩,(R Z4460 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1058 86),(R Z5300 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2144,(R Z6362 u88 88),Z2144,Z2144⟩,⟨(R u63 Z3233 63),(R Z7107 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4831 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,(R Z5540 u90 90),Z1292,Z1292⟩,⟨Z2380,Z6718,Z2380,Z2380⟩,⟨Z3467,Z7247,Z3467,Z3467⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4978 u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,(R Z5750 u120 120),Z1478,Z1478⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6829,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3704,(R Z7535 u88 88),Z3704,Z3704⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z5124 u78 78) u120 120),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1786 u36 36),(R Z6102 u10 10),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3018,Z6984,Z3018,Z3018⟩,⟨(R Z4045 u72 72),Z7807,(R Z4045 u72 72),(R Z4045 u72 72)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4743 u72 72) u76 76) u103 103),Z35,Z35⟩,⟨Z1132,Z5436,Z1132,Z1132⟩,⟨(R Z2184 u108 108),(R Z6438 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7129 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4858 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,(R (R Z5584 u90 90) u120 120),Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R Z6738 u10 10),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3542,(R Z7308 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z658 79),(R Z5010 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z5852,Z1507,Z1507⟩,⟨(R u127 Z2847 127),(R (R Z6887 u10 10) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3767,Z7589,Z3767,Z3767⟩⟩,⟨⟨Z951,(R Z5147 u78 78),Z951,Z951⟩,⟨Z1897,(R Z6135 u10 10),Z1897,Z1897⟩,⟨(R u44 Z3085 44),(R Z7035 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4766 u72 72) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,Z5459,Z1187,Z1187⟩,⟨(R u44 Z2252 44),Z6546,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3320,(R Z7162 u10 10),Z3320,Z3320⟩⟩,⟨⟨Z406,(R (R Z4906 u76 76) u78 78),Z406,Z406⟩,⟨Z1397,Z5656,Z1397,Z1397⟩,⟨(R u49 Z2545 49),Z6763,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3591,(R Z7401 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z735 15),(R Z5056 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5994,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2952 113),Z6909,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3831,Z7633,Z3831,Z3831⟩⟩,⟨⟨Z979,(R Z5222 u90 90),Z979,Z979⟩,⟨(R Z1999 u40 40),Z6194,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3128 63),(R Z7057 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4372 u90 90)⟩⟩,⟨⟨⟨Z146,(R Z4802 u72 72),Z146,Z146⟩,⟨Z1239,(R Z5514 u90 90),Z1239,Z1239⟩,⟨Z2340,Z6615,Z2340,Z2340⟩,⟨Z3399,(R Z7211 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4952 u76 76) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1413,(R Z5726 u103 103),Z1413,Z1413⟩,⟨(R u113 Z2632 113),(R Z6802 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,(R (R Z7509 u88 88) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5094 u78 78) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨Z2989,(R Z6955 u88 88),Z2989,Z2989⟩,⟨Z3879,(R Z7694 u116 116),Z3879,Z3879⟩⟩,⟨⟨(R Z1017 u88 88),Z5261,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2116,Z6254,Z2116,Z2116⟩,⟨(R u54 Z3197 54),(R (R Z7085 u10 10) u88 88),(R u54 Z3197 54),(R u54 Z3197 54)⟩,(R Z4503 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,(R Z5311 u120 120),Z1075,Z1075⟩,⟨Z2153,(R Z6378 u88 88),Z2153,Z2153⟩,⟨(R u63 Z3241 63),(R Z7112 u10 10),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4837 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,(R (R (R Z5563 u90 90) u103 103) u120 120),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6722,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3493,(R Z7254 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u44 Z583 44),(R Z4989 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1490,(R (R Z5820 u103 103) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2744 113),(R Z6836 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3729,(R Z7553 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u86 Z902 86),(R (R Z5130 u78 78) u103 103),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1791,(R Z6110 u10 10),Z1791,Z1791⟩,⟨(R u127 Z3045 127),(R Z6998 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4749 u72 72) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1153,Z5441,Z1153,Z1153⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨(R u63 Z3268 63),(R Z7136 u10 10),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z354,(R (R Z4886 u72 72) u120 120),Z354,Z354⟩,⟨Z1376,(R Z5605 u120 120),Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R Z6744 u10 10),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,(R Z7319 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z681,(R (R Z5034 u76 76) u103 103),Z681,Z681⟩,⟨Z1516,(R Z5867 u120 120),Z1516,Z1516⟩,⟨Z2866,(R Z6891 u10 10),Z2866,Z2866⟩,⟨Z3794,Z7596,Z3794,Z3794⟩⟩,⟨⟨Z964,(R (R Z5184 u78 78) u120 120),Z964,Z964⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6147 u10 10),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u44 Z3091 44),(R Z7040 u10 10),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4771 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1191,(R Z5481 u103 103),Z1191,Z1191⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z6558 u116 116),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3326,(R Z7174 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4910 u76 76) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5661,Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z6771,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,Z7424,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z743 79),(R Z5062 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1617,Z6007,Z1617,Z1617⟩,⟨(R u113 Z2958 113),(R Z6918 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3848,Z7643,Z3848,Z3848⟩⟩,⟨⟨Z983,(R Z5229 u90 90),Z983,Z983⟩,⟨Z2083,Z6203,Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R Z7067 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4810 u72 72) u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1261,(R Z5521 u90 90),Z1261,Z1261⟩,⟨(R Z2344 u111 111),(R Z6662 u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3437,Z7216,Z3437,Z3437⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4959 u76 76),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1429,Z5732,Z1429,Z1429⟩,⟨(R u113 Z2636 113),Z6809,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3649,(R Z7514 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z766 15),(R Z5100 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2994,Z6961,Z2994,Z2994⟩,⟨Z3883,(R Z7731 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5267,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2125,Z6290,Z2125,Z2125⟩,⟨Z3213,(R (R Z7091 u10 10) u88 88),Z3213,Z3213⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1119 86),(R Z5420 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2170,(R Z6399 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3249 127),(R Z7118 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4847 u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1309 u10 10),(R (R Z5569 u90 90) u120 120),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6730,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4999 u76 76) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1496,(R Z5831 u103 103),Z1496,Z1496⟩,⟨(R u54 (R u38 Z2756 38) 54),(R Z6853 u116 116),(R u54 (R u38 Z2756 38) 54),(R u54 (R u38 Z2756 38) 54)⟩,⟨Z3735,(R (R Z7565 u88 88) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z934,(R Z5136 u78 78),Z934,Z934⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6118 u10 10),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z3056 127),Z7008,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4754 u72 72) u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,Z5448,Z1168,Z1168⟩,⟨Z2235,Z6494,Z2235,Z2235⟩,⟨(R u127 Z3291 127),(R (R Z7142 u10 10) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z365,(R Z4892 u72 72),Z365,Z365⟩,⟨Z1388,(R Z5635 u120 120),Z1388,Z1388⟩,⟨(R u113 Z2535 113),(R Z6750 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3566,(R Z7350 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z695,(R Z5040 u76 76),Z695,Z695⟩,⟨(R u86 Z1535 86),Z5955,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2920 49),(R Z6897 u10 10),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3800,(R Z7602 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z969,(R Z5192 u78 78),Z969,Z969⟩,⟨(R u38 Z1931 38),(R (R Z6159 u10 10) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7044 u10 10),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4179 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4778 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5493,Z1201,Z1201⟩,⟨Z2318,Z6571,Z2318,Z2318⟩,⟨Z3352,(R Z7185 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z440 65),(R Z4922 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,Z5692,Z1405,Z1405⟩,⟨(R u113 Z2576 113),(R Z6790 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3618,(R Z7492 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z748 79),(R Z5068 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1631,(R Z6019 u116 116),Z1631,Z1631⟩,⟨Z2975,(R Z6943 u116 116),Z2975,Z2975⟩,⟨Z3861,(R Z7649 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z987,Z5236,Z987,Z987⟩,⟨Z2104,Z6219,Z2104,Z2104⟩,⟨(R u127 Z3163 127),(R Z7071 u10 10),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4814 u72 72) u90 90),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1280,(R (R Z5529 u90 90) u120 120),Z1280,Z1280⟩,⟨(R u38 Z2356 38),(R Z6691 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3455,Z7223,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4966 u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5737,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2668 u36 36),(R Z6815 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3680,(R Z7521 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5104 u78 78) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6070,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3005,Z6972,Z3005,Z3005⟩,⟨(R (R Z3980 u72 72) u78 78),Z7747,(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5290 u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2134,Z6302,Z2134,Z2134⟩,⟨Z3222,(R Z7096 u10 10),Z3222,Z3222⟩,(R Z4628 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28064 ok28064)
