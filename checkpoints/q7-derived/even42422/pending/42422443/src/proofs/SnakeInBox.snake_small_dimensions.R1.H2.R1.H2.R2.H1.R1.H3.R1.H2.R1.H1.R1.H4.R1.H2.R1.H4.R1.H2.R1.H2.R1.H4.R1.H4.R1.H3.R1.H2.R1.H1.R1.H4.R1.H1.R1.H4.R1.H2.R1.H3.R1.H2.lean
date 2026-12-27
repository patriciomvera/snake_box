import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s31483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398833688) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 1004413777510744084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 9002956945263654748180) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624254603) (lf 13086851124) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 1116985074618302504) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 1004423676739420234) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 1098969576328691750) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013756563) (lf 1117012567442522202) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852630117) (lf 12348882952) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 129754720993384) (lf 3309863) (lf 3309863))) (node (node (lf 14698111115) (lf 1080943082922999824) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1117010363385823308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399416036) (lf 1062926485121695756) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178857))) (node (node (node (lf 1204359) (lf 107212853313564) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 47834326425623) (lf 1099000915631702052) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 765702103586127908) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720907) (lf 107214598209590) (lf 86321394720907) (lf 86321394720907)) (node (lf 15973302438) (lf 9298275998224501112872) (lf 15973302438) (lf 15973302438)) (node (lf 139103053766813) (lf 738667307118723080) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 990885382684459050) (lf 2023647) (lf 2023647))) (node (node (lf 83418980840616371656237060) (lf 6198808649475800924176) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 136351858475160) (lf 1080966172666970164) (lf 136351858475160) (lf 136351858475160)) (node (lf 7986798631) (lf 120953259130888) (lf 7986798631) (lf 7986798631)) (node (lf 3178813) (lf 1062970465587003460) (lf 3178813) (lf 3178813))) (node (node (lf 121506572181645) (lf 756688305382555672) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 1117010363385823316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958123) (lf 6272631656766815633428) (lf 1958123) (lf 1958123)) (lf 3309941))) (node (node (node (lf 4630618117) (lf 927833893154439208) (lf 4630618117) (lf 4630618117)) (node (lf 12349415590) (lf 9298167905236374257692) (lf 12349415590) (lf 12349415590)) (node (lf 51133398278219) (lf 1099000916034355242) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 945846087204765732) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301723143) (lf 113262784528460) (lf 5301723143) (lf 5301723143)) (node (lf 32439150206995) (lf 7896026213243641315372) (lf 32439150206995) (lf 32439150206995)) (node (lf 1843297) (lf 1062930883167813640) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8707773027779420438578) (lf 3178761) (lf 3178761))) (node (node (lf 10268893319) (lf 8264898028930557345808) (lf 10268893319) (lf 10268893319)) (node (lf 483381) (lf 1135026961187029044) (lf 483381) (lf 483381)) (node (lf 7315742795) (lf 738667309400621068) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 8707854105766852788298) (lf 3359055) (lf 3359055))) (node (node (lf 1269903) (lf 1008889885857579032) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339946054) (lf 122605478772744) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 828760197903564820) (lf 7852679219) (lf 7852679219)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 819749694678155308) (lf 11208417415) (lf 11208417415)) (node (lf 3020251173) (lf 92364614303784) (lf 3020251173) (lf 3020251173)) (node (lf 138003407790235) (lf 129757338861676) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615733) (lf 1062939679261524004) (lf 8389615733) (lf 8389615733))) (node (node (lf 10805715085) (lf 1080977173353726030) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 981879282807177260) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990885) (lf 990883183660941320) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 111063023042630) (lf 3490073) (lf 3490073))) (node (node (lf 12416393367) (lf 79169937899536) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 8855401027962940342330) (lf 1597507) (lf 1597507)) (node (lf 68727060930637) (lf 8707628891700623392780) (lf 68727060930637) (lf 68727060930637)) (lf 3440987)) (node (node (lf 1368227) (lf 8855446045267516456984) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 1004400582834143244) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 909808493555908628) (lf 68727597867093) (lf 68727597867093)) (lf 107212048072720)))) (node (node (node (node (lf 90119) (lf 963859940656201752) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 85767007666204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995624981) (lf 1062972117538930708) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1062930883168501780) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 117660831105076) (lf 13624369291) (lf 13624369291)) (node (lf 130303739125901) (lf 963862685006069800) (lf 130303739125901) (lf 130303739125901)) (node (lf 68725987057741) (lf 1062972121162809418) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 9002956955159259398182) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 1135030264486920288) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 8855446056262632734764) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564517) (lf 115454224400392) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 120952453644356) (lf 3309867) (lf 3309867))) (node (node (lf 51129237069845) (lf 8855446040869469945872) (lf 51129237069845) (lf 51129237069845)) (node (lf 43435877294091) (lf 1135026961187029068) (lf 43435877294091) (lf 43435877294091)) (node (lf 1135037413930598572) (lf 909804097522712588) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178861))) (node (node (node (lf 1335435) (lf 981891931620196380) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 981870486714155036) (lf 2751782921) (lf 2751782921)) (node (lf 16577650899) (lf 122606687125542) (lf 16577650899) (lf 16577650899)) (node (lf 206716307161192) (lf 801730898189238308) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 95117487743109) (lf 1080971125167358006) (lf 95117487743109) (lf 95117487743109)) (node (lf 368681) (lf 927836086473228332) (lf 368681) (lf 368681)) (node (lf 1135030266232520860) (lf 76970377445384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 1062942977796407338) (lf 17249050865) (lf 17249050865))) (node (node (lf 702645114753925252) (lf 702640711807500304) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959840811) (lf 119852807847988) (lf 3959840811) (lf 3959840811)) (node (lf 135255904018598) (lf 134148204068872) (lf 135255904018598) (lf 135255904018598)) (node (lf 3195205) (lf 1099008059235991620) (lf 3195205) (lf 3195205))) (node (node (lf 990879889489084556) (lf 6862963498122637312024) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 59929625469003) (lf 1080987063388209236) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 7748371182666264117268) (lf 1974385) (lf 1974385)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 107213658685480) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380184383522) (lf 774711499985092648) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 67626072694811) (lf 1004413779524010034) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599027) (lf 1098968476817063972) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 119857706909772) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 9297978762848117375020) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843421) (lf 801730896981164040) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 8707854092572713254962) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 774698304234946576) (lf 14429642899) (lf 14429642899)) (node (lf 3959857181) (lf 1135039055815114804) (lf 3959857181) (lf 3959857181)) (node (lf 7181262891) (lf 738667311682322444) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 9003074068540780544074) (lf 3162451) (lf 3162451))) (node (node (lf 1826959) (lf 963853888912982040) (lf 1826959) (lf 1826959)) (node (lf 13893197967) (lf 122607492284424) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 801722104512135188) (lf 16577896691) (lf 16577896691)) (lf 123158389325859))) (node (node (node (lf 9739988966106397196292) (lf 927848737165393964) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 1116985074618105896) (lf 3020251173) (lf 3020251173)) (node (lf 9224371956933029609626) (lf 122609640030276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389566557) (lf 8707628905994274553894) (lf 8389566557) (lf 8389566557))) (node (node (lf 1812111379) (lf 119859854393428) (lf 1812111379) (lf 1812111379)) (node (lf 7852171301) (lf 1135001672419475500) (lf 7852171301) (lf 7852171301)) (node (lf 1990887) (lf 93463186325512) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 134152767569990) (lf 3490079) (lf 3490079))) (node (node (lf 12416458905) (lf 1080943082922737680) (lf 12416458905) (lf 12416458905)) (node (lf 680003) (lf 113255335444556) (lf 680003) (lf 680003)) (node (lf 110016824881924623630630956) (lf 101164465553420) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375457)) (node (node (lf 88255274414894044227608610) (lf 6862945485923151052828) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 63228026216531) (lf 1004413776973873164) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329169461) (lf 1062930883168206868) (lf 68727329169461) (lf 68727329169461)) (lf 1080953530431176720)))) (node (node (node (node (lf 286739) (lf 1080971123154092056) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 1080949679992504348) (lf 15503532199) (lf 15503532199)) (node (lf 64327672045637) (lf 122607895871524) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 747687702660694052) (lf 16712130775) (lf 16712130775))) (node (node (lf 42333143932933) (lf 131954482479156) (lf 42333143932933) (lf 42333143932933)) (node (lf 129753983303820) (lf 1134999473396285480) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995575837) (lf 1062972121699680338) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 1098969576328986662) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 5756068777307456864272) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 9298239971626505338924) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16443547813) (lf 134148203773960) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 990902974870536260) (lf 3195187) (lf 3195187))) (node (node (lf 6241361933) (lf 6346382606463792283672) (lf 6241361933) (lf 6241361933)) (node (lf 58829174300683) (lf 1135039055815114828) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211047) (lf 945832894541742092) (lf 7584211047) (lf 7584211047)) (lf 3342701))) (node (node (node (lf 7158066364012550996100) (lf 1135014318951071772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 7896134290838605381660) (lf 7046766629) (lf 7046766629)) (node (lf 1843415) (lf 1004423674323501094) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 9002812838871671652388) (lf 16712130745) (lf 16712130745))) (node (node (lf 702640716170477700) (lf 927848738104918074) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583670289) (lf 1008900880973856812) (lf 7583670289) (lf 7583670289)) (node (lf 794719) (lf 738671705165299720) (lf 794719) (lf 794719)) (node (lf 1157563659344281824) (lf 1062950679075455026) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 85772108734596) (lf 6346436645261274316816) (lf 85772108734596) (lf 85772108734596)) (node (lf 102816351084699) (lf 113255335444532) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 666609715228344332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 1062970465587003462) (lf 3342661) (lf 3342661))) (node (node (lf 221199) (lf 8043555118842196099096) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 8265123247394833252438) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 9002749779680795328532) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3187075))) (node (node (node (lf 1105927) (lf 981891932425502760) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 8043555127638289121320) (lf 11611234443) (lf 11611234443)) (node (lf 138003542139091) (lf 1062972119552196658) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 909817291662245924) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 136350381572172) (lf 13892706439) (lf 13892706439)) (node (lf 837769598262853778) (lf 8043618180232095678508) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 876645) (lf 90166933094408) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 9003074055346641010738) (lf 3293453) (lf 3293453))) (node (node (lf 7896026202252887867526) (lf 774698306382430224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 434205) (lf 8855401025763917086774) (lf 434205) (lf 434205)) (node (lf 15906726059) (lf 747674510937079820) (lf 15906726059) (lf 15906726059)) (node (lf 3375445) (lf 1098993765584797778) (lf 3375445) (lf 3375445))) (node (node (lf 15100813469) (lf 927825091759816728) (lf 15100813469) (lf 15100813469)) (node (lf 1695889) (lf 122609103093768) (lf 1695889) (lf 1695889)) (node (lf 16577880275) (lf 101165002440724) (lf 16577880275) (lf 16577880275)) (lf 878294295977984016))) (node (node (node (lf 9740061028098951421956) (lf 1008900885470511148) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 368677) (lf 837761894768394280) (lf 368677) (lf 368677)) (node (lf 53332555817037) (lf 129757338239044) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245789) (lf 101166210383910) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5570256915) (lf 138551552344148) (lf 5570256915) (lf 5570256915)) (node (lf 1396146124410372118) (lf 9150512896649229615148) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1990851) (lf 97863514603528) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1062960575082758218) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 9297996761853464100880) (lf 6107389979) (lf 6107389979)) (node (lf 46734412128261) (lf 119852807913548) (lf 46734412128261) (lf 46734412128261)) (node (lf 110016824881924623227781164) (lf 990893082487259148) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3490145)) (node (node (lf 95119098552453) (lf 9297915703657241051164) (lf 95119098552453) (lf 95119098552453)) (node (lf 102158438020455122562727954) (lf 1062972117002059788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676543674628493180980) (lf 1098959680724058132) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878287699444989976)))) (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 837755297698627612) (lf 15503646887) (lf 15503646887)) (node (lf 12544308438262509879364) (lf 1004418176631062564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781975) (lf 828755800930730020) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000834017446539126980612) (lf 878304194132918326) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040419495) (lf 8855446054063609479208) (lf 16040419495) (lf 16040419495)) (node (lf 105181121531399715726917660) (lf 1099000919389798492) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056439) (lf 101166479114282) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 684626313297985552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614297241) (lf 102259682132020) (lf 136901614297241) (lf 136901614297241)) (node (lf 7986815079) (lf 1098989367538040840) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 990907372917112900) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230797) (lf 8855139800492854706200) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398212802) (lf 8265105228598277226574) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 9003001976861882023948) (lf 16175194347) (lf 16175194347)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 878301994170105896) (lf 2483101701) (lf 2483101701)) (node (lf 101166412513444) (lf 1116978477548601372) (lf 101166412513444) (lf 101166412513444)) (node (lf 1843353) (lf 122606955577386) (lf 1843353) (lf 1843353)) (node (lf 17249018041) (lf 101166076461092) (lf 17249018041) (lf 17249018041))) (node (node (lf 774704907479523460) (lf 1080971125435793466) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 925713) (lf 6863008545114027376684) (lf 925713) (lf 925713)) (node (lf 1843423) (lf 81368424022024) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 1062947375842623538) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 7600815242275805528080) (lf 5838675991) (lf 5838675991)) (node (lf 137451504287914) (lf 131948912214068) (lf 137451504287914) (lf 137451504287914)) (node (lf 13282196226605860044840) (lf 9002677717688710758412) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162443) (lf 8117513259410799607882) (lf 3162443) (lf 3162443))) (node (node (lf 1319063) (lf 9297933715856727310360) (lf 1319063) (lf 1319063)) (node (lf 12249124504285601103884) (lf 9298239996915272777818) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1990771) (lf 8707610881700160389140) (lf 1990771) (lf 1990771)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 1116985077504344104) (lf 4764803079) (lf 4764803079)) (node (lf 12550758539) (lf 9297933724652820332584) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139035) (lf 122609103994954) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 9002956954059747770404) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140973577) (lf 113262784577614) (lf 1140973577) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 9297996777246626889772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942187) (lf 101166210138120) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 120958627840068) (lf 3293461) (lf 3293461))) (node (node (lf 153933305790472) (lf 9150359758868735950864) (lf 153933305790472) (lf 153933305790472)) (node (lf 1024029) (lf 1135009369000869946) (lf 1024029) (lf 1024029)) (node (lf 16846250155) (lf 765688907030675468) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 1099008059235991656) (lf 3424599) (lf 3424599))) (node (node (lf 319523) (lf 1080947480969510936) (lf 319523) (lf 319523)) (node (lf 1974417) (lf 129757338238984) (lf 1974417) (lf 1974417)) (node (lf 16309182643) (lf 101165002719252) (lf 16309182643) (lf 16309182643)) (lf 107212047810576))) (node (node (node (lf 5033517067) (lf 1116987276527599660) (lf 5033517067) (lf 5033517067)) (node (lf 892973) (lf 9297996775047603634216) (lf 892973) (lf 892973)) (node (lf 68725718605909) (lf 122610311200838) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 1062950678270148646) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013707411) (lf 1117010368419266646) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1116987273641623596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7315726437) (lf 12348604424) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 1098993770148298834) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 1134986279256686608) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115943859833552900) (lf 138546787287116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091621) (lf 909804095509397516) (lf 139104396091621) (lf 139104396091621)) (lf 3195235)) (node (node (lf 1026915284316102818) (lf 774704902915325980) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 133605361344659) (lf 1004400583371014164) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 8707773011286746021908) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878296495538143256))))) (node (node (node (node (node (lf 90117) (lf 107212584878104) (lf 90117) (lf 90117)) (node (lf 10846928731713944436742) (lf 9150359765465805717532) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8929206034056095482002) (lf 1004418175557320724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105316) (lf 990873288862040084) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11476787339) (lf 113262784528436) (lf 11476787339) (lf 11476787339)) (node (lf 7315234829) (lf 1134999473396219944) (lf 7315234829) (lf 7315234829)) (node (lf 53332555767885) (lf 111057654505546) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609606910172) (lf 909818391173873702) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161240211) (lf 1135026965952036954) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 9298122878036193493036) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693637) (lf 129754720993288) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 134152767570024) (lf 3162411) (lf 3162411))) (node (node (lf 14698373275) (lf 1134986279256752144) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 1135024762163740748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167084) (lf 1098955282677530636) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211625))) (node (node (node (lf 1335431) (lf 927848736091652124) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 9297996768450533867548) (lf 2751782949) (lf 2751782949)) (node (lf 12618104422856248672326) (lf 1004396186532397094) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393833) (lf 8707628904894762926116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95117487743115) (lf 963877534855512118) (lf 95117487743115) (lf 95117487743115)) (node (lf 15973302414) (lf 819749693805723692) (lf 15973302414) (lf 15973302414)) (node (lf 139103322218653) (lf 747674506507681800) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 909820590197129258) (lf 1958111) (lf 1958111))) (node (node (lf 86321931657363) (lf 6346382602065745772560) (lf 86321931657363) (lf 86321931657363)) (node (lf 1116994424628641944) (lf 1116994970222805044) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6912794663) (lf 1062970465587003400) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1098999263142838340) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 8855193843688383250456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 51132458688581) (lf 1008926169741606996) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 6567779561946705330196) (lf 16040911055) (lf 16040911055)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 927848736896958504) (lf 2483200005) (lf 2483200005)) (node (lf 12349415588) (lf 774711498374479912) (lf 12349415588) (lf 12349415588)) (node (lf 67626206978123) (lf 122607895986226) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266907) (lf 990882084149559332) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731956875) (lf 5637767203) (lf 9731956875) (lf 9731956875)) (node (lf 63225878454323) (lf 8264961094718503436332) (lf 63225878454323) (lf 63225878454323)) (node (lf 193520556818524) (lf 1098959680723648520) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211529) (lf 9002920932959310135346) (lf 3211529) (lf 3211529))) (node (node (lf 12282175639) (lf 8855193839290336739344) (lf 12282175639) (lf 12282175639)) (node (lf 483373) (lf 1080987063388209204) (lf 483373) (lf 483373)) (node (lf 7315742763) (lf 7453223273088327909388) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 9003002010946742485066) (lf 3440975) (lf 3440975))) (node (node (lf 1826971) (lf 1080947480969248792) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 122606552645640) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 801722102096216084) (lf 8255332435) (lf 8255332435)) (lf 3441023))) (node (node (node (lf 91269532598407) (lf 878301994438541356) (lf 91269532598407) (lf 91269532598407)) (node (lf 368683) (lf 963862685005807656) (lf 368683) (lf 368683)) (node (lf 9224371956933029675210) (lf 134155385372788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615725) (lf 1098968476817358884) (lf 8389615725) (lf 8389615725))) (node (node (lf 87970662170764) (lf 1117005970372755534) (lf 87970662170764) (lf 87970662170764)) (node (lf 64324987412517) (lf 1008900880974053420) (lf 64324987412517) (lf 64324987412517)) (node (lf 1876163) (lf 91266444738568) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 120958627840070) (lf 3391773) (lf 3391773))) (node (node (lf 101715631349909) (lf 79170474770448) (lf 101715631349909) (lf 101715631349909)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 9002776796880513089548) (lf 68727060930605) (lf 68727060930605)) (lf 3244381)) (node (node (lf 1400995) (lf 9298167903037351002136) (lf 1400995) (lf 1400995)) (node (lf 63227757764691) (lf 122607895674892) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867061) (lf 945837291111743508) (lf 68727597867061) (lf 68727597867061)) (lf 963877532305375248)))) (node (node (node (node (lf 155655) (lf 963877532842246168) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 85767544537116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327135158341) (lf 1099000914557960212) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 1098959680724336660) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 119852807651363) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 981877083783987240) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332555702301) (lf 1099000918181838922) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 990883184466690086) (lf 1007727) (lf 1007727))) (node (node (lf 15944596496403) (lf 1117024662070427760) (lf 15944596496403) (lf 15944596496403)) (node (lf 828762948696850582) (lf 9150593961442522431532) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6778560549) (lf 120952453627912) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 6979895364) (lf 3211569) (lf 3211569))) (node (node (lf 1946329101) (lf 9150666003643397701648) (lf 1946329101) (lf 1946329101)) (node (lf 58829979623499) (lf 1080987063388209228) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135039063399366828) (lf 8707773006888699510796) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3244397))) (node (node (node (lf 1597579) (lf 1008913529384468508) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 1008892084881031196) (lf 7046766631) (lf 7046766631)) (node (lf 14430134423) (lf 122606687141926) (lf 14430134423) (lf 14430134423)) (node (lf 206716307144808) (lf 8117369123332002562084) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 95118293082253) (lf 1135014320695902262) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583670313) (lf 94563637559340) (lf 7583670313) (lf 7583670313)) (node (lf 1135030266232520860) (lf 909804095508938760) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 9003074050948594499626) (lf 17249050849) (lf 17249050849))) (node (node (lf 85772108734610) (lf 702640712344371216) (lf 85772108734610) (lf 85772108734610)) (node (lf 3959840795) (lf 123151745384500) (lf 3959840795) (lf 3959840795)) (node (lf 66528037642343) (lf 1099008059235991560) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 990902974870536262) (lf 3227973) (lf 3227973))) (node (node (lf 990878240020267148) (lf 774702703892070424) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 51132458688525) (lf 1135030259721961556) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211053) (lf 8117306064141126238228) (lf 7584211053) (lf 7584211053)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 963862690173468712) (lf 11074117765) (lf 11074117765)) (node (lf 10994736873683535806474) (lf 7600833269868454576168) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 104576584825608357357961242) (lf 1004418177570586674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1062939679261245476) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171595) (lf 119859854393420) (lf 1171595) (lf 1171595)) (node (lf 133603213631667) (lf 837764093791649836) (lf 133603213631667) (lf 133603213631667)) (node (lf 2105569) (lf 101166075904008) (lf 2105569) (lf 2105569)) (node (lf 3326217) (lf 9003001997752602951730) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 6715389541134645952528) (lf 12282159239) (lf 12282159239)) (node (lf 8389091381) (lf 1135043453861691444) (lf 8389091381) (lf 8389091381)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)) (node (lf 3227987) (lf 990907373722501202) (lf 3227987) (lf 3227987))) (node (node (lf 999887088542466190) (lf 981868287690899480) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1071978770998050958) (lf 14966784008) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 8707664924895688933396) (lf 16846332147) (lf 16846332147)) (lf 138551552344099))) (node (node (node (lf 9740061023700435124228) (lf 107213927120940) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020251149) (lf 1134999473396023336) (lf 3020251149) (lf 3020251149)) (node (lf 9224371956382669815962) (lf 122610311200836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389501021) (lf 801732000116785190) (lf 8389501021) (lf 8389501021))) (node (node (lf 3422724115) (lf 123158389325908) (lf 3422724115) (lf 3422724115)) (node (lf 7852171285) (lf 8043708252224643252268) (lf 7852171285) (lf 7852171285)) (node (lf 1892547) (lf 93465468026888) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 945866984770912330) (lf 3522847) (lf 3522847))) (node (node (lf 828750302635278484) (lf 1116971880478572560) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1663171) (lf 963883575726948428) (lf 1663171) (lf 1663171)) (node (lf 110016382146554406048989228) (lf 101164465569804) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408225)) (node (node (lf 88255274378863047984037892) (lf 756690504405811228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033618214931) (lf 1004418175020449804) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 1098959680724041748) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1080971122617221136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318682636312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 1116978477548339228) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995510293) (lf 122606552907812) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 7453232293481722200100) (lf 16712130743) (lf 16712130743))) (node (node (lf 42334217805837) (lf 136350381572148) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8855401018067335692328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 68725718556701) (lf 1099000918718709842) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 9003074048749571244070) (lf 2105591) (lf 2105591))) (node (node (lf 46732801155093) (lf 6198790635077291409424) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 9298276000423524368428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134156258156708) (lf 990902974870536200) (lf 134156258156708) (lf 134156258156708)) (node (lf 3227955) (lf 111057654333508) (lf 3227955) (lf 3227955))) (node (node (lf 10478164980977407000588) (lf 702645109854011416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291179273090748661770) (lf 1135043453861691468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 9002956940865608237068) (lf 7584211023) (lf 7584211023)) (lf 3285391))) (node (node (node (lf 1089541) (lf 774711505823563816) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 981870486714220572) (lf 57727112224777) (lf 57727112224777)) (node (lf 2040023) (lf 1062972118746890278) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 101166076166180) (lf 17249018101) (lf 17249018101))) (node (node (lf 774698310208405636) (lf 107214866645050) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 335889) (lf 1080958476085526572) (lf 335889) (lf 335889)) (node (lf 778331) (lf 747678904554258440) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 1098979476094484530) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 756683905725431824) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 981897974504865844) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 7748299120674179547148) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 1098999263142838342) (lf 3162439) (lf 3162439))) (node (node (lf 188431) (lf 8264916047727113371672) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 9150566962934502342742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194349) (lf 747678906567671828) (lf 16175194349) (lf 16175194349)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 1008913530189774888) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 8264916056523206393896) (lf 15772000427) (lf 15772000427)) (node (lf 121510733439131) (lf 1099000916571226162) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 8707773020082839044132) (lf 16846315707) (lf 16846315707))) (node (node (lf 1695887) (lf 136352529055820) (lf 1695887) (lf 1695887)) (node (lf 1089973376620322978) (lf 8264979109117012951084) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 942181) (lf 1062939679260966920) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 12348604484) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 7895981161854204739600) (lf 1253401) (lf 1253401)) (node (lf 1024053) (lf 8855446061760190873654) (lf 1024053) (lf 1024053)) (node (lf 16040943819) (lf 8707610877302113878028) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 1062970465587101788) (lf 3424597) (lf 3424597))) (node (node (lf 10805780625) (lf 7896134288639582126104) (lf 10805780625) (lf 10805780625)) (node (lf 16175079631) (lf 122609640030216) (lf 16175079631) (lf 16175079631)) (node (lf 16577880243) (lf 909828289731313684) (lf 16577880243) (lf 16577880243)) (lf 774708755769425936))) (node (node (node (lf 1138699) (lf 1008913530458210348) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 837761895305265192) (lf 3020201997) (lf 3020201997)) (node (lf 68725987057755) (lf 134155384815684) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180253) (lf 101166210400294) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570453523) (lf 981902379597906006) (lf 5570453523) (lf 5570453523)) (node (lf 1396180759362289702) (lf 963864884029325356) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1990819) (lf 1062947375842476040) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1098989372101787722) (lf 3260709) (lf 3260709))) (node (node (lf 10537361555) (lf 79170474967056) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565911115702338) (lf 123151745450060) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 139104396091627) (lf 101164465848332) (lf 139104396091627) (lf 139104396091627)) (lf 3514795)) (node (node (lf 125905692598437) (lf 774704901304713244) (lf 125905692598437) (lf 125905692598437)) (node (lf 133605361377491) (lf 1099000914021089292) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187076642734132) (lf 7748542319452104507412) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 756694357796782104)))) (node (node (node (node (lf 1335429) (lf 107212853116956) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 837755298235498524) (lf 15503515783) (lf 15503515783)) (node (lf 12544308438262509879316) (lf 1004423674189283364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 765702101170208804) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017453136398098442) (lf 100066497495094) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040419471) (lf 9298167911833444024360) (lf 16040419471) (lf 16040419471)) (node (lf 105181121517887267174711324) (lf 129757338239080) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056431) (lf 1062950678538584106) (lf 2056431) (lf 2056431))) (node (node (lf 83418980840616371656237074) (lf 684626313834856464) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136901614182553) (lf 102260219002932) (lf 136901614182553) (lf 136901614182553)) (node (lf 7047274567) (lf 990907372917112840) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 115455700910148) (lf 3424567) (lf 3424567))) (node (node (lf 88521223348365) (lf 9297861658262689251352) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 9150548944137946316878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 1062926485121990668) (lf 16175194343) (lf 16175194343)) (lf 3178869))) (node (node (node (lf 4630585349) (lf 837761900606865448) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513444) (lf 1134992876326518812) (lf 101166412513444) (lf 101166412513444)) (node (lf 2039961) (lf 1004413778987139114) (lf 2039961) (lf 2039961)) (node (lf 1153058410315284664) (lf 1062950678135930916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1171471) (lf 1116999922454822970) (lf 1171471) (lf 1171471)) (node (lf 1369155862324903952) (lf 819749695282135084) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1827035) (lf 945837291111350280) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 1098976173398458418) (lf 3285391) (lf 3285391))) (node (node (lf 5838659603) (lf 756683907872915472) (lf 5838659603) (lf 5838659603)) (node (lf 137451504287898) (lf 138546787287092) (lf 137451504287898) (lf 137451504287898)) (node (lf 13282196226605860028456) (lf 6125057699778824273932) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260747) (lf 945866979402203210) (lf 3260747) (lf 3260747))) (node (node (lf 1319055) (lf 83567984410648) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 9002758786880050085908) (lf 7986913395) (lf 7986913395)) (lf 3506557))) (node (node (node (lf 4764917767) (lf 1135014319756378152) (lf 4764917767) (lf 4764917767)) (node (lf 15772115115) (lf 819747494782468136) (lf 15772115115) (lf 15772115115)) (node (lf 138003407855819) (lf 122609640865874) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 990882084955062308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140957193) (lf 963883583041880142) (lf 1140957193) (lf 1140957193)) (node (lf 3557187621) (lf 927836086473424940) (lf 3557187621) (lf 3557187621)) (node (lf 106994141370981130044981282) (lf 91264028819464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 12348883012) (lf 3326229) (lf 3326229))) (node (node (lf 153933305774088) (lf 9297933711458680799248) (lf 153933305774088) (lf 153933305774088)) (node (lf 3557138461) (lf 1008908577555513402) (lf 3557138461) (lf 3557138461)) (node (lf 15772246187) (lf 765688907164893196) (lf 15772246187) (lf 15772246187)) (lf 3490135)) (node (node (lf 352291) (lf 1134990677303263256) (lf 352291) (lf 352291)) (node (lf 16175079569) (lf 134155384815624) (lf 16175079569) (lf 16175079569)) (node (lf 9224480056519836713138) (lf 1062950677062189076) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878301992559493136))) (node (node (node (lf 9597722763) (lf 1116999921515298860) (lf 9597722763) (lf 9597722763)) (node (lf 7315234829) (lf 981877083783921704) (lf 7315234829) (lf 7315234829)) (node (lf 51133398294557) (lf 129757338239046) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527069) (lf 945847186716393510) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 1135024766928781398) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1135001672419541036) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 111063023042568) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 120958627938396) (lf 3211559) (lf 3211559))) (node (node (lf 12550627475) (lf 927820693713305616) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 981902372551442508) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057823917) (lf 945832893065232396) (lf 132507057823917) (lf 132507057823917)) (lf 3228003)) (node (node (lf 8412490009117514285188) (lf 774704903452196892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1089990970954113218) (lf 122607895740436) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 9002920916466635718676) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107212584681496))))) (node (node (node (node (node (lf 155653) (lf 927848735823216664) (lf 155653) (lf 155653)) (node (lf 10847144912192706764834) (lf 9297933718055750565916) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 51132995625029) (lf 1004423673115541524) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 8707854076080038838292) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 5637570595) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 927833887852838952) (lf 95119232770189) (lf 95119232770189)) (node (lf 68725987057749) (lf 122609103339594) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703836) (lf 8707773021182350671910) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161436819) (lf 1080987068958376032) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 8265123224305089069100) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 134152767569928) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 1099008063799459948) (lf 3195179) (lf 3195179))) (node (node (lf 8043618171440365453450) (lf 8855401004873196158992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081294923) (lf 1008926169741606988) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080994218402152620) (lf 7748542315054057996300) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309929))) (node (node (node (lf 1597575) (lf 107212853379100) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 85767544733724) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248672278) (lf 1004400584578973734) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583272) (lf 9002776810074652622884) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293049483) (lf 981891933365026870) (lf 95118293049483) (lf 95118293049483)) (node (lf 15973269646) (lf 837764092583641132) (lf 15973269646) (lf 15973269646)) (node (lf 138553499295962) (lf 765688905285599240) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058960071049438) (lf 8707773023381373927466) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 86321931657349) (lf 702640710196887568) (lf 86321931657349) (lf 86321931657349)) (node (lf 136351858360472) (lf 1135009369000722484) (lf 136351858360472) (lf 136351858360472)) (node (lf 16040911015) (lf 1098999263142838280) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 129749620686916) (lf 3547567) (lf 3547567))) (node (node (lf 8117288054694580748428) (lf 774702702281457688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551710789) (lf 1117012562409111636) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958119) (lf 828752501322055700) (lf 1958119) (lf 1958119)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 92364614205475) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 6715389554328785485864) (lf 1400875) (lf 1400875)) (node (lf 67626072694859) (lf 122607492431922) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 90166933356580) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 13086916684) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 8855256905078282829868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 193520556818524) (lf 747687700647411720) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227913) (lf 9002956961756329164850) (lf 3227913) (lf 3227913))) (node (node (lf 14429659287) (lf 9150341744470226436112) (lf 14429659287) (lf 14429659287)) (node (lf 483357) (lf 1135030259721961524) (lf 483357) (lf 483357)) (node (lf 7449960523) (lf 7748371178268217606156) (lf 7449960523) (lf 7449960523)) (node (lf 3457359) (lf 1062960569982451786) (lf 3457359) (lf 3457359))) (node (node (lf 1237135) (lf 1134990677303001112) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 122606686879752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 7748434233061047418900) (lf 8255332403) (lf 8255332403)) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 878304193461829676) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251149) (lf 1008898681950601256) (lf 3020251149) (lf 3020251149)) (node (lf 8191345281055680184474) (lf 14965850180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 9003074047650059616292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 1135020368882270286) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 1080958476085723180) (lf 64324987412501) (lf 64324987412501)) (node (lf 1876131) (lf 1062940778772611080) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 12348883014) (lf 3359007) (lf 3359007))) (node (node (lf 10805780629) (lf 963849490866274320) (lf 10805780629) (lf 10805780629)) (node (lf 581699) (lf 9298239979323086733370) (lf 581699) (lf 581699)) (node (lf 62129722466349) (lf 8707664920497642422284) (lf 62129722466349) (lf 62129722466349)) (lf 3277149)) (node (node (lf 1466531) (lf 6346436651858344083484) (lf 1466531) (lf 1466531)) (node (lf 47834460741651) (lf 122604942295052) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306045013) (lf 990873288056537108) (lf 66528306045013) (lf 66528306045013)) (lf 981891930814890000)))) (node (node (node (node (lf 286727) (lf 981891931351760920) (lf 286727) (lf 286727)) (node (lf 12282306727) (lf 963856087936040988) (lf 12282306727) (lf 12282306727)) (node (lf 46734814781461) (lf 1004393987374891044) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 9003074038853966594068) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 119859854393396) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 1080956277062533160) (lf 95119165653132) (lf 95119165653132)) (node (lf 68725987057693) (lf 1004423677276291154) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 8707854085975643488294) (lf 974959) (lf 974959))) (node (node (lf 46730922074131) (lf 1135039060579942512) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986675685277862) (lf 9298167914032467279916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16443613413) (lf 6979878920) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 129749620408388) (lf 3244337) (lf 3244337))) (node (node (lf 51129237020685) (lf 9298239956233342550032) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 1135030259721961548) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 9002920912068589207564) (lf 1957999) (lf 1957999)) (lf 3260781))) (node (node (node (lf 1335443) (lf 1080971123422527516) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 1080949679992700956) (lf 57727112241161) (lf 57727112241161)) (node (lf 16577650839) (lf 1004413778718703654) (lf 16577650839) (lf 16577650839)) (node (lf 16712130805) (lf 801730900605157412) (lf 16712130805) (lf 16712130805))) (node (node (lf 95118293049477) (lf 102265520750650) (lf 95118293049477) (lf 95118293049477)) (node (lf 368657) (lf 963864884029063212) (lf 368657) (lf 368657)) (node (lf 138553499295900) (lf 76972793364488) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249018097) (lf 990893085037396018) (lf 17249018097) (lf 17249018097))) (node (node (lf 83572884127876) (lf 8855139796094808195088) (lf 83572884127876) (lf 83572884127876)) (node (lf 8254873651) (lf 131948912148532) (lf 8254873651) (lf 8254873651)) (node (lf 62129454243881) (lf 6051198665889813790732) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260741) (lf 111057654333510) (lf 3260741) (lf 3260741))) (node (node (lf 990879889489035404) (lf 774702704428941336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59928551710733) (lf 1117024657037197396) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211049) (lf 738671709728833556) (lf 7584211049) (lf 7584211049)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 963877533915988008) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 774711500521963560) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 104576584825608357357895706) (lf 1004423675128807474) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 7748542328248197529636) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 123158389325900) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 837764094328520748) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843361) (lf 90164517175304) (lf 1843361) (lf 1843361)) (node (lf 3178765) (lf 1062947375842918450) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 774698305845559312) (lf 14429642887) (lf 14429642887)) (node (lf 8389091357) (lf 7896044233139708969014) (lf 8389091357) (lf 8389091357)) (node (lf 16846266603) (lf 9002749775282748817420) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 8707854110164899299410) (lf 3277139) (lf 3277139))) (node (node (lf 10805813401) (lf 1080947480969445400) (lf 10805813401) (lf 10805813401)) (node (lf 1843407) (lf 14965833736) (lf 1843407) (lf 1843407)) (node (lf 16443662547) (lf 9002812830075578630164) (lf 16443662547) (lf 16443662547)) (lf 878285499884830736))) (node (node (node (lf 9740061028098481635332) (lf 963877534184423468) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234859) (lf 819747496258879528) (lf 7315234859) (lf 7315234859)) (node (lf 1810525) (lf 6980100164) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 8707664934791293583398) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5570207763) (lf 131954482479188) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 8265069181109560524844) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990891) (lf 1062942977795899400) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 990902981044699210) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 1134986279256490000) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 981897974504865868) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630434348) (lf 909828289194442764) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3440993)) (node (node (lf 88255274414891845003001860) (lf 756690504942682140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020456222141603906) (lf 1004423672578670604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582258228) (lf 945837291111759892) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 1116999919636250640)))) (node (node (node (node (lf 1106053) (lf 756690501989851164) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 1134992876326256668) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045589) (lf 122606552924196) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 747687705076613156) (lf 16577880279) (lf 16577880279))) (node (node (lf 80999653353768227677749252) (lf 136352529055796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129753983254668) (lf 8265123222106065813544) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725718491165) (lf 122610311299164) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 8707664936990316838954) (lf 2105583) (lf 2105583))) (node (node (lf 46732801187861) (lf 6346364587667236257808) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107875993) (lf 100061195714612) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892455) (lf 111057654333448) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 1062960569982206020) (lf 3277107) (lf 3277107))) (node (node (lf 86322065875085) (lf 8043483061248158040088) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 963883575726997582) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960527) (lf 990868890815528972) (lf 7449960527) (lf 7449960527)) (lf 3441009))) (node (node (node (lf 872488965) (lf 878296496611885096) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 1008892084881096732) (lf 7046766601) (lf 7046766601)) (node (lf 1761433) (lf 1099000915765919782) (lf 1761433) (lf 1761433)) (node (lf 141303956283577) (lf 909828290805055524) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 774704907479523466) (lf 963877535123947578) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 925737) (lf 1116987273641361452) (lf 925737) (lf 925737)) (node (lf 778327) (lf 801722100888010760) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 97861233049650) (lf 3187075) (lf 3187075))) (node (node (lf 1677910035) (lf 6862945479326081286160) (lf 1677910035) (lf 1677910035)) (node (lf 138001260044443) (lf 119852807913524) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282160193960349040680) (lf 666609717644263436) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293511) (lf 129749620686918) (lf 3293511) (lf 3293511))) (node (node (lf 1288081172219478030) (lf 8855211858086892765208) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 59929625468941) (lf 8855446079352376918102) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952557) (lf 7748380189865518874644) (lf 17248952557) (lf 17248952557)) (lf 3375485))) (node (node (node (lf 1543577607) (lf 1080956280485314600) (lf 1543577607) (lf 1543577607)) (node (lf 102815948431499) (lf 8855211866882985787432) (lf 102815948431499) (lf 102815948431499)) (node (lf 138003542139083) (lf 14966784068) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 8117513238520078680100) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 138546787221539) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 8855274919476792344620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 876647) (lf 1098968476816801800) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 111063023042628) (lf 3457297) (lf 3457297))) (node (node (lf 13745439023113) (lf 8264916043329066860560) (lf 13745439023113) (lf 13745439023113)) (node (lf 368669) (lf 102260219150394) (lf 368669) (lf 368669)) (node (lf 16040943787) (lf 9002758782482003574796) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 1098999263142936668) (lf 3359063) (lf 3359063))) (node (node (lf 1008894837687255184) (lf 9298086838244058185752) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1974497) (lf 122610311200776) (lf 1974497) (lf 1974497)) (node (lf 16846315731) (lf 945857086750343188) (lf 16846315731) (lf 16846315731)) (lf 774698305241579536))) (node (node (node (lf 2885787659) (lf 1080958479508570156) (lf 2885787659) (lf 2885787659)) (node (lf 7315234853) (lf 7896044225443127574568) (lf 7315234853) (lf 7315234853)) (node (lf 53332555816989) (lf 122609103093830) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 990893084232089638) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289686) (lf 1008900880974118956) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8929278100447367282850) (lf 1098976173398310920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 990907379091210322) (lf 3309861) (lf 3309861))) (node (node (lf 10537361547) (lf 1080943082922934288) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 131948912214092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507057873069) (lf 1062950676525318156) (lf 132507057873069) (lf 132507057873069)) (lf 3539297)) (node (node (lf 125905424130181) (lf 6715389547731715719196) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410953375891) (lf 1004392886789505044) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 8117477200926966628372) (lf 139104933028083) (lf 139104933028083)) (lf 878294296514854936)))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 8264979100320919928860) (lf 127005875298439) (lf 127005875298439)) (node (lf 1761367) (lf 122606553202724) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 765702101304426532) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017453136196747268) (lf 107214598144054) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040386703) (lf 9150666016837537234984) (lf 16040386703) (lf 16040386703)) (node (lf 139103322218715) (lf 134155384815720) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 93465468239914) (lf 2056415) (lf 2056415))) (node (node (lf 83418980840614172431630340) (lf 7895891089861657165840) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717040758936) (lf 963872580610506804) (lf 101717040758936) (lf 101717040758936)) (node (lf 7047274535) (lf 115455700910088) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 1098993765584617540) (lf 3506487) (lf 3506487))) (node (node (lf 121506840682645) (lf 6346436649659320827928) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053955576127045770) (lf 8265123242996786741326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974511) (lf 1098955282677825548) (lf 1974511) (lf 1974511)) (lf 3195253))) (node (node (node (lf 1409392645) (lf 878304193193394216) (lf 1409392645) (lf 1409392645)) (node (lf 11342758052) (lf 8265123215508996046876) (lf 11342758052) (lf 11342758052)) (node (lf 136354475983000) (lf 1004423674591936554) (lf 136354475983000) (lf 136354475983000)) (node (lf 2056315) (lf 1098979475154960420) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 1135014320964337722) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 7600878308063751618604) (lf 1466419) (lf 1466419)) (node (lf 1827031) (lf 990873288056143880) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 1098976173398474802) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 7895963147455695224848) (lf 5838921751) (lf 5838921751)) (node (lf 137451504222362) (lf 981902372551442484) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 9002956974950468698186) (lf 3293515) (lf 3293515))) (node (node (lf 1826977) (lf 83568521281560) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 9298240000213807661152) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255348851) (lf 8707628896098669903892) (lf 8255348851) (lf 8255348851)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 107213926858796) (lf 4765048839) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 837761893560385576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410684874907) (lf 122610311954524) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 8707854084876131860516) (lf 2072701) (lf 2072701))) (node (node (lf 1224988445433233416) (lf 981897981551394894) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3557187605) (lf 94563637755948) (lf 3557187605) (lf 3557187605)) (node (lf 1892581) (lf 909818389160312840) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 129754720993348) (lf 3375385) (lf 3375385))) (node (node (lf 101715094462613) (lf 819734300642934800) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389042205) (lf 1116994970223018042) (lf 8389042205) (lf 8389042205)) (node (lf 9224444023324234301610) (lf 7748398199865981878284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067)) (node (node (lf 417827) (lf 8043744270026546003992) (lf 417827) (lf 417827)) (node (lf 131956429406352) (lf 1004384090159480844) (lf 131956429406352) (lf 131956429406352)) (node (lf 2007157) (lf 1098979474081218580) (lf 2007157) (lf 2007157)) (lf 878304191582781456))) (node (node (node (lf 10403029131) (lf 1135014320024813612) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 1008898681950797864) (lf 3020201997) (lf 3020201997)) (node (lf 68725718605901) (lf 134155384815686) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131228) (lf 91266444984358) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013723795) (lf 1008926176385433690) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8265105209906579554348) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258181) (lf 115461069619208) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 1062970470687408220) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 981863889644453904) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 1008923970718318668) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091565) (lf 990868890010025996) (lf 139104396091565) (lf 139104396091565)) (lf 3309923)) (node (node (lf 1026913085091496068) (lf 7895981168451274506268) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981902380672499858) (lf 122605479165972) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110105330) (lf 8117513229723985657876) (lf 138555110105330) (lf 138555110105330)) (lf 878301993096364056))))) (node (node (node (node (node (lf 286725) (lf 107212584943640) (lf 286725) (lf 286725)) (node (lf 10847144904496058220550) (lf 837755296490618908) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 64327672045651) (lf 122605479460884) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 9003001981259928535060) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 13086916660) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 8855364989270316662824) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332555767837) (lf 1062960569982378058) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609204256988) (lf 945847188192903206) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 7748434236364146507923) (lf 1117015865977405536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 8855419034664868462636) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 111055641018376) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 115454224416836) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 8855419019271705673744) (lf 1286173) (lf 1286173)) (node (lf 58829174317131) (lf 1080983764853276748) (lf 58829174317131) (lf 58829174317131)) (node (lf 1135039063399415980) (lf 8117477196528920117260) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342697))) (node (node (node (lf 1204363) (lf 963877533110681628) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 963856087936237596) (lf 57727112241189) (lf 57727112241189)) (node (lf 12618104422856248573974) (lf 122607895887910) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716307161204) (lf 828760198977306660) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86321394720901) (lf 1008913531129298998) (lf 86321394720901) (lf 86321394720901)) (node (lf 130853293572238) (lf 94563100688428) (lf 130853293572238) (lf 130853293572238)) (node (lf 123160135155868) (lf 101164465094664) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050873) (lf 8707854088174666743850) (lf 17249050873) (lf 17249050873))) (node (node (lf 702645114753925252) (lf 6862891436130552741904) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 5637767220) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 129749620686856) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 134148204068932) (lf 3178821) (lf 3178821))) (node (node (lf 990879889489084564) (lf 6715389545532692463640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 42336231399437) (lf 1135026961187029076) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 738671707312914452) (lf 1958095) (lf 1958095)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 92369916166184) (lf 4630814725) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 6862963506918730334248) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 50033349713947) (lf 122607492448306) (lf 50033349713947) (lf 50033349713947)) (node (lf 114248065300118170422165562) (lf 1062939679261229092) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1187983) (lf 117660831105100) (lf 1187983) (lf 1187983)) (node (lf 92487031319405306755432466) (lf 9150404810258172526636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 23623114846) (lf 765702099425329160) (lf 23623114846) (lf 23623114846)) (node (lf 3260681) (lf 990889781536456754) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 9297915697060171284496) (lf 12282159251) (lf 12282159251)) (node (lf 1024059) (lf 1117024657037197364) (lf 1024059) (lf 1024059)) (node (lf 8255266891) (lf 8117306059743079727116) (lf 8255266891) (lf 8255266891)) (node (lf 3539279) (lf 1098989367538286666) (lf 3539279) (lf 3539279))) (node (node (lf 1826967) (lf 83568521478168) (lf 1826967) (lf 1826967)) (node (lf 16040714443) (lf 122606955347976) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 8117369114535909539860) (lf 7718199347) (lf 7718199347)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 107213927055404) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234859) (lf 1080956277062271016) (lf 7315234859) (lf 7315234859)) (node (lf 9224371956933029675162) (lf 122609103093828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566573) (lf 765703203097755686) (lf 8389566573) (lf 8389566573))) (node (node (lf 1543675923) (lf 117660831105108) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 1116987273641558060) (lf 3557072917) (lf 3557072917)) (node (lf 1925351) (lf 1098969576328445960) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 129754720993350) (lf 3440927) (lf 3440927))) (node (node (lf 12416393365) (lf 1008885487811067920) (lf 12416393365) (lf 12416393365)) (node (lf 614467) (lf 9298276008120105762874) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 9002812825677532119052) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)) (node (node (lf 1351717) (lf 756690502795198492) (lf 1351717) (lf 1351717)) (node (lf 63228026200147) (lf 122604942311436) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528305913909) (lf 81370840334356) (lf 66528305913909) (lf 66528305913909)) (lf 1008913528579162128)))) (node (node (node (node (lf 155659) (lf 1008913529116033048) (lf 155659) (lf 155659)) (node (lf 11342766215) (lf 1008892084880834588) (lf 11342766215) (lf 11342766215)) (node (lf 64327135158293) (lf 1004400584444756004) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143965709) (lf 123158389325876) (lf 42333143965709) (lf 42333143965709)) (node (lf 129753983303844) (lf 1116985074618368040) (lf 129753983303844) (lf 129753983303844)) (node (lf 68725718556749) (lf 122609640210514) (lf 68725718556749) (lf 68725718556749)) (node (lf 1720442135784570974) (lf 1062940778773151782) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 29139004497941) (lf 1135043458626453624) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685277846) (lf 9150666019036560490540) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15906676901) (lf 129749620391944) (lf 15906676901) (lf 15906676901)) (node (lf 3162419) (lf 945866977925742660) (lf 3162419) (lf 3162419))) (node (node (lf 6241361941) (lf 6198808653873847435288) (lf 6241361941) (lf 6241361941)) (node (lf 50033081278475) (lf 1117024657037197388) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 8117513225325939146764) (lf 7584211051) (lf 7584211051)) (lf 3309933))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 1134992876326453276) (lf 2751766537) (lf 2751766537)) (node (lf 1108007568553951382) (lf 1004418176765280294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 8707664933691781955620) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6346382602072256233604) (lf 107214866579514) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 925741) (lf 981879282806980652) (lf 925741) (lf 925741)) (node (lf 1826911) (lf 1062926485121237000) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 101167015985202) (lf 17248952545) (lf 17248952545))) (node (node (lf 85771907383428) (lf 9297861653864642740240) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 138546787221556) (lf 32439015923739) (lf 32439015923739)) (node (lf 66527500754985) (lf 828743704692031500) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 990907372917112902) (lf 3293509) (lf 3293509))) (node (node (lf 221207) (lf 7895981166252251250712) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 1135039055815114836) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194665) (lf 8707601874500905631764) (lf 7584194665) (lf 7584194665)) (lf 3162491))) (node (node (node (lf 90169886736517) (lf 981877088682983464) (lf 90169886736517) (lf 90169886736517)) (node (lf 12550774955) (lf 7895981175048344272936) (lf 12550774955) (lf 12550774955)) (node (lf 121510733439179) (lf 122607492726834) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 8117477209723059650596) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171591) (lf 131954482479180) (lf 1171591) (lf 1171591)) (node (lf 133603213598867) (lf 7896044227642150830124) (lf 133603213598867) (lf 133603213598867)) (node (lf 843877) (lf 990882084149297160) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1098976173398753330) (lf 3244301) (lf 3244301))) (node (node (lf 14429905047) (lf 7600833256674315042832) (lf 14429905047) (lf 14429905047)) (node (lf 434221) (lf 1080963973643862070) (lf 434221) (lf 434221)) (node (lf 15906726091) (lf 828753600296828940) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 9003002015344788996178) (lf 3342675) (lf 3342675))) (node (node (lf 10805813393) (lf 1134990677303197720) (lf 10805813393) (lf 10805813393)) (node (lf 1974479) (lf 14965850120) (lf 1974479) (lf 1974479)) (node (lf 16443662515) (lf 101165002424340) (lf 16443662515) (lf 16443662515)) (lf 878287698908119056))) (node (node (node (lf 9740061028098951421958) (lf 981891932693938220) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59926403964941) (lf 8855256902879259574312) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555817045) (lf 14966128708) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245805) (lf 9002812839971183280166) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570224147) (lf 136352529055828) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 8855364991469339918380) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 97861098684424) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 111063023288394) (lf 3195173) (lf 3195173))) (node (node (lf 6107144219) (lf 837748700628860944) (lf 6107144219) (lf 6107144219)) (node (lf 55531042086981) (lf 117653516222540) (lf 55531042086981) (lf 55531042086981)) (node (lf 110016824868412175078228012) (lf 945857086213472268) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473761)) (node (node (lf 88255274414894044026257412) (lf 8855193845887406506012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 102158438002440724053245970) (lf 122604942589964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 990873288056553492) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1135014318145765392)))) (node (node (node (node (lf 1138821) (lf 756694358065217564) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 6863008536317934354460) (lf 12282290311) (lf 12282290311)) (node (lf 64327135043605) (lf 1004413778584485924) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8707610890496253411364) (lf 16577880247) (lf 16577880247))) (node (node (lf 81000833945388945089052676) (lf 138551552344116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11476983951) (lf 8855419032465845207080) (lf 11476983951) (lf 11476983951)) (node (lf 105181121531399715726983244) (lf 1062972122370768988) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105567) (lf 101166478819370) (lf 2105567) (lf 2105567))) (node (node (lf 83417800140907063963435012) (lf 684626311687372816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297257) (lf 1080963973643681844) (lf 136901614297257) (lf 136901614297257)) (node (lf 7449944167) (lf 1062960569982205960) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 1098989367538040900) (lf 3326259) (lf 3326259))) (node (node (lf 121506572230805) (lf 8264843990133075312664) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233317385788735498) (lf 8043744299713359953998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927759) (lf 8707854071681992327180) (lf 7449927759) (lf 7449927759)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 107213658423336) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 1080949679992766492) (lf 101716168335525) (lf 101716168335525)) (node (lf 2040033) (lf 122606955561002) (lf 2040033) (lf 2040033)) (node (lf 16712114361) (lf 990893084097871908) (lf 16712114361) (lf 16712114361))) (node (node (lf 774704907278172292) (lf 1008913531397734458) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583637521) (lf 1135001672419278892) (lf 7583637521) (lf 7583637521)) (node (lf 778319) (lf 101165002031112) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 97863514751026) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 756683907336044560) (lf 3691192343) (lf 3691192343)) (node (lf 102816283967642) (lf 123151745450036) (lf 102816283967642) (lf 102816283967642)) (node (lf 13282196222757368004648) (lf 8707529812508821061644) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342663) (lf 1099008059235991622) (lf 3342663) (lf 3342663))) (node (node (lf 1319067) (lf 9150359763266782461976) (lf 1319067) (lf 1319067)) (node (lf 12249124504285601153036) (lf 9298167939321234718810) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140753663541484) (lf 747678908983590932) (lf 140753663541484) (lf 140753663541484)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 1080971124227833896) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 9150359772062875484200) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510733373595) (lf 14966784070) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 8707809048879858073636) (lf 16846250171) (lf 16846250171))) (node (node (lf 9346855575561) (lf 138551552344140) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 9150422824656682041388) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942183) (lf 765703198936973320) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 115461069619268) (lf 3277077) (lf 3277077))) (node (node (lf 153933305790484) (lf 8855211853688846254096) (lf 153933305790484) (lf 153933305790484)) (node (lf 1024045) (lf 1080966172667117626) (lf 1024045) (lf 1024045)) (node (lf 16846250187) (lf 828755799320117260) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 9003074078436385194076) (lf 3408215) (lf 3408215))) (node (node (lf 303139) (lf 981868287690965016) (lf 303139) (lf 303139)) (node (lf 1843345) (lf 14966128648) (lf 1843345) (lf 1843345)) (node (lf 16846315699) (lf 990893083024130068) (lf 16846315699) (lf 16846315699)) (lf 878296495001272336))) (node (node (node (lf 5033271307) (lf 1080971124496269356) (lf 5033271307) (lf 5033271307)) (node (lf 368653) (lf 8855274917277769089064) (lf 368653) (lf 368653)) (node (lf 51133398294605) (lf 122609640030278) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719069) (lf 101166210678822) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10403094675) (lf 1080981571400237142) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362191382) (lf 1080958476085788716) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1876069) (lf 12348588040) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 115461069799506) (lf 3326245) (lf 3326245))) (node (node (lf 12550643867) (lf 1116971880478769168) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 136347495596108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639725) (lf 1098979473544347660) (lf 139104127639725) (lf 139104127639725)) (lf 3162467)) (node (node (lf 774711505958748292) (lf 6862963500321660567580) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 133605092909203) (lf 1004396185324437524) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 909808495569223700) (lf 139104933028069) (lf 139104933028069)) (lf 774708756306296856)))) (node (node (node (node (lf 1138823) (lf 878304192388087836) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 8855274910680699322396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 65426781003847) (lf 1062972118612672548) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 7748398213060121411620) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017453136398098436) (lf 927848737836482614) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11409866894) (lf 9298239969427482083368) (lf 11409866894) (lf 11409866894)) (node (lf 123709890977949) (lf 1099008066416705644) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 1062942977796112426) (lf 2023663) (lf 2023663))) (node (node (lf 83418980840616371454885892) (lf 8855121781696298680336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136351858475176) (lf 1008908577555300404) (lf 136351858475176) (lf 136351858475176)) (node (lf 7449927751) (lf 1098993765584617480) (lf 7449927751) (lf 7449927751)) (node (lf 3522871) (lf 120953259130948) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682637) (lf 756688303771942936) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173196812426) (lf 981902372551442516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 9003074034455920082956) (lf 16040943823) (lf 16040943823)) (lf 3277173))) (node (node (node (lf 2483134469) (lf 107213658619944) (lf 2483134469) (lf 2483134469)) (node (lf 101166412513444) (lf 9298140883638609985564) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794139) (lf 122606955855914) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 909817289648930852) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 113260637044812) (lf 5301723147) (lf 5301723147)) (node (lf 32439284441139) (lf 819749695819005996) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827023) (lf 81370839941128) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 909824988243640370) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 8043537100045640073232) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 1008926169741606964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449976939) (lf 738667309266403340) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 990902975675990090) (lf 3391821) (lf 3391821))) (node (node (lf 1269911) (lf 981868287690702872) (lf 1269911) (lf 1269911)) (node (lf 43435743043599) (lf 122604941836296) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 9002776801278559600660) (lf 7852679251) (lf 7852679251)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 819749693805658147) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 92364077432872) (lf 1417261) (lf 1417261)) (node (lf 138003407855771) (lf 14966784104) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 9003001990056021557284) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 9731956877) (lf 1008919579315667022) (lf 9731956877) (lf 9731956877)) (node (lf 7852171315) (lf 963864884029259820) (lf 7852171315) (lf 7852171315)) (node (lf 1925349) (lf 945847186716147720) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 134152767569988) (lf 3424537) (lf 3424537))) (node (node (lf 10268893333) (lf 837748699420852240) (lf 10268893333) (lf 10268893333)) (node (lf 11658900732827557789724) (lf 1135009369000935482) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1941613) (lf 765688909446594572) (lf 1941613) (lf 1941613)) (lf 3391835)) (node (node (lf 1351843) (lf 9298140881439586730008) (lf 1351843) (lf 1351843)) (node (lf 1728595) (lf 1004392886252634124) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 81368558632980) (lf 66528306159701) (lf 66528306159701)) (lf 927848735286345744))) (node (node (node (lf 11476770955) (lf 107214866432052) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 1080956277062467624) (lf 7315234853) (lf 7315234853)) (node (lf 51133398229021) (lf 1004418179181199434) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975724) (lf 1062940778772856870) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161207443) (lf 1080983770423492698) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 8855401020266358947884) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258149) (lf 120958627840008) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 1098999267706437724) (lf 3260711) (lf 3260711))) (node (node (lf 12550627467) (lf 1008885487811330064) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 1080981565829988428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127590573) (lf 76972793823244) (lf 139104127590573) (lf 139104127590573)) (lf 3342691)) (node (node (lf 1026915284114751620) (lf 8264916049926136627228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1089988771729391762) (lf 122605479182356) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136355885498596) (lf 945837292588253204) (lf 136355885498596) (lf 136355885498596)) (lf 878304192119652376))))))
set_option maxRecDepth 524288 in
private def p31483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac7f24fe786d63f9a7f7c5d91fdd3f5e1b58fd69f430d8c7d04fdd86d63f727e2c3651f893dfe2508f7e8e9b01343a641fd83be07f20fbc1df03ed07e60ef81f8879712fc1e544638976118a1d0c36b07410e6e1b5839a87330dac1cc4f7d83ca3df21fdc36d07f5087e0f0821e84bb078c12e42d183ca0b4216ac1e505a9100e1b6840287fb0db41fe442f897a10ba7bdc0cb1ef50b660f282d885a7079416942d783ca0b5a1cec36b07390e7e1b5839e88030db4200446b897611aa233c4bb08cd119625d846488d312ec2344f7186d63dc218cc31920c140fe287903ea0630db4818501d83c64072843c5111fe13f2e0f28fcaa10b055c841c76d0dbf1ea436f5081843e1494151507f808a0dda83ec11f20f73fe41bb475b8ee61d6a38dc7a90e3541e62ce85b6a0ef093c19b507582ee068a839c5ef20e30ddc3d0c72f0f413a2607590409b6736cc744506f8db21e82836c5270c7541ae2b9857909e941a60c08130a0cf1a9414e81caa0cb033c065803086ef0d8c1bb5063803a138c05c50618c2639ee0a1830e9b6b1934250868087ff0db41ff4db39b6636d420b8e7a9b67103c2058db2a0bf031c7c9505d881e3c6282dc417081e3c6a82cc4b520ae1d743df87690985415e0b8864507c2112a82ac1d302d5414e3278338a04f409c7208da70812390a263c4b1098d41462cd859909e9413e3b687a78f521e9a826c4b1090e130a825ccad031632fa824c3a5076636327a7ce071e4610347a7504186c6011408e8ff906ed0ffe2ec83fe9443410451083431405411e0ba80a503454116354857d0cfd3a266dd8e89081a3a02821cc0b1926103463943ff820a0ffa820c355068a2b5a81fc04b051602e281ec1b7037e05aa81dccb30316328a81cc1bd038e05aa81bcb5d039a06fc0d3503581f61002819c4bd097210f2818c4bb097a0fea817c5270a4a1a92816c24f06710b160ee82c496bb07340b54a3994720d145ae502b86da03ec1ff50298c9e0cea813d0271b5210146d550278826103472a4fcf8d523f3a812c36d07fd408e3c286c98ece1b22810c64f0679407e0bb81a8a03b156c045825c83ff077c28881fea03709e41318d60a03313f429b501783b601d41235015854240462d285a109e9403e0ed80750499365e80790111afa0e946cb5011a01e40441d18d80a02713f41bb50118752403e6c58d87075e35e2806c7030d99402e0268126970f2e1c5c884731715354611a82291aa14026672822b1a4d401e1d583a71e4140160209000a007076c03c824ca003140c1bc472f8ece1cba36cc7670db13ffe02581f69ffb012c0ff4ffb86c60ec40c68fa11f923fe639886db8e461b6a68dcd1b1a4a102c685421b8d36086c15344c589621312343c0ab014a1a1c02f80309f7b140401c8fbc9fef1404333856e9feb3f7c35386a49fe701e4125470f8f621c3a2b1cff30ac615945c64ff395c615845864ff183be01340fe4fef820a100a7f6c6c30e513fae01d83749fd3012c05c4fe781020e6a7f2c17902ea0e6a7f1c4bd0b1600c40b981ca9fc312c426281930ed61b8e3dc86e29fbf192c32484f483f711d457040b983be07ea05ac0b5002e02e27eec08107393f6e2ab839d073200a432884f49fb3193425086829faf02041cf4fd589421a123b8c7730ee13f4e0248f8d00613f4632b8fcf8b321a927e6c4bb0cb21a927e5c5d9020a0b520d6c5c909ea183c2ff41ab835606dc0d64fc985ca105c075811e9f8f13fc0f64fc58a4601741c14fc383d63f060358fbf8dde1b0e3d986c29f7b075c174827f03dd3eee02c815300d93ee632786a49f6f1aa433e4fb5846607aa7d9c23104c207aa7d8c1d705d209a40f74faf8cce13427d6c0af032a066c0e54fab86ea15bc7d4c72b0f171e8c3c54fa785d23e9633385f08d771aec3cf85f09f4718740a7830e8e731ce43d887269f43141c022841706f13e7e20780ed023d3e7628482ed03dd3e6e08f86d78de61e4c36b4f998dc21dcc3d54f97837606e4152869f06213e4e2ce82a482631934233412b82620064095457180fe02ba2b6c36b1f2513462b884d10ad93e567ca8163024d3e567c681cb02ba049a7c9c55b01160e727c8c65706713e3e26a85349f1b03dc07a81ca8e9b077c11b81f68df31d3437c4f5f897e169c1e54687832a066c05281cb01ea3d7a342c6850d221a1a7afc1e1016200c40ca819b1ebd3dde0f28f768e6b1d9c39a47338f621ce235ac6b50e651e0e399874d8f621e02381c7b10e05001e00380030a86092a0a2c14503951cf635d874c8d731ae43c147158d761c5237dc7b30df51afe35f873c9f171bec3d987049f131ec437c47138e261c1e3d187069f0f077c0ff4f8581f604ba36ac7990da9162e0a4814d0061161e2c584df0b0d3e0e0a5814700613e060a0813f00613dfe326817908cd3df607c82d49ef71a54301c251054517f630184e10bf93de613a827304c23582568c34f06822b44569846f15993dde07c85cf05a93dd60dc81bf03513dce7b98ed9074e3bb27b9c3ab07623b527b8c17502f20e7a7b7cf6f1de20ecc76a4f6f875a0e9c76e4f6d837607040d44f6b8822101477c4f6985f60c820f5c1d703d53d9e46583e1118d3d960bb833a9ec73d8c16f82e91c4d3d8e71e82db1d653d8634b805f1ebf01840e54f5d846e0a527adc049025d) (ReplayFast.packedGroup 6 0x16da88cc0bd2232131a8b0c1392107420c0ab515f8306196423340c3818603140184f618d2a3d84152515d8c1604f417b515b8272181c21251598a160dda8abd157046a08bc71c51579a0208c4665468d8eda1dbc3d387970c521a342d85155898e454438fc71f0ee93f4e03f81e31fa5159e03f80b68ac7159c2b18b08a2a72b148a8c1370c120bda2b3c563177a159c5c5514f8e360bc28a6d145229742043d55149a03a078c235808702fa09742778030a28f053c2175083a106131a8a2c6070c4d450e09b81391581450609b90b2a27f05cc0d14f419b2e1f0478883b31e81040e08180ff039544f6244848b08e228fa89dc1a9203e05d412e51398912122c2418a3aa26f005400f80b6a26b05dc0e5513382ee0cf2886c13d221944c688a8f62a25f05dc814512d8b9e17fa895c4a303a2407a894c1771129449e127833ca24b1c7417a5123819e085c1524fdb896204e47ed84c6a24314342fd511f80ae0822887c5a7221d447614f81c50625446e1ee8ffb01a6169c80e83caa2330f0c88bc7450edd445607c82d0a2274194152511186da0dac232510f81a60a92886c60b05e9442e01081268e8f1b9c3a3510982fa072a883c6df0dc944160b3812aa2030834150829f0d3e4402881c20d054a44060e283109ff7034c7fd50ff86ea026487ec6d30e6143ee35c8728a1f3080412050f782f2127c0d450f589be13b42ff50f38a2207e2164c255059143c63ac876c832704440c950ef839a06a2876c75f0ed52d2e28885fe968f42b41bb496b8d36424a449c96b07b2224a591c755156b1da42634a13842e0b26164803091272d1c4b582af156a031c4498a1314d3073c05580e291272d1c1578ab5056a29a44b5889321d606dc1a2835916462d2c44ac24f2041224e063889511260d145919095049e1a6c14f833d041e05ec84f50eb818e038a874c0a71fc5439e0b981750061438e0bb902082b7131c841815aa1bf1a4c34c8682a18302742b790bd8da61e424b5c96b21820ab455a859d217a2d2c863c6a90afa16da85ed0c7218225ac1568ab5056629a444a889321be02b48738347164642f40dd90e2a1cf167444a889303320d1c591824f217e0a8419e82110ca6195c27a857b20f1437e44a889321be0d1c59150dfa17a06ec86f50e58c9e1a0a871c17720ee42f40d380f920c943863a083c2a1bf05dc83b824f217a068c07c828d009a419286ec6150d49436e329833b21b3174c35250d7809a3e1a86ac53721a71ae437750bd82ee42f2868c0410139433e32b833ca19b193424e8682a197093c84990c98382408236ac6d50ede1312863ca1312d643041568ab506b22d2c862c6a9218715f483c50c192d60ae45a350bf849e1a4434a833d0382424a85ec24f212642ee34d833c828b12f40a250b9824a048c01850b7841a0c440e28f92a16b1df43ac8426a167131c8418158a1630a7c15285a104b942be0f690ad8dee1cc2855c1d3213642a60e2816aa14f19141c2844c8abb094c2ae50a59f060c42851c65908d542862bd84f4a13f02a40518030a13b12b4234509b83a6038a84cc0490161425e329817b059e0cfa84ac0c72127093c151509182860c42847c50f03f142360bc8468836306c4845c593078542260c1865908d142063b884c6a0d3031c1515057818e4002809c64d08d1401e3598726a00b162483c50018b3a0a8a7fdc5a705453fce31f844a9fd71cbc3744fdb8d7a1da27e7c0130dd13f260da877e9f8f141c83945718ee21312057c571015e3ece065829e9f6316741504fad820a176416b4fab802a0084097468780921a1a7d3c0491f593e761b18faa8f8f078484047c58a123e9a3e1c4b320ad1f061d690068f7f0ecc80247bd8076404a3dcc64b1f9d1ede1b190008f670d8c7f547b1808a3fea3d4c5491fe51e8e0218f9c8f3314247d8477383ae3f1a3b3c36b1fb51c960228fc88e4713fc7d9424983b60922126c1db0499092e0ed824a872f0d9c1cb438386ca0e0a104c1d9041108160ec8204840f0764103420383b2080a105c1d904150e4e1b3839283db075c0f641e983ae07a2123c1db048d07be0eb81ee858f0774163437586c60dd21b9c36306e50de61b1837887df0da41f7437f86ca0dfa1c0c36507010fb61b483ec889b12cc22643c3896e0f0a373c7250dcd1c7e392871e836b1dcc0da46e18ee61b8237bc7230ded1b4e39186d28d971c8c36547178e461c5a009c76700251b463b386d08f2f1e643cb47458f321d123a9c7a90ea51d663d487588f3f1ee43db475f8f721d7a39fc7b90e7d1dee3df877a8d7b1efc35e475d8f7e1d723aac7bf0ea91d063df87408e331efc38c47938f261e7a3b2c7930ec91d8e3d187628e1b1e8c38646cf8f461b3a385c7b30e15191e3d886468eef1ec43bb46b38f621aca3a4c7b10e911a3e3e2868e8f5f1f04347477f8f8e1a3a3bec7c30d1d1dee3de868e8c8f1ebc32344db8ef6136a3bcc77909b51dde3bb84da8dd71dfc26d46e98efa136a0dac6e903691b9e37581b48dcb1b9c0da46bd8dca06d2009c6bd00251ade35b80128d671acc009444b8966112a211c4b50845109625a8424884f12d421343c1896e0f021e2c4b707890e561b3839487e30da41f85061897641a2098c4bb026140d61b690349ffb077c7fe4fff83be3ffa801c5492005086e067821a9fcb)) (q (ReplayFast.packedGroup 6 0xb5a4e5c9cb13a3495464d49cb831631bc01e80ed06d210345b587be8843014435943bf8842107c1df83bd1f9126fe9308c8e932712ec4c984b9137e197425249c781da41ec08c49bf937e264c48e869d0d2e12e425d84a5139e272c4e383e1191e40c42e6867e939f326c63780c1a4ea0e9464240bf817e030435949bf939e264c25d89bf13be19ec64e8c6f24c2275c2058c8e937f495464289cf123a12fc93089bf07c2323a4e7c4bb097e495464289d113be27541c289ce93a3301c92a8c85132612ec25f867b193a31bc20b89d7137f271c1c289d0932712e425d8c95132626fc64a899306a62e5a4f1c5111ff926fe4ef89bf13c52e5e25c84bb22ed26ee25e84bb24b926561d8837893271a7434b81bd03861a0c4dd8993132a06a40249193183a0b6c627899781f204b24cac12b1327325425c81bd038612ec60381a7031e265c4c98994972b41bc2f849c18d3a1a5c341499388e2264a4dfc46f13b526ee64a84b9097627044df847113752e062e7860096f7464c60e41ff809a07fa48ec91d18bd2dae7fc8118923b12e425e84bb097e24745cc8bb116fa0e14642927518dd247648e84bf097a12ec5bd8b6b172e11c40b38c07097a12fc21d84c518de2e5493b8b9a96f724745cf8167097612f45bd8c07087631bc5b78b8108de49ca5cfc4bd0976059c21d8c0718de49d4642838507462e7c9398bb2a4ef105c8b25275897612fc7f3925517de0ecc64d5273882e2776315904f0989274e20b840d193a499464749c98d9e1b1248ec9c917de24745eb49c9897e12f44e984bb13ba3f9c4e483851909247604681c9097a06f407180db123949b601a80db04e6497e8d78070a4b3143c7f8517b97de13f492f925917ba011493383770e521ae48bd8621008a499c1bb87310d961b6c819815324da2fcc1759041001601b45df526d8a1a17f42ff867b0b9a173c5f68beb17c2063c07682dd023d49665f7927324da49845f5925f09fa49d492c86cb0e621e1c1bb917b080a18848c38beca4eb12e40de81c3097604ac0d4867b094949ce9308beb17de497c27e84b9097a2fcc936840b06ee1cc439486cb0d7249648bd92718c4210f2930c4bd09764982937c0f9201549b601d8bbea4d703ac820926982a640ca933c417081a2fcc5f592658b9a40c2931c1a3094d498607d83fca4bf08d45df525d86da3fba92dc7290d721cc4365851b00b214d4158806aa4b3054c5df91d117cd495e28790d6a4ab12ec25f92538a9e0e628bdd17b17cd494651d84731465493e32c8183067947d62a086418a0647d22e2c5c50c820b1a926c1e103be08ea261c4b1090a1784261924ba09e189a7dcc6a91f71492618a8310a48f43ec29a524582064092921c2352379490602e8206a3e301dc1d591f0a47f48fc17182e5196148fe65a82ed19913e6e13e8f9aa4770f7c236923aa3531424174827d235207ba91ec64d08c548ee231844107562dc291cc44116e148de2a88584a46b13a410f4f9b85ce062c7cd81eea467153c1ce52318ab60e7a917c153087948b603b83ad013148ae0b48161039548a625281790959489e25284ad244b05e4235522385d217c2910c51b00b20e0290fc2fb043d4876327867ea437147488f52198a3614da90bc2fb05a94856044808b0679451e30e9146a427011c0f75211807e00e4654425584aa05fc19b46fd840e0aec38686fca41f0124097920d804e02da905c0270165482628485c103da0b1438786ec8b8f03cc2e383f0a40f14343005205874a15042b75203801e0b1a900c6370bfd47fe31b85fc8e2f0b1c38b86ea8e431c3c39051fd86b22b628e7c4df239d47ee7c48206a3f3007c05951f78032009c05851f586f23ea42b54fa5881e16fc7d251f3850207aa8f8c441072947be03590230a6947b63c08534a3d7146c29a51e98b9a40928f3cfed06ed47960238b4703d5478e01d83771fda01aa8e5c0472395478611a806ca3bf10d481251dd89ce16228edc4e70b01476628685f909da16028ebc139228a3e667cc8156a3ab16a429a51d38a9e3f72744c4171d11474602c806ca39f13b42fd518182a64602366c0db0d661b3404a51cd802a008409651cb968e07b28dfc04506ee46fc3944773a3821dca8e4c0750131471e13a81eaa38b1cbc1ba51c380d607ac1588534a383146c37791bf8d7246f62d78534a3771d6c3bf51b980720b8c3b951b7a1a614d28dac5430eed46ce11b8ff0a103420438e50d589fe43543b951b19f7e01b28d7cfbf03d5460e07582e1230546b62a78fd6a357007c05851a98dea1b4404e51a7889e3f5a8d2c41706ed468e2e685f8a343153c2c0519f8f1615a28cec003000a093438982c6a337098c1948ad8a3331e2427c91978b5e15aa8cac5cf05a5464e287828b1ff92c961a28b24a32301d404e4f9d8a063e728c7c3d11fb9463626484aca01f0ca42a1900ea31718dc190518983423d6a8c3c67b0bf9461650383471429460e08e86d70ee546063108320a2ff146c02c8382a2fb047436b81eca2f7146c80c517981f604b28bbc9c1137e11cc4e250358b9a40d28bac167063945ce28881fca2e3011c1b9916fa15a07aa8b6c1e303c20a821fbc3f7085d45ae1f0838508ee3ce286cc6ad0b6d175e2eb90d88c0700c48328602a2d30a8c152825322cf084427a5165a09e18aa8b1c6930d3e) (ReplayFast.packedGroup 6 0x1dfc3ad8771088212e425d84bf07da0fc409d80f1084e131c1df8b9c8cbf31cc9308c69080e16fc06084fb095e2dbc60981d70cbe13545b4879d0d7208c429b465f880e11042df84fb06ce47c439d86bf0f261cf437485eb07da0fc428b85190a36197c09d90b496df13ec20384410b7e0d9c2578b6f07da0fc4008813b16fa47c439d86bf0f261ba42f585170a32146c32f90b496fb15042a48c71170630da5b7c7490f362da633485ea944f498464643eb86ba0faa461c4b9097e478c29a80d50b520f721f5c3eb008231aa1f5cc9924c2323406084fb190201dc4618bd718d6102c1d384bd097612fc5b78b7116d20de41f5838d144e1c9a461c07706ce32640608c97075a498464684fb097a12ec6358bd508161ecc5b78b7111862df43934bd783ae076c60d8c3d1707143c14390d696ff146c63c435d81822f5c6038bef06ba31aa5bec3eb0d6631e402c8bd4944f1ccc1b38a2707250d761d38041018213f49328c8d00ee0d9c25e84bb097e0d745b78b7116d2230c1bc83eb0e4e289e359837d18f10d761d380410182499464680770d461a5c25e835d192e289c1f085af0b6e2dfa513c54109fa0e54399872706e90d769328c8d189e317c2ee808d037a070c25d855f191e289c1ae8b88944f12e425e81bd038611141f08b7d170619b43dd8771209a06a4513435d835228a41ae8b28991f15f4642c1c9097206f425f8c6f81c60f7262fc4bd09762b841f08ade989f097c0ff827d18352fbe603807724ca1a741d58c4f09fa010462f8bef06ea1cc43698bb3013a097c0ff827d18312ece25c84bb08f62eca5f7c3ab011a2fba62fc4052475313e1d59265011a1a7425c81bd038612ec634844124762e1424381a9145130fe369873106e9160e2a88582980f49940468c7f1902319c1d8840517df12e40de81c309762dc45b98475035228925ebd265011a06f40e184bb180a30040d28c0308822f5c519840517f92f5e6008c0524ca300c22083ab0d3a48ec25c84bb1767121c5c245c78882171a5d8c0f905ad2db616d8c2d18b2312417d8f7693bf142c90949d3897612fc7f349cb834e02d24dfc4bb097e2db20c6c7a70ef9062625c84bb0cf612aa060c0c1097212f40c68153087a18dc62f40c1897212f425d8c9d031231bc93a85070182321464d83a3074e32545f789bf094e12940c381a10cba301c02289df13a2323c1b68fef2062313c2dc89ca93a316fc5ca8f9e831331bc64e89bf031200ec5eb49cf82a624723dbd04f0c5106260c68153123a0622140c0f9009a04b20c4cc9d050216fc0c4850706f21cb43c985eb0f6e19745b58c948f6f110433289d119090a0664e850706f21cb43c987270e1e1cc425e84bb191e0db47f78c4f0502498460342818b821b6c28382e50e4a03ac2f8834d058d062664e850706f21cb43c987310db61c9c3878363031a12f425d8281191e0db47f78c4f03ba17043db8c9524c2301c172872501d617bc0c482c5139e12342f849cf897212f425784bb097e2ec45ce813d22b602fc372c7590dc91ede64e872d0f261cc436d85070f6e197425e84bb06da3fbc62784b924c212a460381870e491ede64e84bd09760db47f78c4f0b8206340a984b924e217aa140cc9d0a0e0de439387490b7e0fb41f880ed05021eda48ec62120651ede0c684b909762e8c09c8497a10a1312140cc9d0a0e0de439387490b7e0fc4076818d07da1cb4334876522c2125a0c6c18d191e24745d9418d923a32540c68281190a31bc1d284bd09760db47f78c4f24c2301c022841301d61edc39886db031e04624dfc417081626fc603491d831a0a046428c6f074a157c48e869d0d2e12e425d84a5094e061c4e78bef0342301c33f804513a649943db8b71191e1cc41f586db0231273e25d84b9094e12940c68c6f0a060a0464285410abe01dc0208283139d307634e8697097212ec33f84a496f713748ee49df85da2dea0c6c4bd09760634647836d1fde49841fe903124ca313c60380e50b72327417289cb192a105463785072081272e17284b90976272c25284a718de19740c385070be241bc392418d831a2fbc25c84bb183a32742df89df192a12942538c6f0cba061c0d085070816301c1758045172a04824efcc1d193a0a046428441080e277a60ecc9b13262ece64a8281190a11044ef840518dd277e1408c8509762dc41d18c6e831b326c1408c85097606344c98c95075631bc9328c8f088210145b849938cf62daa0c6c993031a32544ef8b9a973f0e9c1bc4b9b811a2e5e25c81bd038612ec93149cb882e31ba0c6c9cb0319277e0b38c5e939700f44e58c06831b32740c689cb850232749308c8f080e321434e923a831b301c6378415031a0a0464283ab0f623e84627873113761b6c64780ed023127061bc90ad24250a061408c8f097a12ec25f839b0732009c2768402850312ec25f82811fce2fba140c1bd0386023414081a924aa326c1408c951382247425d866b032228ec1f08a3e938349544e082819396301c92a828116d6275c046869d0d2e19fc14881fe8503275c61f807524aa326c2a1808d097212ec60e8505050200fc14989df172e129c4e7c65d1936061c4e790c0972f326c14089df16d712e425d84a493bf326c046869d0d2e06f40e18c950d0606a433581911409275e25d84bf0116156c1d049d58b9e))) (q (q (ReplayFast.packedGroup 6 0x11c1c584e10e2e26fc1bb4717881640c4601438b97ea011c60588d5097646b4600836709fe075c07884bd15d60dd41bb840b18060db47f783fd17f20394174838b0ef21c5c35c832915690e2e25d84bf07160e1c5994aeb897646b4600836709fe075c07887270e521ddc35c8549156b2fdc518c4ff01e21544144823123aa16124dfc7310dee08c417481ec932b12ec25f808107411b3e2218bf500222f740608bfd097612fc3678fe718011b3e27f8047074a0dd439886f70462471a221c74d01821b3c221919318122ff4288804b0d461a7434b81c3097612fc7f38c01074a3e1c14285b7067a16bc4c3cb5706822cb2221c74d0d9e110c8c98c088887157c60e844291ab12f425d85bf0b82300c92e8bf88e9b110c367873b834212e425d84a68e0f19fc25546cf888600445ee86cf06ba3072367cbe30d46072428891b305491b160ed84f92369110e34e869708861a0c36284430d9e1c1c2fe81ff08761a8c0e481bd038604ac151828503511c1e3838c9f0cd63262383c6690cce325a367c6c50886004406086a30d3a1a5c0e185b70e761c1c3678bed192e0a142d7833d16ca0d045a447078d46072425d8bb90b5e2fc414282a28d9f1c1c2d78bf113a649843674707897212ec383473b8d461a5c2db80c10e761d342d78c608e9b317425c84bb17721c1e3838bbc8e771a8c0e4874d05491c1e2388b868d9f32242208c908d8b30142218c0900222f7406086a30d3a1a5c25c84bb097e3f9c60083a90d0616dc2d78b86888700448c9835da2f62f92008c01113ae1a8c0e482a284e7146c63d413b804e049a06bc543232d004606084b90976004406b835d007e04ec13983ed0dea1b443628c89094e01dc0c3844301391b1606084ff007e09cc1f686ef0d7208c42d786c501de14d2362c3ad0a8201dc39d413b811a072425c81bd097e31bc06083ed0de61e4c37a872f007e13fc93084b90976264c25384a5030e19742be86c5027631fc64585bf0816488a362c3ed0dda09cc01f84ff03ae12ec25f8c6718d21e74639836700ee16fc3bb91a907160e1c575454581f2049a1f6c03f09fe09cc11881ea86bb0d74020803517990d7600880d70a8a0d7413b8c8900ee498464880c107da02340e484bd037a12ec5ec80e3046a036c49e893f07c224ea1f6c4b9097608845ec80db07da01ac36286cf0e8e02521aec27706ba235226dc1db0a92136c38387a891ab0234642466581aa0f721aec01101ae19942ee926116d615f42bc835d21ae035a332c0d700221a8c34b86650b6e264c6108b6b0afa495a3a7c37921fa0272332c01101ae15143a782770cca264c645466591aa0e9c33248d5932631ca332c0c109fa04ec39886d30cc91d3e0608c89183e327c03b81ff04be31c41d38bd909fa036c87f454581ae004406086a30d2e157c2db8545075a150403b84f9097212ec13d91970f1e1b443a74545a4c202340e484bd037a12ec63f85af01c62f4406d85448e9f02743a3c187094d1ce61d6854100ee12e425d87310e561b4c39c473b897212ec37a86f10da21ce63c5809d0ade061c32e84a88dd314743744665897212ec25f84a707ba061c06a809e8a8b26044c383e11309110e1d38c70884713fc7da43ed80b231ea1f5c6090ef50e562a8825c8727146c60a435d9826308460c8c1708160e9c56e413b874e0dd206bcb9b0021016e0d184a8802303041ae80111802302c6028bfd011a06f40e181a500b6302c6028bfd08220eac25d8b7080b703c420884fb0082265439687930e4e1ad41b384bd095e12ec220844318060db47f78bf903ba170406b86230eee15141c6877f0eb604ec211842500b60e0209dc4b9097a12fc5cc8475146103c628d8bfe81af17045b4409782ce40ca008c3eb06ba030434e869724c200441b184fd00820ec404b80d718fe322c20285bf06f21c9c077877703ae076c60b8c3b170619f4644866511a903be28d8c7481af0ec402080c109fa0d8c93084af00ee03c464980d708221ef439387310e521ad439986cb0d720e541c98443046a31dc28d8059077a03bc1c140f18762010420291f10e720de206bd26117a5025e1f5835d0022030493080d718fe324c03b8bd301b6025a077c53700da188c8dd915a812f0ec4208804109fa0de439886d30322025a06bc4d909aa0fac1ae80110762010406084fd095e10141bc87270e621d24369813b19162f441f683f1001e002c07780f1137e165439d8c2d0e7a035c8f180990466097c60b874d18b11cf63a383c28e771c9c7c486be87db0ec402084fd080a0de439386b507da488463a46e980ae1afe116820687db0ec420284af07da165432183b1008213f420283790e5a1e4c26c84730bd6188c3bd8ab487db12e45b9413b87d60d7400883b10082030427e840506f21c9c3a484d909aa15042a4844107da0fc4005813b193e31045c18c2117b61ca435c87310d96010411986bf23ae01b235fc4fd046614da09dc35d07d6004420284d90762010406084fd06f21c9c3a4872d0f2604ec5b4465f80ca025a09dc0c10c46136409d4011a4c203046338c7318d213ec2df84070cbe1e7400885410a921d3c6388c371706304a008c44106ce47c439d86bf0e7a1ba400883f08f3b146c632474f8182188c01f84070b7e13ec5e6823302761d3c37b827303d504ee2a284af0a8e) (ReplayFast.packedGroup 6 0x40cc372c637184d0d6e32e83911852145c27e83770e4e1d242968623185e0fc439c8c350e561e2c3ce8c310dca19ec6168c3306b648123cec391097211d423f8b728e730e44614851709fa0ddc39687930c4630bc29685bf05d617be82089cf0bdd1b96077836500aa275c92a8c230d8a30ca311cc29097a12ec1b68fef184a14b41c884b909fa145c9329031186a16e4172907320821884917452d897a12ec07680eb185e49746124517808a011c2218c0c8723145c17383910a2e010c27f80ef097212f42968bcd04662df437a8c550d9218dc91791d08a5b499402184ff097212f42068bd318b608cc5be86370dea10f43648fba8723145c02180ef00aa12f425d84bf0a5a31cc176840f18d20ff481880e5004e16e427683a118ce0e445e6452d8a2e010c08480ef00aa12f425d84bf082e410c1b68fef07fa40c462980e5004e16e427682e10742322c5ed839189fe075c1b2805916fa1bb435a86b30eee0e4491045178a2e14b43118c13082e3082311c109097a12ec54586e5082e410c3118c348dcb12f425d8c2918d2188e11b83fd206200642a4c4e103f914b628b926518d2306461784fd18b649942098c8d0a22011425d84bf0c6e08dc26b85fd03fa07e4276867b002e012c12f8c910742499c63f83b30e720dd228bc1090d2e06f40e1840d0812103c6098c2918e631ac2888c550c6e08dc26b85fd03fa173c33d804b188a0b745f281a320f2224c0c589e70a66284226bc51124010b1691087350de905be34b84b9097a1a8481c854881df03bc27e8c6481df03bc60a844302de145c632416f98ca0d8c5e787bd0e521ae402a84b9097a05bc21e8621046a40620b7c363179e1ef439886db185603bc60a844302de00dc08481532072410408c8237058a0bac63e42c581de3054221851103fa012c0c58be681df2f3c02a84ff0466135c63b82c518fa09d463d852d00222f9c0778c568a5b16fc01c816f05da103c0f6917d0de6054c3c9891d0bdd09d601c84ff248609d43c386f708450b16162838b156a315a162c4d718ee0b142068c64858b315c1628bcf046605bc01c84ff05ce45f226bc4d724ca31f226bc4bd09760db47f78c4709ae14b420b8c648a5b2f3c11991b90de61e4c171803902de482437786b90dda1c3c2e084ff00aa12bc2f785f12306188c8a885c50e361df42d6853489af49841c5439381f204ba0b7c0ed01d605bc63b85d9188d0b160a98b8284e70bec18f416f897a12ec07280ed080631da078c40d173d015628d8bcf058a146c02a8c7d01e2110c174839281e3146c02a8c7d05d60b1202ac51b16da2ad407886370f3a00ec28c84cf09ae135425c84bd095e49942fe843d18ee19740a9840d01da0ddc39387310e561d2436d86cb0f160fbc1f8811902de015411082330a5a14bc1c98bad0a2207e412f857d0ad209ca02ac06d00aa014c3728426970712e425e8b7f8c6e10f2162c2c50f392df611981ec858b146c5bf82c50a2f105c2068c7d24ca31da162cb7f008a133c5b6851b0a3a145c63e863706ee1cc437b87270e1e135c28a8c2b058a49ac62385cf05aa224c010852f043e07b411b8392858b0bbc17d8c4701d60b1228bcb7f008a2df41c9851b0a3a2db428c8517099e135c839852f185601141bb872d0f2617c483984af046e19843be871b1706311c17982fb14b52e0e02283770e4e1c3c07582c522a241025bec4cf09ae2df25bfc51b16da133c26b844307160e4c9308ab5008e31dc63e840b16fb41cc1bb852f215d2dbe0d084a696db146c62b4aeb840a1a0a545c6970d4218ec3ccc4b9097a042481c843c8dd7090c10f45498c7610f2077c4bb235a03bc54582050d3a070c3cc80c118fa110c27d8c1518ea311c61c81d706ce17042a486eb0dee2f3c11991b881df2a2c10284430022030428d839318fa2f9c060869d038603bc3ccc551051201fc19d825c81df146c62382e3097646b407784d709aa30e403c832904d209348ce87030dda1e62545ca8b07160bec88a80110d3a070c19e8aeb06b92da67c486c096cb089c1198bc4966713b4270858895d701fc02480f903ca0bec7be84f10062083c8ba437383b6098c3d442058716110c00880c1097649841028c1917be46b44c98c171826306c27e83a3080a0dcc39387490b8e303c38b8f7705f62a2e35181c905491c5e2218c10840b0e2c1028993156a3172102c717018213fc1c5801109760d748d68a95151603bc6338047080a0ddc3938f8916da089c16d8c491eee0bbc1024a95a4c22ad462d4a8b8716110c06084b9097611041188ab504862a2c53d848315292ad631b8096937f0b6c62147378d961cda38bc0c10e2e26fc31084ff0f3a08c429b87870dee09c40f449bf8e2e188400880c1097645ec8d68231137d28c61d19238937f011c27f81ed0dea1bbc39786b906ea14dc077899307462dfa38bc7170d9e31940608bcd007213fc0f686f50d9240cc7dd8bcc8e2f1b3c06084ff0716498400884bb008e45ec0f691ad0dea1b24397837506ee264c38b840518f240cc0a991d117a91c5e64683a318fd1b3e11880c08717110c00880c117ba2fd43678c090e2e0e2a46ac2fb05a51c5e27f8bfd008e1c5c39486b90e621bdc2868a310e462fda38bc4bb235a30041ba83a3132630121c5cc0b00222f743678c090182110c5fa84ff17fa)) (q (ReplayFast.packedGroup 6 0x30961a98a42984729641a38a4702ee2e9260fc70f058d307611a8cd2982b17dc33f4c0d855230261ab8a9e980f170407582c69803138434d829917ff2e6c19e82fb02020b525fbc357069e2d225f7d24706e92f9e34d86950a2219fc5f0cba116212f764458bd78e4e2f167c486e8977b09e413b8d4a977301340fb4bb3818e2eb60e780e2974b29641ac89e497430d4c5594b9f80ae47ec3934b9da1f62c8a5cdc69b05320ce25cccb11068e2b525c3c4e109ba0bec90f802105b11a1e0f0868693a3103c4e84b83a4ca4912301d16d0c052df6808916894270794509449b880a126a5b6c46f20b103c602280f096cb08bc9364b6185d63e9259ec3a523e92c8e27c9242959f140c8e045fb820217ea224c50b08912a5627f8b7c951700fc8f94a8989fa41fa542c503240928c6136900e941f033c7b04a0d82e2429a461c50b1185202e137880a884700e421149cf89222eca4e0c22d243526fe0a19248932b011c90843f78c2a0fda4c9c1d121ed1efe1b187be8f7b0d8c3de47a983b61ea23d1c1d70f451d36084874c923b12ec7bf48c3808e0dd2445c4fd0f65211667d83a519ed202e03a854304952026227839e8f5b3e34097479d8c120bd23ccc24f249d1dce03f807b05451d8e262911707891d2e013801901c2067c058473982f2119a372c411082e380a321c51d040d188e3118ecf05da3722311c2e305c2382a2fdc1c30b8f175c16b45c39012202c27a449b874611042e3849b0ec61d2a2cfc3e108f637f229ec341068a283a296c341068a283228bc55b011612841cf44af8b3e13d2254c0bd0b260f1222bc08908ae0e7a224c0471381107e03f825c87d312ec88443e7839a42ac05380a11f0205aa1c9cacf055e2d821c7c2af057225521adcc8b13ae3102139cb2322b5063617682e5181d062614480b2801b00341398c71040a00340c68c1309fe4994634839101da010c0c48f9b17c90626006818d18264994634827318e214340c4804301da0e4427f81d701de01545e6805906b61b04376878123850d6e0778059097646b4633835b03c20d9435a874924421acc03c838f071230dc1f888cb14f615442dc916684e700340c68c1300aa09d45e6418f887617fa0c6c44307220624006835b18aa110c08e823700962f9408481bd0386068c0c589ec8313003411a8bcc8233494451a400d8312063c55a838b01da0e4431b818d044200341ad8273008a13f41bb87310db608841928153208204640c582dd17c1063e1c9818d801a13f40c68047031e2f8c008839106ee1cc437b83ec831f0634023800d09fa2ad41c5839106ee1cc437b818f07da2efa0c7c18d008e13f40778ab507160e441bb87310dee015439486b90a6a07ac02c82b123c5063600680ef09fa06345ef8443072201145df83770e621ca436586b9031d06360088391031a015427e8011007a0ddc39486b90a6e18843cc418d81de015427e8011007a0e441bb87290d7214dc29a87310d961c9c3a486b5031203b42ee84af031a2f0c02c922123a20e0c8f1859302aa107c8a280bd0f4a1eb4373877b0892170c1f8418d81de015427e8011007a0e441bb87290d7214dc29a8727031203b42ee835b06ca08dc1f384bd095e12fc5428a890b26107c0c6914487cf1d242e183f10c8621143bb418f80aa14dc310926923a1062600680ef09fa49942ee805517d6004401e839106ee1c9c39887290d6a1b2c35c81890a6e2f4c02c91d10706456c8a287550f490626932823517a50036077800d031201141c8926517a613f41bb87290d72015402c82351185062654a838a801b00340c4838b040a2ad4630418987d200340c4818f0462307a0c7c39107d2063c1f3899318350f9e25d91ad1462305a0c7c00d07d208c40c4c04509fa0e441bb87290d721cb43b287310dee1b6c02a84bb0a6e188425491ad0a1a06241f385cf0bf6197433d82e7031d12a607784fd008a0e441bb87310dee307c0f5925b17b1063e60b8c1b031e11041d1849a831303b408f81ed030e06240c743e9801a0d6c025811d2326318208ec51107d100361ad800d023a144402583e9846e07f208ec00d156a0e2c0768ab50716011427e839106ee1ca435c87310db618dc25c84bd07d20f9c917811c87d313f41ad805505f60c7c11091bc831f063c60d43e785ba0b9c607400d801a0e4e11a8bca801b13f402a800d08860e448df400d801a304427e804706ee1cc437b91c6801b03bc1c8840507160f9c0068c1118ba01240d08393137d0f9e01d80471785003620284fd06ca015425d83e909521ad41f38777001a0e0c1f0888a87cf12f425d83e307ce2cf2254c4b909761bb40f68b6f18350fa627e853d0a8226543b98c1686b70d6c1c59261185e12a41f48c35081630a2254c35b0716110c60684a924c230bc27f8623186a14b42df81531852145c48e90728c470d6c1f4838a8a5b0d6c1c58443181a12a46138167137912a61f482e918690fa655a8c2686b703bc1c88c2909fa145c1bb87310d961ce461a835b0b722a2c1f486210bfe14446068bc516ca47421f4c39106b61ce461a8623185e12f425d86e517420fa45d2435b8e7230d41c88c2909fa14b41ad89cf20810d6e1c88c290a2e13f41bb87270e9214b43118c2f07e21cc436d84b909762a2c08c81870f3a0d6c2548c3095171ce461a89cf82a6) (ReplayFast.packedGroup 6 0x1c6c3d3879d02ae0b943134e7f8d8201aa73ccde70dca382a736c609026e3f22709c2b5148536f61d287b29b733e2c10347358e021cd47e24d8b8e3645726b2c439086e0c826aac037199933ce15a899c99830ad45224c9d838a3e0464dc07f053d245615c8914992b131c0899084991f08041069152990b1c0c3d441279f1a049a63fc2b9129131f615c895098f707140714c6fa04601aa61cc2b514ad308e2d383dc92b30ae44ac4bff95562bec2f18af891ab0ae44ad43718206100a14dc235201107d614d827906e20a6c0fa88d51c712e861068310937f08344df48d58d2a1a6c288867f174223545884ba18d362e846118ab715b20d445028c1d22652e8628888d58cce3c0a0fac1f504f223542888e450d361a545d08b110d062acc5ff8c7b06a2280428b8c3915c9311e08989fa91ab311c0fa8c6f11a928c61e3856c91ab14447228d4900820ecc13c84e119a208f406d8c0111aa0a647168e21239240345184c6f988e07d428882791c8a137c6168e51074a08f45538c0106822b2a623c1f50a2209e472284df188e35241d98be6988f30b45f38c39874a3942614c2b9129907d60fa8512813f1824314409b8136390c1d48e3e81370e941d78e4e8007027c001809a8f2f00ec3cb4c23856a2962606c2b9056a24c25f3c2b5149107d613c81f48f2f01ac7f687b283eb1a6c34a867f17ce1e5c0fa8c0d156e2b6415c835112b6281406381cf188e038a606c79703ea2b6415c8c0c8f2f09e461382b517c11e5674882291a510a6e1b8879505363c023cac5111cc10a6e1b88797053639822d8c5b10c521e9c3ca42fd818e0a7a14dc69b0d2a19fc26f81f51eb20a6c13b82631b363aa4623841e853707d411b84e10d361a8c5f38ad9057230e414d8c0d156e256c1a882eb05be28147048ecd02ee073c7be82fd039530361a98949188e31ba3cbc69b0d2a19fc606879698130ffc235479786e23024730476f8ede1e5c2d84c098d361a5433f8bb91eb238241758c2915652f7674782291a4d0dc61b88bdd04f216bc6048511184608ec5ff8ab3053231ea63ac3531621308e288915714a930262d786950d3619fc588866717ce38f25eec37117ba144471d4bdd97ba0dc41318c091d36307614c82409813098c34d86950cfe0abc6048c2305323a6a5fbc2af15392f761b88e3b0a222f7412086950d3619fc56c8bf706a630725fbc69b156e0d6414c913313e52f7634a85110d3619fc5ee8bf71846295415c8e791dba2da46814c1d86a2281414c913295b330741a9834115b1308e1158e7897ef144434a869b0cfe0a6419e8c23046a340a5eecb99056a29641a38a4686e30dc45ee82790b5e2fdc63a8bfe98f71a6c899835114012fde2d78be697bb0dc45ee8bf70a22098c7118c2b853208f25fbcbdd06e21a6c34a867f0a26088411b81f51856311c13b8bf71aa6360465782b116d130ae11b822109be09dc1318bf7056230ac20f8d531b022da46574c2b9cd23a7c5b48cec97bb0dc45ee8c2b18eb300411e4c5f80fe02ca615cbdd047a391c27084df0d361a8c34a82991c462354717832918562a94565868305ba36bc6248d4b074e394c1e38457073a0e6414e8017004e12847ca4c498342483a615cc1d06a6466a5ffcab306822b525eec4df0d361a54288823703ea19fc6158c5f1892311c5ee8d0f1a2e32bc1d38bfe97bb07d4288823717ce30ac62f869b0d2a19fc62384df1892138463a8bdd1e52360478a82df05d600d406d80771d7237a47be80f905de0c544e0900b0e02061c368809497bb015c2708bdd18ae0b7c1758c7b074e359469b8f7d01f20c540964c7b8442138427b8d8b1d8237e406d8f7d23c60c5c63bc5e90bce2c4a63acab705722524637c0c701c60d640e789f2836f06dc0e080e298af3ca47a483a71b3d311e270869b0d46311c03f80b701660a6c0bb80e118ad317e34d86950cfe138460e8c5f18ee31bc63d8c7518fa0e9c79482df05d63ae45d88de898fb367c16f82eb1aca2ec469b4c7b9a560b7c1758cf31762330263bc4df078e40747d9839c98eb138426f841f185a31bc63a8eab05be0bac74a8bb11b7931d61b98f8b0dd131be7a482df05d63b045d88df898bf2ba41a58aca98571a6c34a867f09c2137c3518e931cfe2ffc6158c491d0a0e9c1d18d531d1a311c03f80b7053605dc0cf8c57867644d417e8c4f81fa0b52623c33d226605fc05b4c2b983a0b7c1758e6d176236e260ecab7068e2a925ffcae906a62a9a1b8cc2b06e216bc5ff822b185e09e426f8ab306822b546008e11074a31247094bff84f229521b8cc2b183a30ac27b837104c6388c14c8e170a3a391c66986e916d23e2415891ec96d300ec02b86e916d201aa1b8cc2b09be1a6c34a8a49184e1a0c5268a431c8e0dc45ff8e170682291c61c8c491ca60e9c6a58c4719a5312634d83c7242a0e72623c0571492169c3748a4b0ada1c0472986c9070a01ac52880d5094202d261cc33d03820a7a5ffc4e10d360a647118bff170e291c1948e2e9867073c0d14c2f85522b92615c69b0d2a144433f8c2b0b5e09e46138ae516222e64115866718023a041d98fff1aa930b61e38fdc98571a6c34a85110cfe30ac606c2af181930ae34d86950a2219fc5dc8c27045630ac5cc8c011d2636e41758ab298571a6c34a85110cfe30a615a8c2794b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a460d78fe09b7b39141178d0c99e704cc60683d7055e04cc60680070a1a169c15a8a4b14a62f9c2c3855f0d361a54263876b0e7e1a042368cf313ca073c6da90eb14a202341c283b699e70abc67946c3826e1e7235bc06b0d861ada6adc46908c605f48124ce5814e02847cf4ad3869e3a12099cad30266001c287823d0532161c67290e3069e0d0c5904ce9869e2c5a672c34f18030d545084ad3855e04ca178c6231b5904ce00381330b4e14341ee85870d361a54178439388722452178c4c90d0104ce1eb80070a1e08f410682010486161c569831b086604cc56189b315622bf457a813722ba044c38e86e102ad04ce003850f047a083410082430a1a1a6c35186950d3e131c3b6868118021c6c67281cf21d606648338133157245741788aad057e0e4a672cc8522ba14b41c94c87a1024572569c50f047a090c56988930682300456b4ad3990e2ac41a08c0115a5321e100858d0962131c3b6876918021c6c3d38c8715732a8c1a08ab8990f18243bd82f30c4e0b7c1968aa4990b2a8c1a889f483eb129c340400783ea09c4003403f807e47aa60ac05915e331bc8f54a218662072a07fc23d15e2090a003c4e503ea079c07f8243047a3054272800701fe07d464381e7048608f410083d7144226cc5858315086a2b0c5588afd190a2bd2510c243047a1a6c35186950d3e0834263876d0f4e0c8460081d3086a058456c90eb0cfe1a0c83385dd0332288431391450c122b02643c4e503ea079c07f8243047a30546434ca595f6122456e4c158d361a546008c1515b1321e27281f501fe079c11e824302a62bc61068320929f131c3b687690e361d041e2894f15e132168ae85e70e321e948a24c2b8072497a5f0d10702ad2a2e08081ca932b3dbc6ba8d69074a35b23d4c66b0cce3bfa3a2c3a5194e3f7467d45199f923e2c3d4432f830605ec20042758072108c02c8fc0848f1b24035400783ea09c4003403f8f023e247e440078b4e13dc0fa80ff04420cbc123895703ce08f41008aef05320834562803f000e2a2c06d86ed0dde1c0c35c880b19d647ac674400783ea03fc197824709ee079c11e8201041a08844ab8aef05322b1401f8007194a357c13a851b1ab500fe05e858d007e07ac37686ef0e061ae428c80db1a4e1d1429a807509aa092a28cc4b71ac2366c3d48518929f454455e424783ce091c6158f78848f079c121823d041a30a4123856111aa169c28985f706421b4621c83dc807f00e401f8cae848f169c3c8822103ce08f414c8c29041a384c10084b709ee16344ca81eb0dda1bd438186c90da20ae41238e9f1ac20f741d884c91d4d091e1238caf00ea405c1a28094848f091c03847918572253a3a2cced0532339239ec69b0d2a1a0a197c32f04e207d2347c0471f350cbe07f81f503ce0cbc2d383dd0a2608f4106824317c217dc7484249a33e1bc2003c22109ee150c00385690d1e1bb4381834704911a3e1a981e8800f1e243c887030dee001c0f54519878614d43a1874509aa146438d868f04920cb4179432f83ce08f411084df09ee169c14c873d0b5e0cbc675803903d61bd43978fdd1d4636f474e432f8e7a16bc11085a703ce08f4106820109be0f747ee84391c26169c27b858d122a0cbc68a87a90e061bb40f580471a190cbe01c81eb0dda1bd438186c90f52320c197473d8b4e079c11e829909be1cf47548ced08461bd439783dd1fba3a942648ea71d3e0e8c461473d8442169c0f3823d041a080426f83dd1fba10e470985a709ee163448a8c8700721cf40f58f45190a1bb2643c4f71a2e1ea438186ed03d6011c687473d8072108c37686f50e061b243d48c87065f0ae4123c7a9026e253c035800900a6091c39e83c3065e453c3a14fc98a4649027ddc67f16213ed615e833a9c270ae44a549dd9e8a366c1d38f2481ff07d413880ff181a07d47098a5504620f5c58489dd176628024eec35913ba2c42709c2b5181a03fc7094fa583a643aa709d0eb039e384a7cdd16f118503fe0fa827101fd32760f3923f19860b8467a4c2f9f3632fa07fcfa503ea03fc1188c2f056a2c244eec69b0d2a19fc34185dd0bee11b44ee8b0e985f07d407f8223181a0ad45848b1109c630bc1ac8a00985f031c58886a3039e02840538f9f185e2b1424484c50eda1c6c8ae8aff1732162c89a40ff981a29541eb8a5301fe3274709c9e519e70d447094c9d818e138c0e780a1014e3e7c66084e309ba1a6c35186950cfe1a0c70985f7033230e40e58e811d9a327467940ff94a629645d285a71496031c04684e309c2137c34d86a3039e02840538be71fba158424484c50ed61cfc1db838514a205e423581cb01fe162c8124fb3808607aa7d2c3d718193e7e3518f83226a072c8588173042e00c27cdc2e119e130364a18c0d14aa0acc4ab4f7f8e3245727b0c4c901353b36030821e9937326c680822b19b1326e11a82291ced2fde1548bf684cf099c64d464380ba190a760c08101653ae6156898a92870abc4a14eab87c209ca729c183067d026e04d8e531c8e0e8c72e4cc5998a08ac6684e958c6e0c926a5cfed00e1326e71182651a951be60658c9a84f7147437486f90a69099e13d82671a793a4e91f8cd49d2310e41904b51827204dc5a84e8d8c12130a742c2ad12d13a0630481371d01250e15682a912853a06263876d0dbe) (ReplayFast.packedGroup 6 0x1db41968a86878310cc079432d8bea0d4c4dc40f380a60f0434f858d0d2a1a6c00385a50b42167436387910faa190c263876d0ed212c436382210b3a1684003858d10fa2c04305877b0c161d6409e8427084a1c6c2dc869b150e457488685cf1f9203cc19686ff15ae1c5419d82c702ee0d44501487d8f4e12c434d86950b1a18243bd86270bba198454390731605190e263876d0f4e1da43c884b10d8e16742d080070b1a190c5638ac10c0e1dec2c2887c936f1a6c34a867e90fb1a6c34a86270bba198433f8ac88c871a7c4df86428fab40e425888730fee13d44df886d10c6182c26385850eda1da43d3877b0c4e1774330867f10f91e4636385a10b4a001c34f8959122a1e444df8e130c120ae44a984c70eda1e9c54387d38bba189a1e0c05307821b1c00384c70eda1da43d385a1086a26dc258859d0d361a542c687d3134e18243bd86270bba198483989b88fa710d4321d07f134a0d444c843c1886a2452029c0530782190c00387d30b8b131c3b6871b0dbe40e43ea901122861a6c8418c1f0b8a2a1c556811315e5307e5518ab982262afa3ead14310da218c0ab910d05ba21723e9c3c12286384c263876d0e36420c15c8953221a0b7463f479185721f4a321c43300a517162e785f515b23d9460443c18d8e0df610683170481014e3c88fbb228612c436382210b4216942d380070b1a131c841876d0ed21c6c1be8b01158e21cc15c860b221a16e402987d50ef603ac1968c1f0d810df63c884c70eda1e9c7dd914321661b1c11085a10b4a169c003858d0782035481c80530d823e241be91550dd2027a1bec863157a2b041be84f48783131c3b687a70e361d643b490830962384c1e091550c123a0404f879d04e6451482784270ef614c432180eb0b7e1bfc3c987150b8a17c23c8cfbb0f222b1c09b908311261f560898af88f2316342d386c704423eec20e83c10f2221e481c80c70d361a8c4318c851572073c89a913304b2038c053858a8f233eec254c15306410f0625889590f22384c3049141026e131c8aa90830eda1da40ec814500ae00dc3d387410ef612a41e0806b013e189c2de85470faa1b04298852b0eed408e7fe80e29f771b1c0038fbb204641bc83fc20d018e073c0718ffd047941be83781391812420a837c9fd06a22ab2811c6c7044216842d285a7000e16344ac8791098e1db43d382b90fa6254c1bec5b9209e0df27ddc6c7041a16842d280070d3e2e6e0a78313228e253e0f2836d0bb213d2029d1432166420c01b806b00a6016402b894e90f343e48aa47f78fee1fe427a487390f221ec27a487190e221cc27a4833833202da178c2f1160d1b1e36384390b3a1b1c2d085a7000e20cc5778b09096e10d42c28aff173610ec5874b9b8d361a542c68607098e1db43b487a70ef645142ee86611f7520ce41986c6950f182c09e869b0d3e1d6438d902290670ad42ce8be7000e16842c28a53149a120c262876d0f4e10d452788330876295a419c6070d361a548a284c30bba19fc52c46c78b3a30341eb88328d77131c543876c86fb131c3b687a70ed212c409c860706fa451484186290ef61b1c27d866105d61aea419c59d106641bc5cd89b4a09b0444842904c9b1704dc6c54b9b8b3a2bdc584843317332bfc09c8c95156520ce419859d20de26d457b8b0f16122e645628a870eda13142418ae4973316740038c0d207221dc808843d0b3a168434d86950d3e053c8a385d90b9a0c4c5cd8b9920e7161433f506f856a20ce4ce8a53149a20cc82cc433149e04e464a8a42a09f04e41399145081e420a419ca530b3a295452684c71872416400387690eba20cc827843ca0b326745228e811485413e34f814f228e0f7c2ec83f3062629445cd846f148e19140b8844aa073078c0f082fc86fb131c3b687590dbe181c09c84272166055c1be803700d540ce60489a5135a04544c85023884a44341ef82bd0bb5362e26390b30eda08a46c547d38fae1f4c27a4833906620d480850178bba19fa807c5a1201b001c2c24ff982f20692751c5e709063a8a7f7c48909893fb62f385e315213f06241848515d13e7e812846a97272e4c2f38b2e892f120c20b84969f3711ac0df842e9f33044c4f64f8b826e125a7bcc5e911253dbe2f185e114c13a9e118822319c53a9666782311a413a8e92584c49c2b08d4114822f1c29099e7bc82669d27128484646d59f32189a06ec6d501b9001e2ce80069b6b053c1894cf3845e36b264ec13d0849311e64e8c471421327608781111671311e0898a369813302462389f29813043c0888aaa950f04dc36f87a702b208d404f423b841a08ea178c235045e0bc2311c62305e30bc45438e628e6f01648bf873700d52c1e64e8e92950f0b941768e2c828b1cd47e4413399a20b8c6784007826630341eb8145055204cc67980070b4e2a1c53f85870a1a157c1548a990d361a54263835504ee1dac34089ef0e7e11b46da83b7070a2a5a0a2ccf30266001c287850d14aa2c240a2843308762bfc57b89b50272131c859876d045e08d436f8e631c8a105c0ab414599e6169c5778b090266295460680c7000e143c286855f09ca138c26f869b0d461a548ab858715ca0c940e990eb011a30b40a28a01014e02843408f810332072a0a2c69b091613143b5873f068a0edc56a8385160e060c0a28c092051)) (q (ReplayFast.packedGroup 6 0x2da27e7cfcf082e103477c4fcf9dbe103c76b4cb99f9e32e465d840b19853f3e7e78417081a347a7e7cd11081e34227e4c40d1cb13eee217843c950f01245434f9b803248327cbce411b4e103c7244d4b8f6600ec6a54a8b83ca2a2a5a9c5d916a53dfe0218cb89ecb11d45b84acb868a0d545654f3782060ff278acdfd08163792347c50b0d1d2bf621e8afd094d3c36106823c9d8f093c1474eb981f6176a742c0c714d12d9e1a08b669c5f093c8994e1382fa4272569c52315a5365e0f882429a5748942524ce98aa60f1c1cc47c19b2e3d043e083b507623c52672cfad228d082602e8208924f0d441a08926991f127c8464c85894a069a63ec07f051d31ee23b85a2983f090c180823c97ef0d1c1ac892697c313247ab4bbb8a9616025dac69b0d2a0a2c33f4ba98afe13d25cdc79f0cd92a2e5458030973347dc2544b53820a1002585d1af00d92c0600a91aa95fb1a6c34f8f9a95df434c0f44aed87460ec46c44ad380ba1bf2567c50d0b012a2e35180fd15152a667018e5b05c23b1a390c69b0d2a1c82549cf011ae60ecc76d4a8781f604a2537c5611ead287e17d823c942f36bc1728e2e94231a6c34a84d70cfd27de2e782d493c30b8c6e54989818a018a4c2c51b1645255e02c895380723f0a43ecacf084521de0dc8c7a8427008c00f801504263e0c031487585ba3aca419c34106a20d4c51147af83e6144a240c49509022e123cec3510682285a3c8c79114220d14590479186a20d0450f46dd8aa60e72330c07d00f6072a079c6610f22014c15782a901e6074c33080070b3a031c81c8bf70f3a038c8088439086a2a6454986dd06aa29bc67289ee8e3301f4419466181e610e42ce8053055e19841a78b428cc303cc00380530b3a16842c287190d3e26fc157869b0d2a131c3b687a719d20d3c1ab86091692405c313436f86de3f3a261c195016d03ce029859d098603cc3d789e1055a0f5c48f40f390ea0f5c3d784c30b3a014c0038bbb05522a642ce85a10b4a1a7c5d4866116a603cc5da87f71685198630481370cc22d0a43ac7af098616740298eb910ea014c2ce82ad130210c44c287f71d0921d615689888fef04e430386608fd3044453044c380a61ebc261859d069e270a261c05309861c661a788928b6309dc80d44c38f5e1c642618053000e1fa42ce85b1064221e467445b18d3e16c23f4c7af0b3a014c003832503f2455c1a78a668fab122c7f047198e321ebe15780528e331674569805289871ebc3ea84c3000e1f5481c90110b3a1fa402944c38fee001c81c90110b3a169c029869b0b1a1a7c157881111c2130c45481370c120dac1b6842f037e23b4235871911fe22e423785a3119d1fde00387d520724044106801d000e3e1c11e47e9855e242a3dbc4c70c0e1eda3eac59d00a6001c3f4901100a616743ea47e9855e0ab43f447d5855e0ab43f547af8b3a014c0038791207240443cec2af0552215a3c8c59d18191c760f181e103ca447238cc6091d1a1e4481482bd0f3a1c7438c87710dc21e942628157082a189a3c8c2af12191df633d85888eab493c253472189461a0a2d1c4b7141a19142d146d5826e182436a435f8e420d7a37fc69b0d2a1a02363c6c713e60d1455246c786a20d044fb464382722f822e2c1e103ca0c322d1c75f0f5d130e260843c895f152c2c242398b4612ba0a2c5e71bb9014e3638053028a001c26183d70b3a190c2ce8b09086608e42e244c38b3a014c3638145000e21d443b90110d3e2c3c37f8aff098626d44df8ac50dba1d52261c59d161e2bdc57f81390c0e167426146ff8b3a014c37f843513691bfe2ce805315ee1b1c00385a10b4a1a7c37f475587ae2c2237fcb0f01e62b1409b860909851b7626386dd0ed905162ce805315ee1bfc0a247158bc2189a37fc59d00a610e44da84370b3a014c587843115fe04e430384c38cc22aca0a2c0070d8e014c0a2859d0986190e21d89b48987014c2ce8b0915ee2e6400386c700a610cc0a2c5a70b3a2bbc5848957017a163457b8b0f098e1da43a083c50eda1e9c38d887510ee40442d0869b0d2a1a7c0a289b5137e2b1430484c30c4e2c442ee9072828b2c3c1108153191e10f420e814522a22b141c7c14f071e451a1c9c01d005602da029c053086e014c1eb805307260ae44ac864312a631f430381390cc231fa36ec7a7150e17748a246618226179c36a46438862014a1c7c5d906250cb610780628473031c106831704723e5c81140538d8e001c029832d08760df44d98ac3026e2ac42d285a110e210cc57e838f02ae044c57a438f8c1604dc34d869f0dba1c643aa82f5084a0d4c15e83df161a17d42ed432d80a60e3c36380c7065a26cc0038b0b0d3e26fc561843515fa426c57a8ab11ffa179c11e914504023dfc3d2432d865a48ba2d8c0c7041a08f47fe8f8701c6005c0dc90b105960c4a254c04902510cb60298b0b0952014c57a869f000e16942d086c701e62b0c304841d0572169c57684b7044216742c6858504820cb4100877d22a21c642d887a50fa512a634f80070b4a168436380f3095116c634d86950b1a19fc58685630cc216c46958f291e6e0f0601d8736865b182409b82b90dbe1e9c0ab8159013e189c01b84170e6e16bc78640f3841a2e6a029c6c7000e014c07983c1087616842d287f7135e26941be89a7098e) (ReplayFast.packedGroup 6 0x26041598a8ca42b443c2b64faf80820dd2716c2791f5d384670984aa9b5b36b416e8e2c8447088c708822b1c89088e11882231cf93ad62768eb4a4271dcc0595211808a0dd2907c5c1058d483652482b31299480e3b980b68277029409d4c7d98fa0a52126c32924060932041c39501060a928e5c50b2395482e33d8acea413031c15252058aa20a2420f507ba0f60012900c0530b6d36d630e8db4989b31347244eb584a64052677c3b31d6e0ecc75a8c0519dd1c2e382870b0575301601a8c04a3f7155c22a839ea3eb454c7fd839aa3e702141e4839aa3e3115484251ed887e454a8f0c5cd089e10028eec2e705b637328ebc20d054947566728fa2a393137c276860084eb08cc13a5185856a0ae44a350dd906646127dac4bd21b90be67da82f8a38f175c16c51c389c216028e0c681237f14342c2444d870a19140b8844ca37b0d4444951b78b3a459e35485b6a1fb0d4c44950ed8a1e090a820c14f0c3a3e8c1899039841a0c927e1c1cf034d1b9e09b86e69d8b11c41c2844d898a43b42264c99845a18a264bc4fd23c5323606382fd0546072c2d28ecc99031374274860098f33f3c81c4b939ede29aa5bbcb771ef22e4a401cb53228d20064018801006131ae1f0915a98bb153c1cf4c4d83ce38a475d82e11bd530f687e80029863140c27e85071eb1306e27e904097db13bc27185808daf078c36b4bd58c260c3a513d0510b6d274e26487c08e4b00f40c5809c8d9f01c433f46bf8a8615ba1f7ca2516f212345b943bf87de31ac3678c1b08860114060805509fa0d8c1bb83bf0e4e17bc618811b193246f462e82370d7e32044eb9255187a1b1464b46bf8d9e306c1d383a517da40fc64b45ef8d4607248b343ef8d9e306c2218c6b144e10347e18c98877f2f5463580c109fa1b3c60d8443008a0dd43938ec506c646fc1df8c8113ae274c61e8bed03b601d435943bfa37e31ac06084fd0d9e306c221804506ea1c9c7c48055077e1afc08d43bfa37e1cc436d87270e921ad463586cf1836110c76280c100aa32648de85ef0e4a31344dd8c8d07e20fbc222844718f20efc1c045ef81821b3c60d8443237e1cc43658c6b008a17bc08791e08bdf32648de872d0f261b3c60d84431d8a030463584fd0bdd3f0e9328c8c980b036c57846cf98d630142d48bd50a1609c406086cf00aa46dc2114c0597aa46fc285804704e212e425f83dd01aa08bc7e14a27882e102c5138c04a37f016463c4ec581da03ac76251bd8b8216fc762cc4d137632326dccdb91b9a102c6e24db9882e1034762424b9b72092a8ddc4ff0466108c8699218a373268c4f7810f14cd46d60bc81d1093e069a3afd12f02ee407c0d38049132d1d5e3af8756a33b16943524181830246728d7c5cb0b9a1ce28d4c18321460ffc8d451ab830646a632c833aa33f06e40d1519d82fa00c28cdc64d08d5428e0c190a2a32f194432a84f4a30702241cf517d803600b4094413b802e04ea8bdc4e70b0945de20b82ed000945d637b8422a1e300d40354427898e43c4213516f8cce14042b442398bea17dc11c51698c261a928b3c201054942862ba90a0a2a7022c91846118c2218ea8a8c019241538a671482ed05c6370a714cda705ca38a28a7c59d1f2643ee87d82a0a287175c1694df99bf223c448785e7112d37e67bc88ef0bc6221a6f4ce051bd20e8c6fc511d819e087a7bcc5e11ef1445e2b690ff073944562ea85d10d49185630a86a50baa10ba720c4071c8139562058e5496ef2de459385e316ed44263c191eaa20f48cc2b690ff81960a8a87dc0cb04b943de2e585c90d4943062888600a16b18fc23c866ca15f074c05490ea9fdb183c30684f4975315f486c40718aee2ea2037c3f908d50006038800100dd2e5628387250b822e527a8c5fb1ec52a3e7f68a8e954310142088f50953b04940919065039605d485c4a8f91262a3c2f48aa0928b251415c8a9c8daf078415341ed808607b436b811698ff31fc55950ad8b9a0fea853d0a705720ab457b50ab93160ab45874acda1562aac1a08acca1570d3c1a18b1aa14f26041578950a103420479350858aae0e62090c69b0d2216da08dc00d0181001609080050235415659c82b912c52bc602c85af09f208d45785023868e27a2749c417168d2d862808b609c3f142c8114a8783422a1a1c7c61d071d2a5601c8a949b5319347494c2d8aa630b21fbc14907ed0efe25b83be84fb169c1b5827d0db9358e47b88ff07c223b26aec55307312b2e56589f884fb00a48084227844e4202135c47f09162e8a134cda904d2387c1358d4508163532134c27d04d235742058d629af7103c6bd4da99b524152840cf51081a382a6d4c26904fa3562113c40b082e36a41138dfe9f9336a47e48db09b53102c20b8da8a0e3141c022841720e217ca83fc50f017141ce1c283e11be51dbe3b784c4a0df451c21e47b18f62333a82ace1b04d634fa70fce251c36102c70f4d1fa0c248ca664c411080a347a3d8ccd5199a328465887b119913a9e72a8dab081e397a70acf8120a9331670a8ea719892d1e4ef850b008e2d1a820c5071cc540e66e78ddd0816375280bc0ed081a4102461c9df215a230a707ce0f1996405c6804e0fa072383c1168e38a07308cc1128e76a047140c27e8e60a03713fc282850b1e49405e1138cd89f8f00ec7e34b69845a))) (q (q (ReplayFast.packedGroup 6 0xc9e193802b09de097c12e905690cf0fac47188ef098a1da43ae8867141a0f3c473486791de191425986a90fda0db44628b6d118e451c44e8609117615f41a1886691df11bc92448e78c8a12cc35487ed11b22db444f8609117615f41a1886891c70fac1ec87e70d5213c427184ef09d60ab48618870917713143b4877b0b1a16da417c3e1193920a6303860911cd0fae3f6836d1052113446288cd119e4a0c4658b6d09620faa226c44d24a220ba345c43510211136345844d11fe21ee15c87e490530f4441788bb10f61a2c22683451051234e1b686070c1223ca45dc4b70fda0db445d487b87a220bc25b87ed06da21ec45dc8c5119a233c94188cb16da0fae2378645118e13148a3876907d6227243dc3d1105e1a2c22688ff055e3a14437444d90f611c4226487b8fda49cc63d88ea8d171a2c2c9890511fe05c4762482f8fda236446f88e111ba12c45b6846f0c8a227c26286090eda1dc43bf87a70b5a027a3f6c82f0fda22ea417cd7d11f20dac1b690a3105e12947a6482f9afa242c41790e3049e0abc43d47ed91f2241c46988ef090613143b4875d105e1fb41b58347121e36a44808a0d07a2238a6bec3d90fd920be8de882e90e735f46c7840b1b311fb63f682ad1e8223e448388d311de120c262876b0e7e0dac1b6925111c621cc1db83851202428c45d8345068e20bc6d4890e90e71fb415c890b09de138c27884eb055a21cc94c857d02424a6e2ff9044a533234c3f6808f105e023415c890b0b3a23e415684ef09c613c4275887306d60db448783471176428c84984a51ed93d0627784e309e213ac43987ed0572242c2af8121236e494447188f9120e234c4778483098a1da43ae802b003a0dac8b584a512023d0450680b11c5e22ea8b5c36b06da11ac91484629bbf37c42058dde91f30f5447c4f4d89e2138c7a648f991de13c427183cd11c6234c264843111f245ac480926b1e9b17e47a6516b86d60db48b54f4d91a6242c477836d121e2fb424785611e433d34790840b1ead3fae27e8a890a363faa064c36b01914a3e1b68607251d4a5e06391d6a52b06dc619527386da181c3049272a527201409c88daa4eb0dac1b69274913f0db444f914711b5483e30486c3241e189a93fc36d027204dc93f529186da189c8a2928f8c1249fa40ec36d0c0e182440e48f391e6451c4524b9b97361daa064c0c907954a361e98580a51722d485188f2a0073b0c6b383a71d751c4e0e186a4858f0ca4163871320054a260bb8336a2e303b40f64b258a1645c2419cb25106549ee063824f205a49ec14f52878a820e942b552858a1607aa941c59324a22302104c52304114a0634c867ea4ff22ac8a388faa3370dac1b6919a893b1274935527d818e13c401784e3003a093c763829f20a607f493dc20d05a949e6181821ea4ef1a7c150500589c613bc8025275901a428c3ff5273914e451c47a5271918e1b9c936d1471139207640e9147104d49ae1b5836d247949a66cc80db1a49127e24f88e8a4a3169c9285263a0c641e492fc2871f6149461b580d30795492e1b68ed91dea102c77f5247837e06e40d348378fb2019441b51119e9610347014ba190de21945b6886c91d305e488846af891e11dc48143db904a0c640bb88b30d5e2e8447488eb248e0f6c3f082ad249615f4435524791d223ac92383d70fc12e861b587c1118923a618c817911d205dc4598645038205b45d046af863205e44748177116607040b686af11d619145d046af8d5e0f6c05588ed055e21aa357c3190fc205dc0e082b911da4004357920520f1492e1a388f086330c64443524988e2231285bc613216d3d7e0698f5ea48f0ae44764bd5855a21aa473c8a1228e239a5d0c36b118a3b147af88d886330c641a988f0863313c427184ef063217fc3428ba10c9e44cc5ea868105121aa42c24ba189c613c418c85ff0d0a00bc16b8ba1039a069c0d4919302ce3d8a5d0c4e309e20c642ff8685005e007409681ab2326490218cc4f1005e0c6416a912f068222ca18cc6a709e200bc309831905ae193c899868317aa0a244358ba1137e0aa44244ba1805e00740968ba097ab00bc00e901f035607340964319805e007418c812d034e06e49238bd5062e21225d0c6130d4e00bc340924910920c5c92581a703722e82925c1bf02ee27545ea52498d4e1a04309802f248e1d7c0d389d5037e18dc1875247839e0acc3f0524593aa3eb40808130944f13742748a26a48717541fd5223839a44d286ec2b312452c961ac90dc906743744198b249ff307347fc4a7fa44629fa920cda323bb0ba48ee4da3a48236c416f8da2a4830b741758e30a47f1a9422d9238a47719e433986a4a4734454200523193d60d645414a3388e2122c2418a3288a3114432d4e298912120c5484c4d9c5231322a5c54b0a9a1a92917c3591241476e26e91daa3cb142c8f25223857224da4c5c9490566290a4b4d22312d1244e15a891292d3262c4b45223856a0ae44994a21855a29224c6c2b31319268e80884f50aa20a8a182c305144126666238999022a270a48fc91f1345486e2a5855120d142ae88786dd2155486615a82b312e942ae2b682a0a037094c147491f8566247a489c9130572268a70fd01b1c3e391c27c8e44951b17d42fb84f493170acc5334945928a0ad4159898a92b342ac15789589303) (ReplayFast.packedGroup 6 0x428c47f84b308ee1134482849d1ac6451c4548609098a1da43ba83eb088a111c1c2877b11c216341e5843501761b9c40843eb8fda0c64064844d120a0db41b5808f1172428c24e8d6311fe11dc262876d0f4e125c8a383eb09e200bc78884a509b70b54897449d81920db424e88f7228e22a4226890507d60c641b5808f1172428c47f84770fda13143b6871b0f4e125c78c84a5225e0af4361868a892f0db48a388a90c1210d44088137092e189a24ec0c9089a241418c87ed229a179c448444d819211341e688e0889b03241b6836b011e22e485188ff070a113418c80c906da0dac04788b9214623fc23b84c91e7111362188d6287d70324416835111210f6e1f5848f089a20c20d8cf731ae1032618c808f0fda13c4271836b06da127430386090962428c46981b10d5e17e45f6928f0bc215843dd8f491e52032425241b18fda12741b6836b011e181c30484b12146234c344860507b61dc415781b110c6228c21781bf112906c618c8483098a1da43a0836d228e0ae43f183d1113e0e140d88ec489630db445a914711311276047836b06da12743bf87710962428c43f83191d461fb2258c7ed093a1dfc04782af0ee20c6431284c50eda1e9c15a82b90e36159427184ef096221942c280f30fae20d42959209094e0804106912f10c60af417944b1893a1dfc0478771055e0c6431284c50eda1e9c15c856509620c6431287ed09b614ae3e987ca89631fb424e877f011e1dc418c8625098a1db43d38627093a1dfc15782b90962136e25391290fbd12c624e877f011e0abc3b883190c4a13142b284b10cba1fb418c85df0bca177415a82b90ed2023c1b0836d0d1a492c2d6852b0ef620740a9816710de346c26d85471856000475386c1050e1ad43238ea1070a488240ec36d087a451c19047e58d321a023b8c4f109c613bc27588b70ee20abc43847718c9e13c401782b9056a1f9c93d88528c4b120c23b88fc8acb16bc2b2855f0efe12743f6808f09e2138c27784eb0fca177431287ab0ee2131445b8871057249f43f347e58b5e15942af877f093a1fb418c808f09e2138c27784eb0fca179c31287ab0ee2131445b88710c9e42fc33f47e58d0a129c15c87df225221723efc08f10ca3a143ee477f893a1fb418c84f109c60dac1b685f917da1dfc85186af094a1eec48484c50eda1e9c3e585af0c511f2e1b68f208f771784537477f89e2138c2fc87ed0632023c1b588b7117a12242f085611e923ca47ab8595094a18f48b5449d8632023c3f684f109c60dac1b683db0bf22fb415c849d214622f42f0848f0efd127627884e30bf20c643f686af093a17843bfc56117c112761eb87ee87b70f6c04782b907ae1f721edc6ab0c9e0f6c24e90e3094644ac1448682893b0ae424e831907ae1f943e7847724a21f7c1c288228ef33c7c6bf83ab1e250f6e35584e3005613bc00e836b0b0a1a0c4e984a3016d0c6604788b307b623c418c88ed0c9e13c401782b9055e0ad43f0886b24f6212218cc08f11660f6c478864f09e2138c94d886b06320d54412431990d60f6c478808f116620a40bb912f06320af423684a30b3a23ac262876d0e360aa415688490fc24824100820d05e622823b0c4d705290f6e1ed83590ec10f6e04788b30cba0db41b590a3094a0d641ed476189920f6a2b8c66d0ae21eea2cac489074a2e6c7f7449f98ae412478b83ad1b05032627184ef070a0e9444f928d17c1023e1a3808f11ae023c1b680c9228e23ec1a288310fda23c4226849f12062db43e183e112121d843ac915b0efd127e04788f1068a20c4226836d0192451c47d87ed06d612ec24f922502f2242434c84c50eda1e9c8278813039a050c4df81cb10b6031c15987ee889b11b447486ae81930d14047883111e20324484849f11ae1abc047834510620324484849f12061fb447888ab24a2239446b928f141a1d843ac881c8193023c1a2883110561fb494788f1096213042ca890308de13143b4877b0b1a1de447280c911ae0f3c226477988de131443d87688b2b1fb4258808f11560d14418882b251e23c43e5836111d2494423688e5098a1db43b487a70ef6164c2ca8597121a027c94885e50bbe1de41ec86b90fde0acc29a481d905e207243dc75d141a235a415c36b06da18f432292251205207621888fa8eff10e440943eb87d6125424888f087d7235c24988c4811f0d141b6808f123a127441587ed1042209440e8ea310350c9e258836d1fb649c2047c08f07d6191419387ed118a0f543adc4b3005e0094015801d119e1dfc21c84310eb6200463588c688970f34460408f87d60c9c22588bb07ae0f34015801d030e02c423f836d11b21f7c04784c910f60f846c748bb87d6112c23f8327070a0f5c411c187005e00ac00e836b0162132421c8d870252023c43787e088970fac225846d08ee0f6a225c3270896209425183da88970fac0b88645064e112c411487b879a10c446d444b89461fb421c83cd07aa10c41eb844b07c2358c15c87e288970dac1b6844b1e721d841c2875911b6456c402482387d60c9c21c802f003a04a4264886f070a0f34411486f86d60db47888f39081a37d2414c7ed06da20a23bfc36d25061dfc433c6070c1249b446345a38b26168a1f5c3eb064e23fc1eb887a87d70f54193c3eb0d52219c19390c310dd0c9e19382ad0fc9)) (q (ReplayFast.packedGroup 6 0x1fbc3e791290fb9024e356907880cb023c21b84f109c613bc275809f07b2167403287e7055a21c45d4890906a6223a032c09f011e01940ac859d0876024c278802f05aa0e4c1348ba91026225c478927f192909a604783d90d5a064c271802b09de00741b6900507b602cc12e8f872002090c0e08637233609a45d04393811e1674356843709c600741b5836d21460cac8028f87225e193c12184a70c6e1a02195d093038241da0acc08f0d5a024c278802f0cba0d641a9900505aa056440d824f251105661a3835310fd027e047843b086e23b44828811012622a40c988f7027a1112032c093011e019404f81591152064c1c9843711ee2044482813d2165056604786ad004a13ac10f92631989027e047843b013d0196047843b0126023c0c98437013e01941ec8811115223dc476890516a2182c4678483098a1db438d822905ed01960498065011e10dc0c9815880cb1ff403287da85eb1c7c8ae4159877201943f18d8b0fcd027e04784370326024c1b5836d0fea215c41c884d1092214c1ec8137096a182c3e883cf107e210c24180bd098a1db43b487590e361af441782f510a2428c195883c8127024c047844d0c6e0c5c1c98613086e125c1ec8159013e201a0acc01d005e04b42ce83bd09c600740fe84f1005e112c263876d0dbe20dc0898353248205641c582d71f7249fa24bc08f086e0e4c1b69147102223dc448890511da089e09c8c94844736cc111822b044d11360478093062e138c00e81fd072618dc2268cc505f600bc00e836d025a32e45838886889b00bc00e836d025a32e4424444b86da214c47587e700ca32e20acc15902ae044c04fc84900ca1f82049c36d228e024c47b8393102204e404f8857011e10dc4768905056641343f5882d018e29a483191568127023c30984f109c61ab422680930402167431d90790236112c352444d838e023c356861309e2138c2ce86a50c7616dc225c66f0c0110961439000813f0e4c212881106da451c47b8139013e24144768445a106044c4484425a16e023a1f5c60b105d0f6e5ea87e0877b1fd41dcc2b30f990e4e21d808e86331ab431d41938866023a04fc437011d024e3098310811f0e4c0498821011e064c897831902a6027c278802f06da41bc16a408f8126023c45743938126023c457802f0632054c00e818702520e4c3f6809f01260dac1b690a3118a129c08884871bfa379421e840b228e1b5444e4393813e0faa18cc025003a024c017802b100210d4463809f119a0e4c47783190eda131218cc0930fda181c46287a71102179c313409f88620c64049809f11890c660c986ab0126023c015801d115e193c1eb83191042128c89590e303121a0a18cc4c9012623141c9847b030e00bc012802b003a0db421c8801025204446fe41938126235c1c9842507b60c643f685e1032612dc27884e30bf2024c1b684790c7e42d41dc84450f6a0ef4433877a888f0dac1b6928a888b132479943db87b6024c46686630632024c3f683d50eb60e4a212c3db07d7024c46643db87b6024c44043db86a637e418c808f0fda0dac1b688bd2146240c23784c50eda1e9c94843938126023c1b5836d115e428c4654193a4a2064c18c808f0fda0dac1b688e51162237c8518485098a23743b687690eb21e9c3ae8393113e181c1f08425035e3fca1c9c6090e29064e049844a813f027c7b340c988163cba04fc093011e0dac1b690a3115d024e18c8193013e064c0498319011e1fb427884e306d60db406485f9088a129425690a322d622dc45e863d0bc215c479e8f17209210340d08dfa8193024c0648319011e1fb4278802f09c60dac1b685ff088a0e4c7878f17081e179c6f0887f23120fac6bc827710b90e4e18c84e309e217fc0c980c9011e1fb41c983eb116e21fc2f38ea3229a182425843938632032404984e309e217fc22283930fda0dac42e83db0bce0f646c68d1901b61f5a1c9c25f06d60db42238f3d082e37cc1c982771b09111e12f836b081610346fd839304ee3632222c36b06da3c4479c840b1e850f6e015801d08990e4e0d0839287730dac2648f428127024c0c9c3d50191024e18c8093013f11b4312926b07b5024e18c808f0fda0dac1b6809f214622dc262876b0dc6111448e919b103e05b404983a703263f843ff8417086a453445a409386da023c48e864d098a1dac39f8093218a0322049c36d06d6428c40f8025003a21948a483930126356413683b8888b1fb4047836d06d6027c85188b7098a1dac3cf80c9063245ac45e863d0d221a6c2f0866d0abe16da04fc0c9079e027a1f5c64f2089027e04f80c90632023c3f684f109c60fac262876b0e7e111445888dd088e12942ff8496893b182431344978d52193c822867f092e179c44144978abe21a424b82770771125e015801d06da0e9c21a88db07c2364c226c3d90165111e3f6831909e2138c22385f911ca178431f85951e45111e04788b1019213c4271864f0d5217fc3404445870a0c643f688d31d46223204fc0c9011e0f3c04f8805070a49d204fc7ed01920f3c1f58319013e11141c28eab113d11161b6906f11490fae47e838511bd027e3f68609019216a418c808f06da13148a091551d023e2c3b6810d0e361e9c907809f0c4e326438884fb081e105c35c91eb1e0d032618c808f0fda0dac1b680c91172) (q (ReplayFast.packedGroup 6 0x1b062dc85bf0b8240c4625435d8d9e2fd2077c35d01de11b434e8697037a070c34081a708da1b0236aca8308e629ea367c167182103be07784b909761b0e3578b85171a11e45b946c182121a7434b8aea8d5f1abc242846f17111abe5bc847316e111d62018a2f08e628a2201c475091a2e22171cc9305da30620c6c18d18162fd41718bf8831b063462982e118410d7607784bb0d5e098613084871ec90986514846f1449081627684e10b0903be361820508da1a7434b84b9097e03bc1d583a30daa0d741ee80d5179a319402c8261186e154414491c10b0d0986060823506ce12f425d81db00f2098460984430516143c01b858500d613b436086b301ca03b42018c688d87495436140ef8182081425c84bf0d9e319c64483b109fa2fa41ee80d517a208d436f8c3b0aa20a242c28b690a1a03bc64580590822478a36fc0c1046a13f45b4826101de003460b80591916110c20a91e2840b1a8c34b85b70dce12fc25d86df0732319c37384bf09761b7c1cc83b1040a2fa2371c05700b203ba102c0c109fa12fc25d839900aa16a423683d90dc6305c11880470a6a1e143c3872f0dee0ddc3918413082208141ad42618072098439182750dda2f1407746e78e060f64373470387460ea463846e787560d7423686e3018201541d185a9179a304c11784ff0a6a1e1c37b827108451b8e0de81c30e9a0a2c4e546df8daa15440e490008daf00548fc46d58d861b3c64483a318e11b3e1d783a918cd1b0e25d84bf1fce1b0c63883b517c91b0e1d783b117e11abe25c84bb0d5e28d4515847714791abe25c84bb139e09ac5b9460f8c1e183434f852b21b11a3650b82ed13c109362e085010cce150c2f8879b0e061c3c1264689884600e437686f50dde3e2436486b913820bbc344468b9b6a0c82344c537230201b2104c137027208222f1c5e322991a1e8d6839f0aae1a0a336c1cd207a068a331c6a70c2618ea323c64714c5034606880308c8f0d3c1a08a4f225229d2322d13701c518fe0e681bf034618f605080a70889189605680a507c9062603f818884cb0994385880a87e303b41f846038c9a19fa261c07d098517967ee90a28a771a7c34a863a8a7308dc5c381fc84131cd410444cf8a76133c29c436f86de0faa00ec01d1345177e00e8a8c80e3007403845c3803a289a2d6c01d2225168e00e8eb48b3f00743674595803a465a0c0c01d0301162e00e90e88ae300748734565803a3fb22b0c01d1539151e00e90a48473007411c452b803a428227ac01d15150b2600e82c88427007410943e7803a0f9a279c01d0c05030e00e80c289e300745be44ef803a42e2275c01d1fa5139600e901089c7007450944b7803a427a25ac01d20d512c600e9050892f007480a4493803a1a1a234c01d1fe9113600e8fe2835b00740d6444b803a3f7a223c01d1f05111600e8f8087cb00742c54031803a00c21edc01d09e90ef62b691f51aba43fa196c0cf06590ee60239284872716748eb417d8a16306a037c17d00dd0e1e00e802320c90dee2e68b8284d71244135427d81a2018a0b8c6ab2199008e0f081e305fa008a014c1df03c208f2011c02900460f740f081e31f6100a606985a70dad008e0f2802d004600a40f081e3003645b4887829f0d3e163434d80bb03821c7419f827d06f60e1c6478439086e22fc456889b1192200446884b70c8a05c4736438783c200a4855437b83c200a4855916d03c2078c14f81c10d360dea1b7c7570f8509f627281e1221e078c7d8916d0d360a7c0e084f304fa079419f836f06f71324279802d03be07842348439086210048be8cc5047a213c423884b0fe6205c088859e86df1a6c0ef81e1191e10c421b8cc5047a213c423884b10b2210441d885508ee181c2d1436da42a0bf21b5c01d1c290d862d386dc869318b431986a4864f068404090988587016429182290df90b062d985b521ed0afe307852884d301144e34227837607040d3419386a628ba0acc47b0926121c5db409f88d6119432684ac811f023c1a983511475023e59d8359141501964f68359152100be4c082b9056a24ea015d21914fd0096489891e803b009400e808f032610ec01787fb1112221c42e802b02724134742881a805f023c21b801d111d00ae00e806505721f6200ec01d004b0abc032401d811e10dc0128065003a0ae43f3401d811e23ac00e843b005e04b44078113013e064c47a87c909e20d841b5836d07a2237c466802b11fa428c16b88b7070e0e241138dc51bfe32ec6f68de305860b0428d805902b1089e04f8389070e1f24047836107ca0f8c1138637196e37446e7805906f60562113c3e307ca0db41b5802b11fa428c45b84f1005e0b5c3e4808f09c60d8400e8c791972377c02c837b02b2370c62682bf03fa0c5c453415980760dba04fc08f06d60db46f98de11ba6102c31b8dfa80570dac1b69072804b023c278802f004a138c01584ef09d600741b5836d032610ec0968159013e0f4411388051002170c403826920e6203493a832706921fc2193c807004a0074017802b100201942d484f109c60dac1b680ab123a18045f688130bd2127a134c1151d0a1fc2113c2272106044c0878e851049089e03284c70ed21d043ba81b3035e04e4949832721160e1422383491d0a209a0acc86d10d6089c3fc409f80ca0ae41a983510682) (ReplayFast.packedGroup 6 0x18402f80968d4313ec8d2469d8662025a34bc027025919861ae8195012d197e32f86611c0210446f14661880a101c6f5465f9e2a381a30ac64f0d01175e1768e928b8f0e741cd855708cd077607081dc824f025c2b881268583060c19e833b0ada253c85141e98a0a07a2006c00d05810d2600683488b7300348a14127801a049a2a5c00d0a951586006923e8a73003491c4507801a488a275c00d24750c160068304897f003491544bd801a471a25dc00d191912e6006919c8927003479b4475801a1852234c00d0b8d110e0068560877f00343304391801a44521c5c00d21ed0dc6006916886bb00343d6426f801a3ee2122c00d0bad0896006913483bb00342754103801a040a0ecc00d21b5072e0069066839300347d341c7801a1ee20e1c00d205d06f60068492831b0034234416f801a3f42078c00d1f2903be0068f8c818300343524097801a072a02dc179094243ba02acd131a0e0ec4655403d801a44541b84011a27a11d2006c05b01de304c02a805b01de2f7c5e1800d007a025c31086370022308437384171f8d025e02d80ef001a030404b8bf502de054c0e340ef80aa003407783bf031a03c404b8b96831b015407783bf031a04245cb418d831a015602a8bcd03862f040de805b178600f40e486f504e2277a0e4c0470e5e45620dec417081a2f6c9328bd280ab016c00680c100aa00f425c84bd037a070c388838b038e08cc21e862121a9071e609803d01de0efc25c84bd097610f425286210c6e19748388c20838703bc39d83be837b0304371800d00b600f40a981670e220e2c0b7823323622a520b7c03d182613f480b8c1924ca26ec6108507181d046e37786b923d501b601c90d4801b01b462a8109018200340b7406d80b630445e584b9097a2fec078843d02a631540de8c63007a030408d806d152906f69308c5b007a102c8e58233018103c63108039007a030402a823321a9016e3a680f100b605ba078c0c100b6110c3a68c55001b00349328bcb037a071c0b58055097212f4116843d0c4240643c2872f0f7a103462d405b80b60724351871680b70764078805b088603043a6803d037a070c08d81a317ca0e445e641d981e216e43a6835c81e316e434e869701e1016e2dc869d0d2e016c078c04b22e614e205cc2851ffd016e1b185b90886030402d8bd9177e0ecc0788bd113ae1a845e38bdb03b609bc2a180b90b7e0912078c045007a150405c80ed081a03c439886db0316047a05cc36317a6089493289bb03ba2f6c3608bcf082e3faa02dc443008a0d8c2dc80c10dc6016c5f880b90cbe322438583a700ee07740759007111502e62dc874d0d420d7202dc4bb097e076435086cb07321d340ef80ef077e1a7434b84b9037a070c25d84e709be13b405c859f00b51b2e25d84bf002e0e6a350c4bb097e45cc26b801709da0e820ecc44301821d3401e81bd0386197c0ec926502362fac0d18391845a062c4f341d981821b8c221804506c61a841c89267082e07641d98c8b0d9e222c03b90068d43030402a8b9d0f79197e022803d01de0efc25c84bb01da10343de87310db61d1c08f45ef8b7e1b122dcc74d207e03bc5cb83be8a7319fc0778b6b077d141e283871486bb03bc1df84bb037a070c0d184b90d2e1a74383435b89d217fa122c4f900aa1ddc8cc4225897a12ec5e4925d17a501b67df8224807b00f439a80ef077e01b45e18bc905ce2f0407c9189031b00445df406d848a1a8403682e7156a0e2a036c0c1048a046c11686e3007a063435084b9097a306439180370c6e10f40a9806d18261b2c20687310f79091601e824518420b9c39a8c53181603e407783bf231200445f942258072015c112806c848b00f407783bf05d20bac5fa801117be06841ae418d87be4994930818c807b1cd43ad803d24ca26ec629403d8eb61cd401e8c5318962f24060811b188a08b402a874d0e6a17bc5fc403d8d3a070c122833d0eb614e4221803d01821d341ad8c9318822f6c639904306d203b40ed80750dc6401c3de45398d3a070c122833d0eb6030402a86a10e9a0d6c6498bf318822f6c639904306d2012c8c987bd0a72327c3938c351f121b14116911f0b720bbc169435b8d42173c288875c848b1d6c3a681bd03861d5c0d180c108860d6c12245ef881a2e7c3de40f189fa03c21adc5ef023509163ab824506b62fcc5ed818b007a01dc64980ed06d21a843a686e30cbe08dc61a81d904ee1b3232fc6e3007a01dc64980ed06d231cc82184fd074e1ef4393873104d21acc369865f10291d764ea82d3003207f418b912c8eb70bac22147578d421a8c0e482851ffe1c5e11b82a48d431a8463182e905d61c5a387c02704b91a8639a8c43038e1a8408d820106223ddc38787351886173c35081c70236080418882d500323ddc16985111f0e2fec06086a30d3a1a5c0de81c3067a275c143828518b231845f190750b6e062c1d685af14591cd616e82db0e4703bc1df84b90976110c1c5801116de2f7a38fc22f23c91c7600a910a86bb0d74095471585ca3a22388c711008a00ec5e0471197fa00dc5e6470f98220b9c5fd42e3808a41ea0c6c4bb097a063492e82e318051b9e2df85c10dce3062385c4bd0976314492e8c908e0717c426c8ff68dcf26ec60746df85ca2e521bcc4fd008a0de2367c4bd0976039407683fd1925)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ba003c25f03b2096c0258ffd2326001c13b8246855b152c275858884f314a42254277a412317a131c25b04ed091e12d826304f239a47548ced0eae3a7a057c24704b60904156825f03b2096c13b804b015d0ab60ec850f04be096c01182ad1f62081424b42ad83b2097c2878f870032005c12d8551072a16142c485b50b663e4c13781c120520bfc3884247855a091a13bc27904ee32bc6cd8d530eae3602123c25f03b2088412d80232412031c34d800709ca0abc7c390d7036e005c858833b0b9e091a156c25f03b20aa61ec82ac848f09e413b8d9b1b3e354c6578d3709f61ba402b803704f61c04158824684b710b415483e104b6076412f85e50b6207dc0fc8017009a137c12e81771286068c83c81cd0d5a0c9429a475b8a764362323c1c10376495c0d145838a1e160a154c42d04b6250c2f290790d520aa22f2c1d904be10b484745d18a4e49e2079c6a90b6e001c07984b10bea14ea216c3e1085a076411b8534885b179410881d904be143c7c38033002e495c11b822104ee16740ec850f07c2008c12f842d1ae6329c6b482970aa20e5427e801d0b1209bc3dc85d118f235ac92d87bc8bcb097c0ec850f046e0f8491b842c8a6b09e413b8d74885b098c13b8d5687c3097c0ec825b0613012c1579212860b027c253425b84be07641ec82ad018e09dc13c826304b635846cd8877036e038c65786cd039e08d4182875d1aea097c0fb81f9063a005c26f82fb20520972182c25f03b2096c1ec823704f209dc12f81d9055a35d2155c6a70cfd096e01180e104b6012c0638fe909ba137c003877320d202dc12e827100c2089212dc0e10096031c1eb83d10046083c157877320d200c405b82ab02e6069c12d841f09be3ff212dc023009602dc1078031018e040c12d87150bca1292157c0071ff90ab6287879e84e3087c2b88447012d077634c86910c7507660ec82af0609076612f81dd004609c42ce82af221e417c7c9853523a63ec49028cc5047a16d405a91510382076418484b504de36a430c85390c8e0ab449d8939127e24dc1f083851c990c260ee82af20be0ab43e842af855e10b414b830889b7067c0cc809685530aa43ae442d84e21dd2184c53504be07742ce877307b202cc02487d9016a00cc1e78e1f0b5209c4800856d04f2391c6698e61046a392c28d91eb24b61dc43c086a11512026c35a8e65081a067c8bf8e57083a0dea157c1dd07aa14d412f859d0ee60abc0598049006616a4138826306120a5c3ad8cc71c4238746d084fd046a47ac3c087850d6a1b24397917f23a21a8420e8e1902a62dfc71243098a6a07741e791d30b6a0f5412f82af0b3a1dcc0598049002a09c401190010aa248143e682ad04be02d40bb81d922a2136c0cf8097061209bc060833324820d5c4b64309885a149c18481510876187a39bc26f1f9a129226dd0890802409c4bd897d12e625fc1c284711c9d0abe1ec81dd83ba0abc182c27104f2391c6698e170eae3982157c1dd04be0abc11e8c0c855f031c90d87c283bb0abc26d80d504e209e466981dd04f2391c01d8e1f1cc208d460a8e4a855703843e741dd84e20abc13c8cd30a6a098c71184db018e035412f8305039e029c0ee82ab0fb10c1613882af04f2334c29a82631c4601fc26d80c701aa097c05b80490fb20384155c2ab1c8e387c730803b1c961cdc02c925b083a478c350840d1cca0dec72b42af8a6a136c063825f201e0a8c902921b0b0a14342c38773040a09c401180e10e2a02dc7cd82af00921f5c18282d48faf368c6004715818e029c0bb912f044a138c35183e5088a1c5226dc53504be136c02480b318be1dcc7fd80f3086e0f7226dc2ad09b61f6470f825f0a6a02d413887d7052e317c019827919a6391c73082351c961cdc02c841d23c6104c20b840d1cba399472b819f06f51f5e12f8535016a09c47fd83dd236a1f5c7f38f608fb309c413c8dae89b7097c29a9151016a161c8078205181a1dcc10680b300921f6426d92048fb33fec15183dd038206ec25181a68faf0abc4ba47d39ff60f723aec35506ae27c229ac27704e22ef43ae80231a92328413b8d3f04ee14d43ab8d3a8a6b13f411a82770aa2097c14c8d410a6a16a42da87cd23d635343c287d70e5e0e443de840b1a8914d602c851b007613f411a825f0b0a08142868d4d0fae14d415891e30e6e105c3e947d780761e043c286b50e5e45fc3de86a10fa710742058d2d205635123e8c357128d1d5e3ab82b116d11f3e02481dd83ba130c351477d8a1a1df23e6c50d0e7616223e5ca21126d1f2607c87108e7715e4354800d0cde1cea3e1d00d05490b3e16783da8f7715940c647b98cea0e2a3dac243242e08f23d6c51709920f2e1e583dc8f3f486c2c2477f808e13fc8f587850f0e1b2439786f723a21ef40898a948eeb098c13c8e228ee313f45f7475d84c609dc69e475b84c6386a3abc23509fa09ea3a6c0570a3a47ba3a3c3bf01651cee0e183da8e6b03e401847238e461cd448b811512211cd6088811312491c8e48d8963021e24aa33ec44b0cf91c5e2ca84628e2b03f40a84711848a0b521d0c5570741117e22f871282ff05fc385c17b00611c1e0a381068dcf29945308e8d14b51b8e0dd90a88d9f050c04b46cd83a61b2e06380968d8309640bf90bb05451a9611782311a510a9e1c382a68d47) (ReplayFast.packedGroup 6 0x23b61c883fa91d716742d648e999ee08a473842498cce27420f5c24903d5239e0d080b491cb0f542c348e394860d04523463d804618f20e4c1e3009201fc22281c8861b185c186466587761992034c03b00d1238627e85031e0117ce01d8045196d17b6198818489a717cc26985ec914b03f416b4813812e040c452415982b2121440948df86820d4c5ac48dd8c26139446b44499e3e112472d4897912e0d641a28b5e91b73f247cb426b84d628d246cc1810111235e421818c8327064c5048359165d064e1a8819291a725841598a5e91a319d433787e0919f06fc8cf48cd830211aa465c0532411232617389de918f1a7c1514803900610f2462c05305452306022907c917f03f401847bd8ff2161a32fcf9318191056077812c824f0784180812688131ef432f8415081122c611883aa869b0d3452e41b19ee606c445883a31ad9210e10c82be88bf117c421488da1123eb23b3c9f701fb040407e80968aa7154c1cf42cf859e12b2372c6a70c75155e73c86e51119154e2a98556859b0b3418946dd8dba1d9a1a6ca6b069a279a45ed1c9159d22ee3ed831c9173008c0c648b78bee063245ad237092d15562ac85550a6922ce309854a91633dcc6b441d98afe0762372ce790dca104c7aa48af8d4e0762456c6a70d0122ae2b682908ecf1d9c06048a980a641a2453c4a1035522962298400910f094c44348a3868e2a0a450c3d70055219628d8864913f0704151489d94e60d1c548489b9ebe0f7244cc2b51715225e50d8347147522464f78a9f069a29da447c4e50549223679384151e3d1fe628686750ff1222626e917a910f08641ed4883945a0d645c8488189da470a43fc69f062521ee003887197ce2b92437c2e705b63722432c23121a9208e17d824510c90eae411886f1c860eac69f486f87460e9c6a348239a8638fc1d88e4e80db08cc036424d85be0932134c40d04d10076011801c8887073422146c790461b1a418c34f1061208e1a788228d43011435044038916100a31fc0230c7d16b68b685ac90db001c90045a389be168a36fc4170dbd13c601184f0892f008c24b42bb800e0aea2a4c04d0a911d5e14287568b070a1c2c146c181961b02196c141065921ae2bc857300460f6a37ec0070df90b0e00382c284f708b413d42c983ca0b22434c0072419219e159895090cb15ec011852b096214a224ac495091e2902431c4c1092a28d242ec2e705d2377212bc17b04ad200617482df1c55171618785c5088d1f0e40081e1061515262a48bb0881310243e18f1c8a8f17142a3485b9da62b4c73845c38afa170a42cc3a51dd9095e01182570679215e40f809688eb11d4295485582f61f8a428ccf70766340a427c851109d214e2b6828c8a7b214c29e8351163d214e29e8a1c90a30d641a28a78909f408c4f84495892212545d5484d82f612da425cb45068e2c7a424c3ab00a9211e5c683591455180e5d5834716b50cee34282cf8c06129a12bc257059e0cea420c84119560e94657484187660e9c68b47bd9e9e1ef482e865e8983130489c88409087040c29c484187de12142438a2e907f08bc72d44b58af21aa425a844b1f691d6e92685c3107e09022e1d24d0d52458c2e1875b038e177a41fc6a90af215cc39d81d8900f1aa40f088068eeb1dd4060483d906220ba41dcb13068e2b5a044c089073520e605080a7006118264138af480a7001c02942f38c121c6c3d382f305be189a41bc34523f920d64dc8359132120c61a98351140920be55b835913e520b630e843c905711542524829a2be0ffc3fa416f89ce13b430f816e904f3f046524825869e0d5c50a434386860d5450c48218142029c41046d58daa29f2411c34306aa281a410c4470062025c080831280df00c4919806e903f06048c1481d804e48ca40dccff1df608cc71b447b84c22e145b9847b1455098651982608bf30e2c2fc48178046177c33f481580920d72409c46f147d2046223844506451d36116874c90170d54405480f804600c2406c55901811a762ac841e829f053c34e8fa290170d0c1ab8a22900f0854402c5730af2112c3f048018c2e0c3a3ffc6171cf51b9e3738a6a8caf021c12e4653867e194c32b47fd8c6a375a3fdc15f0fe51fe62a5858489871f8c02484c28f3f03040b7879e8b1702842c547f58cb2394a3f9c3bf016d1fc61c890248fdf05a40b381a48fdb311c4cc89d88fd70e2c2ff84dd0c3d1f9e0268f8506091f8e07080df012d1f8630b80c08fbf0a84151805f0f9d1f7605382708fb71a9c1b847d98046030415286170a4e087a3ebc59d00461ab42b280c08fa30abc19147cf8386087a3e6c0c10386185c10f47c38826197a3dec65f082e3d3a3cfc65307b51dd67da861907b51dc62ef853a8caf195c1ed475d8096480a3abc04b18bd1c0620684171b251ba608190248c8f34c469c840b1a6518d631a8413082a3b7a31aced9082e3bfa30dc4111bad185e30d861707b50b6612e84ed05b1179635380230c5e12e42ef45578aae03022d8c4831f1514d63178635018110b604182a087c315441ed42b1897e0c84157c6310c72030213bc2350ee1098e25782a484b707340d14247807613f460a41f98b1219241ed41d98aca18ea057c15f02ca025a003c1d904be001c7ff81f90a1e098a003c0af04b6076412f800704c6143c32382a51f26)) (q (ReplayFast.packedGroup 6 0x88e510822301561f4a111ca21044613d445e8833249e12ac51384a9809212a42a280f7066d13d60b388bd092312b4513426189522e6407a80f70fc5088e510828b04be0984248823d064a18dc662910509ea253c111885b005d13d682992410e1d12461308a211ff60f7405180a9092241a2130c5770afe2884145825f04c208f4662816702c2008c21d831f0c2e0c4c4a7912d04460b2e4f6835114c10986510816702d2058421d843504020a2c1df857f00463fec1ee80a920d2031c366869b0a4a1394165832d062a12dc27a806f0302095c08185dd0cf614f413084c50eda1e9c3ce8893228a12742968b4c8f3b1e748138a3985b60b9c6e3479d94720bcc3ce42cb8afe008c83484e5063e0b2c51dca3b0f2112462bf802309ca1244107820d231601ba248c57f00461394192831d0c6e085c037426b84c2124413542c5858a108a510c7d3051a28f42878a20947b1f4c7428a3c9387270c7c58b16947b1f4c14681b7204228f43c849d7887a1a2c4eb8320947b0bf411b8a3b856a28d63878351068227a2519d1e511233c2413a8d0a90b70c7417d82fc8f6300bc2ab87b110b60ae444847b1846208d43d8406f8c921bfc03784a68503059c1404a2f82ce265a514c315062e1a2a513c08f10660cbc204468b8d1610f2512c04d2366285a511d26f201603d41894a21977641a250ec1c10376068a166c325064207c411b92770599285e1508497053e1a7c34d838701f23ae250ac3870545030e061909a942702149194a0d8d2e04b422380f906250b3624b829f038a0b341c34a079ff627c40e983dc93e343ac3e940d1a49e09541cf40cd819a03424f0c5d10a950b2e16590528fcb1a4c3f249df9a3e494a40ec3fb204a20746ad459b88ae166a4ecc4ad2452059c12d482b833a065c04b4689886e18c41ee85a71ebe0abc275882a8447088c3444697802e1a5a344cdb30ab232e446d851d00ae142434449d7929e451a228c6730baa114248fc91f19a1273e011857f08961a024ddc0230afe26ea4e5c0230d561a0413cc69904f1271e223831293771a0413cc69b04f109f632690610262118c223818104fa48ca4cdc64d248514260be850909fe3c9a1b7c47706dd24ee4cd893b1375270668d899b04662662224c97b089126fe1c8902a93472a844d149bb9c8239224d1cf1b080e3c9a4cdce5f1caa390a4cccf551e3e102c7a54981999234242038d1088e72cec2398b3492ff2cd42388b2692c70d4c1a08b5e88df11bc2428b409097258c594846f165511ee425835306822d8a135c26104d611ea4bec69312550cbe9278b5306720cdc2ea832e92f73c7c6ca83a71e7d124623d8477092228f24bac17908c9218e520847914790fbe43183ee92e72dd415c897292c7120c23b8b3e929f253c5a94951891e38a454d494fa49e3eb24a3c2db05d23af476791bb19e9250e16d82e90d1e3aea49dc411080a396249ccb530f323eb249bcfcb248120064008e5f05b63b2a495c6990d3e1dd242bc54f0792215a48fc8c31a19246e1d383b31e8924262778b5c908b066c3a3456b921215aa3a6c89315622a8c43c89a48e1f29741a289e68ab3420482d8dff0816379a25ec55906661c3c25e47018b2a11aa01fc03f108a1c043a64917951e2e4c44948eb80461a86350866c8e03049409188ea8c8f191c3808d7b1b05244e09181251223065c1c380ae91d3007c1ca48458482211464d88e90afa241e003890393ca23e61a88a4291d346dc422c03f087209044228c9b24620f3c25681b10ada3ec2422c03f0e9a0f643b590988f9701ec05747a9a3ee3d6a3bfc44b0cfd1df630b90908ed705940af83be8e9b00fc3718f928e7f1fc485146a1815a0294334c44516b919063578b72807f0f5401f438586aa0e122b0c4290ac1166e1e480968b33008c2cc859b0ee118d64838c26876f1ea478286691df90e161ab899a8587251c1a3893484130ecc320403f8b52326c1c2820904be0b0c01f8cf70c6a35a201fc4fd076e336401f8cf8876f13f41db80db04f6353a1dbc03b09fa091c3a68e728587340473b8d731dca036c16142098efe0e141e78c9b04820f64003893114a626745248fb10aa215b40d8877d076e35cc6538d691a9e35ac6bb820917ae1a8484143b781b633dc1d38cfa870b3ec4120877f011a326c2af83d90512062490280b50092443c7c981770376001c4348a531496131c3b5873f034e11b41db8c25070a29642508a508eff1f2c3bf89031f611dfe3e583d90efe1d5c7d8477f879e326c0038fb11c3e0f642d4807f0ada216445188f9108a1dfc76d8e331da61e1e3c391ea9147068484c477f874a3bbc7708dd30efe38d23e5cc9b04820f643e590791f62093c35488a314e1216e91789468c6b036c474885a8c3718d46e7861b1bb92036406841e921f2144653426581b60992486c6990a8d190602086409217150c32049099f520dd2483c357069e29aa477c8ef120b24141d883b31df924166ba83af1ae1240e4ca83cf0ad924060d581ff0d0923fe899924f210923ee2148d2a91e70b7c1758dc084930bac124485991f623cc1d7885891fb1a6429448fb9dba3bf41d18ef091f33b9c7808edd1a0638ec3bf8dda91ef0d0453840638382018a3c3d1750f0d23d605680a50a8d23ce76c83a91da923c61df80b091df3b7476c83b51ad1) (ReplayFast.packedGroup 6 0x8f200ec05b040a161c00e91930286012476081891b52438c0938439086a06540cd8049016601ec36782a706dd212e425897f166d0a9e02480b300f6066c42e815d0cc1049e02d8927003a050c024805b040a161c0c4919321c62ec47b1819b00924544059807b03421bfc36b8321024e0a9a3dad24102fa0c5416a414380b6303400e805b0286464c9208926828745448c982050f69007602d8587040a00744538143225e073445c8f6d0dfe06a40ba83950545050e0918125070e050a45cc01d1226229a0a1cbb11efa050c28348a780b600746068a1d119e141c0e6913f040a0b5c2c381ab0cf2229c3368435062a1d342878585095e0ab4273861e8e9b49041b7c00706dd007602d8c0d00b61d3445c801d1256249a4ddcf0d064124ae2c387e51eea495c7b18321041a0c4a3a6c05b003a303402d874c924f001c63f48b980b6161c00e9257094630343a6800718fe3d8c190904108791d3692b82051e1a3df21b7caa5155a2a9c5558aaf06de2a8a11dc8b90755007602d8205143a08ec287858509ce007211dc23b064208ec02d85870356128c606817d00b6001c3a6423b84760c9402d8a1d041a014c152423b80b608ec606470f870e13941514145a246085c34f854680b701bc02d8881028a1c3c28791db0516249c00e84c91ed9249e4dd870e90bb07340118f6302fa2ec407c8f7d024a05dc36780cd07b91c3e387884900b622040a28f63176203e47be824f051a44cc0de869911e921260be870e8fff2cbc1a38b1882fb217471e82eb1b49016e037805b050e3fec14581450afe008c0be9259009a285c107857107ba074425181a882fb06ac25183dc80b715fc0a2817d11d60494091805b051206f450b405b824604941c38439051a016c8a989130dfe0f2a0bec145225215fc0be87ff0d56128c4e589cf0fca2124108913112d11ffe387814522523d8c7d6891d069905f60a2817d09461bfc0d582890efb02b44b3417d82fa1c3e121896882fb05140118f6307ba3fec144857f0aee06ac45388cf0cf210f45a9892a828b05f4143828b028a1c3c0eac1d513e11c3e0be828705160514503417d828a01bc0be8a2112d23d8c1ee8939005e3fec144824f059a249a1a6c32307b905f60378a2102fa22044f6915717623d8c1a6417d825615fc38780230aee185c510806f0ffe1df449c817d0f52054c037828d053213ac4b48945005e179c49d885716ca35da518cf6312d11c3e510806f13da455c898870e945317844a24a21828a01bc12189bb850e1f4a4c0c9811a35215e6828cf7081633f212bc25110ad051621c825700de05122c0c833011e0cbc63c425780de26ec44091db144207cc14385810a9a440412b8f9110652886037824284af0b5412b82d293db1b0412790990519270e026835c938306c401549bb887201bc0a2806f0d5613241208211139d05160958969004a00bc4a28113028925c607e82d09093273c10c89ba89031204424492f97ee25c41a2892e8eab44cc3aa498d92f20ae45c849678ee60a8c11380b0927f2a5c15c893e92bb46144c68a9e8a5b14b458e4891841e22424a8c20f09e5142690b84e9243d132e26586b082fb14240be8e4909f63912495c92b085d251e1908a2919ca10f2380c1810e0124ce12888b091730ba416d9002857f0afc45c491f8072019a24bc497212e22c248ccd2104523a2a424cb8d08fe2eda1c7c43d071e0c8202ac91900aa21241d18ca8923308bc1d548038642200c34548dd92320ae44e648bfa21e0f72178ccc505f60bc2352c6a51cc608d466a488da28e2234401487390e62992458c387053d224614c84f290e729844998a6b1ede12149344857841e00c240fc22b046a339a344c6890f6308d41188cce8d1320fc48f4647840245522c1c01703f9088e264840880df01bc21c822289ef08d41188ccc859b32e406d8646844713dc166823d0a1e088c2c18881092d0b360378437064a0b3403745618512013c2a24223844613de037843706490c8e7fd91531ebd088e037857f086e088c11e82cd841a359213ec03b008a32c2111c287059901be111828904fa06dc43b86cd044609f427b8223051209f41e882511d0a0c8c43b828703c615fc2b086370c620c7488288dd11ae013c14c898900dd112645884488ac30c94191c323044609f427bce8508bb093c419445b83c6084414c87ba8647088c143823d04fa0a64144857f050e08f443b81b70aa2078c366820d04221eec19042b191223c7a13ecc230446226c8a9827d0aa22b3c04591a105120a1c12790ab05622e1c27b8323055e116c22e4323864a0c8c7fc87b089ef2764344832488bb00ac017893b08ba11864e08231134511764a882c31a36036c439432382ce1ac421e8323228e03ec2b042b18446226c04590ab041a093c1ee83c904fa468427b91530aa22b3c4408289050e097c22e82b105a6118422d84bf0642188440f896320a9207e49d894710b6207c4b382b91685207e20481090906270c68d887305722d947c5895c88bb2764344832084fb088c2a88289050e078c1ee889b1462454c1e4864d055e0ac4192831f02c2059c0b484bf009e166c22e8857042e09f2158c1e3047a0abc107820d06420ac40b3804f103d1c76415871c90b72cb415c89608f3b3c34192454583c60a5c1078251117d13d605280ad0061))) (q (q (ReplayFast.packedGroup 6 0x304294859482a3085421a8301047610e42ba857b00da008c2da85b302a2059c18f86170fc2208c1fd8287207e27641958a2687f705840b4816707f6490419580ad05124a244478425034e10240e0845e884b48a426d84510e0e0e1a0a8c21504760c0401181510dc61a84212817d22ae29ac1ac89e682a308ec01f83cf0b6616d41808215087201b492c915702a21ea41fcc12303790546146856d02a212b40d8819282a30594011859102a2407c7a881a8860308ec1e785b30b6a085421c843506020c540b3816907f211d48fb871107f511d623a8287092111d611e828d0ac20fee256808f081220cc8d588ec87f305a40b383150aea411c1ce832b051608f41fc81a7038205dc0bc84930b721024920888e87f302b4144857b004648a425286a30422285429583f90e010cae0b389d903550c0610a823b0b6610e40118243050e0c0435084908603090c1438d97060204bc07c832b10650c060918a14842b0fec036832504760fec10a806d050e08dc180445580ae147437e430187aa275a10ac23b07f601b401185b50b660f5421e823d06420854180847487f708ec03685150aea15ec1fd8287207e3fc401185b50b660f5421e897d0eea11542c043fb847601b428a85750af6008c2da85b307aa0f3c8ab843d12fa03042ea864107f605f424487fd14c1190600b8019073a21743888f63065611e22eac4a50e6e19448ea88b90dcd145612181f1050e0a2c11d85750af601b401185b50b660f5421e897d0eea0fec22a918d12a911560d588cf0e6e114421743fb825a45e43da423b80da00720a8c873112501b6036815103ab15f4037406d88aa08ec03681d50d5a10ec21981510b660f3c2ba857b00460c743f083fb050e40fc0d5895487f70fec8e985148b3708c411a8cb087f706ac146856d07f511ce2ac812708e6236a11dc45500da07542ba857b00461ab421d84370aca10cc0a886210d2e04ac18e92590aea097c2d983cf137e0e744118975054e08ec14492890893258c447423b8476234c244844914c111560a8806d03aa008c21b84a508760c742bd85750d5a16cc3f088430b290756037815080db07540a8806f00461ab421b860f08660c5c3108455051601bc1e791d30af6008c2d980c100da1452238c4710d5d1456144877d07f512262448b37168a123c595448989122c9c2428b2e8913120c2448b3a80db0304252873708a216542dc85152482223c2ac88db00da32e222ac15100de1154143846f846e3ec222ac1d502a201bc01186ad086e183c2198317079e0a342b685b301820b340d583fb811e102441985d521120fea166c0c10e6e11442dc9241111e0b3448941d582a201bc2ba80230d5a10dc30783cf08660c6c18b82210c42097c084812b0d2e0e740ea804903420a2c1448195145e45e44ba83370192258c22a41d580de0f3c2ba8697073a15ec01185b303aa0a1c51241d582560424110825f047a26fc0ea89750f92032411d8455962a212c59b8f8b137908ee400823b0c81032649d80c908de24ac4a141d581821294108859482a3008c36a88490b3605440118455087610dc4408287207e0752440c17d12d1212621b859b08760544011845504860a1c14581d5835607522cdc43b025610dc2198151004611540ee888107ba40ac39c832282a3008c0a884558af615d42b2831882a310dc0a8889b2342143c4244151895a1294440815103ba10cc815922482a322042a791a10a1e12b40d0828d0ada10ec219819d048605442cd437180c216b20a8c0f50a76129422a812d002a05441b88a31217e2ec241ec9a313311b560ee81d911590a9e06482a712561b5223cca5d068e29aa239c4ff15de14da237c47308de2d1423c8b3e83a3074441e468f9c6e1a3c76c49558256289a064c0c9127511c62388489174d24ae2418477091e2eda064c981133246ec78480c91e65244e4b6834712bd23fe0be8bb11ec507662bb867903b1223e59d834716351cee2b9873a890344c40be440388061202431c56d11fd2086011888e849b09b412644518a9a11422d1c0230b451cd60f2873487c3078c1f047dd839e1f72138c1e104e1205e0e788208fd71a4c3f5471581421c52402c6a910091cee0f0873a85831964160466180921982343c0810d0d167e011859e84ef1a9c40b4159807609da08cc11902b2218a2c8c9130d41163e2c785910eed11ce2398b3691ab235458848b982fa3df47b1470f820a176438748b5854a229e21681c120511b9e3738892907b15c40d44825907a229c412485d887a21747d148a786aa20f2446c351069e27fa42ec88d08791ed607a842e8b633dac76f434386862b2a25ecc2915c911fe50084618572248a185c47f13fd0a9e230893a820312f4060405b92aa0ae4584401d80b6303402d810124ae0074131c16704850076080801d0255040602d81011819049e2ac88db046632e2080c12700b6249c21c820504c60404287823711690406102924107ba1ed408080d3097d098e21c817d0dc6143c2c284af0a9e0f2a093c05b024e30320c4c9a515562ac45538aa3181216c20a1c2d505a60404810412780b6049c28785851f0e006491b84af003a081415381890a1e3e1c00c9237040a161c106814304c6432416b42a785aa3e443634189846e0a820a1c20d06160714131412780b6249c920817d1ed2) (ReplayFast.packedGroup 6 0x49c0439157120d049e0438fa51ffe0f640438fa501be05840b381d3087210d41e883bf0fc6001c46591370ba218d4481805308e60a8c19a86910996118c25384530bda049a231c65106f6118c813826b04624442328c5df0812081440e464180921fea043cfa5010e090c02580b700fe22a2043cfa502c2021c02581d30fe518d64fd832b86a22aaa043c43902c2074c7d2823d04020efc18a816707b210d41e880c70d9a22a42b68299010e001c304832b24820dec2fe87eb0bda118c13580c90c3f28e404d4609954e0d444fc45f99ef231dc55b4335866a1c4a2f6c6770ce21c4a19ac33510190b863468ed11cca0b8470644c1986213e42808f2686b70ad457242ff8c12130417f8ae2866313741ad42d98c9a356a043c08701fa0cc416c45e392fa10ba2efc685104917561738b468b4f093467845978a0215bc7d48fa08b232b7c571914d15cd16061d78b2480d301a401d91e68ac347945198f1e8a5721bc6d6451594860ad455940c383be030a27bc91b075a3c4a24dc0230185125611e81e101850ed61da8d7f1b360ebc6ca43b5876a3c941d88f52876b0ed41d98f1e8193476410280c889231b3c07e849083a31ec40e8430b960a0c2c5714491810e17b2231d15f203a097432a8462826704cc694448f896e21da244ce5d1c0a0b84764446b896e038a031c46b00c62332241c04b03f911f633f88fd0efd11de03d900088e713dc6de4471923208d41158ce088d33c9c75b8e9d049a3c92232c3af074a37d222fcd0f1a0e0eb465443ef816a067c3a343018a1a0fba15fc81d13bd0326444861f0ff10046064850d002201b431b83ee8193032415f801100da10dc180864f22351096339830180a60aba15fc011003905be49b840881930c04008c01102de03242bc85730c62008c2d982bf047a08443dd42cda2a211d215fc5b30af208dc15f40c980da2ccc0b786310c6e10cc00886ad079e10dc18d83170c4216cc212850f0192454423a8711204a1dcc0598033000e1144920855911b632e4554894915621224239886501b2165c3b140c98a1e2ccc11082cd20563df400384510a1e2b6439b8fcd0191114657d835315550b3641282cd0355109631882798a9616220b7c59d002205bc354857900461094228823d04f21a0400684d688a300440b786a907aa01b41008237100e1cec228843502ce0cac9208245042221aa195c00706562aac5588483154d11464038320884b00440b786a907aa15e42b9806d004619cc3f08425047a3e1c00c8711116910962bc86a90ae619cc3f0918708da080411b81c310d612d4122843d02ce4904195c00715622a8c55682f509890c3621e8211096905be2da801100da05bc0b3925713750bfe413848f161905be2d9806d11ca00445998b7b224205bc4dd8315086a187c0038169062a0bfc19584090dd23f2c3f881c122a21fbc186432b95f22bcc5558afb0bc62bd217fc73715b105be0368b330b6623945bd80110a1e08dc7fe858907c20bfc18a843502de0cac41942ff928e0c8417f880285e311c45d5847d17450a9e05a8049108901562e384648023004431b80110876015400880230b660a9c2b985790aca235c18e42a7879e0f54008843300da18c484785b30d5a188488382f1025626fc2128975000e309c1538866884b1cdc201c00715b10bc618e800713160bc461343ef840a17fa186d241000e20ba180c06d0b0d00460368c0d00220f3c8e985b30b6a0f5403686d722a202d481f8023064a10d40b48167061a15cc2bc83ef0cde44b4468830087df15e42b987f1063e185c13784eb08122b32186c40307de0c32201c1770e7e3212186c7f108d2490444781270c690046008805580da3032008c0110b66015418f43018f9e229c3ec40558af215cc01188050c2e0864294401180da161c18683d5079e16cc2019107002206ac0b38324802301b402a9089060220c40084301800e2e9202ac06d109e24bc180805510d10bfe3fa82ff1f99004600380108807276419243ef8a1a17e2186c06d0b0e01b483f80150a1e16d42c4855113c23ec20e8c83f1a4101b6011806d0a1a0fbc2be85770cde19d421285ff0f72169c36881d10806090c18641d18046100c036850d07de15dc3378675084a0c342ff85cd0cf61ee42d389df0b9e40b42be865d051607c4011824107ba083c22881d1025511460d584510e460ae43c844519a5e375c6e08dcf1baa374c0c8849a861b008c03683ef0a1a15dc3378675084a0c3421c857d0bfe308c3dc44258bbe159425c430d87de100c03685770afa19ec2868023084a23442ff85cd0b9e0c343e18299028e117c146845108eb0124096445f87de01b42be85770046143421288d1080617fc2e6867b0b4e277c14589c0884b01b41f7867b0046143433786750afa100c2ff84e90b9a1ee42d389df0e2e173c22f87cf193610940178969005611d423b893e88eb38dc16d8eac884b0a2c212445f8bfe173c2e68015004207f40968451805e25a4012902705b6044c6e04425836229fa201c1d507dd0fee21d85fc87df0fbc45e806c87df15d4036850d0bfa481c2e587d68233100c08c4011895600420a8cfdd10a501b603681510afa00721d5c33704aa1c2a180cea5045e08d406d8d4884770fbc2608495108d004611d840300220154515423b8d120eac118897a842b)) (q (ReplayFast.packedGroup 6 0x15fc0d491ad123a19343ba902a82db02f41e483d3047e098405e823f0a9e3dc426684a3012e05ac48e816d03510e860b58096871b3fec1518085074108fe355823f071a3f6481a438d817a1aac251891d0d0e247405e84cd0d56128c0d490df02ea154a11fc4a30d0905b68d68684817b02f41be80bd07ce02940ca8049086e05b401184cd0d56128c39086850d06437c198838b0c9e112c5d885110b8a08fc35186ea847f08fc707885907190f9e21b80bd00461aac25183e70d0a1a0c198844b0a220a521f3c37d01790e3647b8a5e86fb0f5c0364267809a0a4a0b6c4a302da18dc0ea868482db059c26686ab094605b40d4804903aa1c84342838b025a135c077828f064a06fe14b823c82db1aac251819503aa1c84342838b0ec102f61eb80bd037e0f9c0b384cd09460b340d440bd87ce0e3431b8331017a0c04006886a817b0f9c0b3869707fa0e3431b90f504ba36a4153837d13a610c41e68167054e042426684a30352099c0b689ab15c2253456d8adf096602f4321438d87ce128c1c643fd854e44aa1f4c0f50fc50f9e1be83d707aa090c606438f8d3e1bfc3fc873c871b0044342437d83fe128c92b868486df18dc896436ba32242f435f41a59fce02240d2436981da00dc28d86b50e92163c3bb922107e20e3405f83c286cb0d441a78086866700f440887e286270da42f742e580da0a52170c15d119d06061128180857b078445b4087810e0b944ff4087810e28141a989f2810f021c4f282e11322000486e4087810e2804263876d0e361aa402988190b6e15cc2bc831312fa185c4fe89f5221a457415e820111690c4e35480c104de112c108914e810f021c23043038c26440a170c825010e248c15989e508fe014c1708a030eb60abc32786c685c30b944ff89fb098e1db43d380531032413c4fe83030ae615e425a897d04220b82181c6a910d9021e17283d91402014c15a89e506064824100820d010d0c0e17289ff07b2280426382b513ca1db438d805324120df410089f522ba10cc4fe42e587aa280415c83d712450b86137914e84c3153c8df402d80020684130401b803600b4096405d8a460172167c03916150a6e1728c0684970f6400840c5818a19120c4c29b17b904068aa8a6c807b04040e790eb0202073c01e800101be05be0778474820300f4047c0010255021e0038001140627d44c8915513fd00f6125808f143e092c01e8087047a023c000832107b2161c10286a702860a643188100811f092c786824b2482021c01e800107b2161c1908425115a10cc327864d06dd021e01e83d900dd00f61eb82e10c7218c40c480e101be092c11e803d014e02840f083d10a26083c10880310ae21b7404381031f861c04252403d85c20c5c01e824b0002001c0b7403d8312092c17086310c720a3c05580e101be08f42198299059e1a14419808f1f9a00f420442e184960b820c4c3d7049608f47ae800705c20c5c0db8c33000205be31c80c9031205bc31a42e1800226ea164c6230b5e0b82158c48b0615092e11b88cb01860a1411b82fc83a7084c25b4181914a0c4a0b5c42b0dd1049e1b280590d6d017602e824a818706dc61980c2813f13ac2538429013d032626482ce81870f5c1e880c3019218e415482cf0bbd032611b800107b2032410288890a1e0f844eb40c9836e000411b868b10060e3c4a389d7066615b484e8a112411030e1e883d707b201bc148856d018618e416786850f82064a061c3d900de0a440f88877046e26241eb80010d160c841648946805331bc29b4001887600040e980291f4a18f4061402983a600a4000863f02d5030e06f86608053059c0c080df000200a40b084bf02e6008c41c8989042e0c7a014c0290002493412183e7009a048c06480c3028220e2064c0010246049406484c30187030c24a40c9800202ac24d402987ae0f4421a812702c2059c18a800103a60f6401482b10bba032494a80df0fc6136c4f185070ece05e47f2836f000e1644568861e8563000418a81d30302029c06f87e30ae2141c0bc898912e20dbc11b924083034a54000412782ce00040559294810f008c289877e8003021c000802303a63e9405180a90561018e420845e80030f441ec808700de0dac147856d02c20a543f180df0152008c0b38001086a10ec21c81d3063e06042ee83fb06f6018c91e826b0922093c29e8791098a1db43d3812711264514296418187b2021c037829502c2059c21a81810d0a023c419840910aa060c1fe418188760c7c1e883d9010e01bc147856d052a02a401181610872129c22c84530301018e2b684a708b2018c14c83030bd90dae043800106d642bc8b9436b83a63e9406f8087050a058405483d900de059c21c836b050a129c25683e9176a28521b5c685144d06060c0821700c5000604381d3005200046cb8fa501460ac606f881506d50006043802903a60f44110843904be054c1ec80d502ce058403780c7215e0cb487586cd096e060446c8103094e09ac2658e1f0562000404d84ba80030ee42b086f50de24444364870d00020aec2d78d22899708dc142829e8977352c66742b18562390a244c97b15da1de20ecc67b03b1118e32782aa88b3116425343358a86165a093c4890b5e2a6205bcdb71d0e103473e408788763e9406f8087024e012c0e980b700fa01fc36784ba824f) (q (ReplayFast.packedGroup 6 0xa141458055055e04ec0248699061e0c1c19c8b99034206540cd80a5076e10548bc84e711be2cba0acc03b02b10abe1d58055050a49dc47a8a22827701244cb813b0b8901561d583250c26120c27084df210e0a1414580230092265c095847522f204ec50681a1032a066c94480ef0d0a3fec14e80550cb60aba1d5c1670756012407c82850a92120c27082d5025e0124052913307f224321d5c2850046012423b83ab019e119223bd087050a0a2c024847711620a8409189b7106511de0248476888313fc2208049007e11de1fc82ba888313fc23b80a5051604842898077033606540d082851f6206f407d80ef0bfa1ce427383b723e62ddc5c48ef31dfe110477c45138516024a23bc28508ee426227fc1670516458c011804901260c8419282371419139e42c83c90b8d06b634986990d3e06b2261c001025112ee020874e89672a1c0d08380883f107c32b81a289473204836449b800200f41924499807a090a24ac001064912462488f9913cd124608787e888cb25ac81644618d4e0cea22cc45914320d045044459868a0d4458c4327800200aa0fcc50d069215340fc42bb800205940af88f080a3035412f84b700a2254a068c6f10e1a0aea05ec459017a0c9c6b340bd9d9e03442d78ed108b216a406a846100da02d42c380bd0fa511861449205016a44bc2c340d181a238c476780071d7a0dac67a445981a238c4767800719ea09d475e438d80b243c21c0c1650c810dae27f82330f0d046e27f811b1f650b3e27f823300b20b3a068c0d11d650c9e06d8cf484970f6403640d181a2092c13dc03d0021092e847824b00dd034675d8ed101a23b3c67a803b02b233bc1d783a51ace3b2c761802d805a0c9a068cecf1d760dac6e68cf51da203441ec8001007a3ffc05582350b5e46e2068ced10a060dac67a80d1046e39bc2d7827a81a3012c6e68037090602e47ff84df02b208d41d783a51d963b0c04091a701a23f5c0588db9123a22721b5cdcd19ea3b446b38cef0506062c75d85030f661cc436980db000505662d784f9000e056426a856a858b207c3ca42938d523032133c8cb000e291c4548551083e0a5c5d681c7868a021a04ec237064901de12b802304ce01dc04e88ef132a128433886770a2e33a41498511035b03041a490f50359027604e807704ce095c12f81a5015602941c090df10b2071c1dd82c50a22120c1b58edb19ee3b4c28d92210f062c8a1b5c22111c20ebc77d8cff1dc616bc1b542c5858a0ebc77d8cff103638dc43e8ee2858b3b6c67b8ed3058a38ca1c0c1a504ce02ac12b84a10ce20f4c6168fd7069243d204ec07704ce095c04e8edd120a265425086710cee145c674829306920e2c5a5409d84ae02ac6818edd04ce069404e91b71c76090c1ee896922520c8c16d84a1248a3ac204ecf01046a2384288875709060274773836b8a3601648f587810d6a48841c183bb083a0f742e1843c813b16a43e9407784ce095c12f80771dba3c04470809d06d61bdc681888b08461ca471d86b90a22120c1108ee700b247ac15c879686d71cc44458d02813b095c03b8edd1aea01044708c3f04ae01dc0c38d7504be000c06d8d0280ef01dc76d8257013908fe8948b5680ef095c03b809da36e16bc894898680ef01dc056825711c2197404e8dd9008a097c9088f9d0e62150c37b8e9911920a1471c409d8342066c8bc8efb0ebe3bdc202823e80ef095c470825f0cba061c1c68d73008201dc777836b1d32145c7d787270e621cb439586b50da61d943c5809d000615bc00484d50a7e454c77d865d030e10fc24c911907023b921c6c2570522095c470825f0cba061c22c856f0f1e1cbc445838d00ee329a22cc541071b095c133846108ca06ac1c684050922454c48e845922f112466d490351dd5119612f865d0a2e35b4232878f0b5e1342232c04104ae23848e2438d84be06ac7769153123a45e4026838c88c344a411f41c787ba071c1ce4459809a0a521c6c81b0d1d01de03b8a85217a4342133c26701564a541338257039e1a140cb86cb038a29a2133c1a504ae0c3c372843d071a1aa434289b7004611947dd81b9038a18940a6845908c21eb4133844c891723cc43a8ddc88cb0e3435481a504ae26dc342830f0dca10f41ee842b08ca11fc06984da88ff28743d6829088cb095c0698424871b3a1412b89b70cfe3f5434281a507a6145c1c644618d2e411a22fc64b0ab910be217845980461894467442590561a121fec493039a10f21f3c9b722cd0f4e7af91b707b90f1e8b284c6861f1a4c94042579d0a01b20f5ce35074a38ea0d2c3d5017905b628281ea817b0f3405e84cd094610c41e3891d04ae069425186ab02da1a0c32480bd099a069c0bb81c10e7a437c92384390bf610dc1e9830f207206021e9cd6510b10f1e0b686ab0946266c34143318d0a1a0c19885110895095e25186ab02da10dc01183d3087213343af80bd11420f1c0d581a70e7a107c0b980ad04ae16b21e9c4e709be43d433e43c782da02f426684a3034e1cf444f43019bd211946f283a91bc108fe5aa8341164d084e1908213064905b61ea83d706fa10dc180801c817b02f411f854f1ee21334251816d23a606a20b6c0bd047e153c7b884cd0d56128c1e9816d09d208140d489cf235e46b20b6c0bd078e008c11f854f1ee2133435584a302da) (ReplayFast.packedGroup 6 0x2fc0c380dd1ca209fc46482e70dea1b648bb8005022e3d1c20680e5017503760c381531e260aec6fb850301ba3d1c2888435087609a479d90ad1b52468a06ec187057637dc281841705d60b8a05fcf13075e3cfc26480690002008c15d8df70a0602d48fb8b01017e39440258435095a129c32688cd23d22ed427940bf84be02fc0a982e7202e02ee79d85cd23bd01a678983af1e7e157c03480bb09920f4c25640bf8bae3d1a05dcf13075e3cfc0cf8069057637dc281855f099203747a38105081a02fc79d81551ca209fc46486ed0d6a042c79f8f471a2a055405d84c9083a3cb402c8eef0c6e0e0c1bf8fc50a3e0eec1e18e8307ba1d0c14b90790f4e0cbc14786a90c5620ea0aac5cd09ae3bba082cf3f1a2a13240c380230216041426d862508563cec07688c105ce278c7284105838a3cfc2648187008a04147778f3b01da18dc7dd85c91182135c1738e50820b107405d8f3f09923cb402c83770e4e1ad41c1837f1f8a147c1dd83c31d060f743a082970b3a1da419785b7098a1aa430140dd9e260ebc79f84c9030e01a415d8df7008a140c0468c83082e0bac33389d10dbe3cec75f81050bb210040b58da90176260c4ed8bab098a03743b48155118203a435e40699e260ebc79f82bb1bee011428180e101be02fc03481870142029c26d84c900460f940858f4705d6199c4e886df1e763afc2ec816a821710f431b8eee817f105c2068f471e7617341d5881280d33c4c1d78f3f0576001c68a80690e3e3942034cdf70a0601141bb87271e7e13241b180691dde12541ec8b371672282c44283d1098a16ac0858b310ed202fc870449585d60b747a38ebf07df14441b740699a2a035403480591e590aee024812983420aec09483e981ee0fa48fb42bb8342012415d416b833e05ac26d40b381660fbc03d816a89131a7c3f5436d839e0db223bc503250d072600081c888eb232c32f445f8abe1302062c3d90189110634c88fa83c307843ee401b803628321c2c1cf0b150db60f0871483cb0794387434380461dfa154c3851069078e0f18886854b14344684289933a0004498426791be1ffa0fdc3d9052a03141464181802216da0a8c79d0641053e000803d063903161eb818102a200040f18477018a15fc0a7920908be0db437f8441094e10f41f98afc829f031414484770afe0544000855103c60a641e8837d00de445c45781b10ce619e40e1859f1f6a10f2062c0070302021c029847700020aa423a80c5003e448c1ca864f0fa207ea062c477055211d406281b7018e014c15280070302021c0a781fba2ae23e20a7c88900a6001c0c085d1243e13ac814901d202607ec1a184890f62099a062c0c700a60a9423b818102a203840628889029d11de2c3824f030220ca23ac1510931053e8c98499018e0a6410f92050c9e1f6c0708001087a12540a74181800211d412b81a508ee139c3398205030213ac3ed882c8303031c0e781e30d3e0a640c0814b102e43aa23bc47502a211dc25e44e7818e11d412b81cf02a215440f1913b0dfe481438a82a4897b2ecc0e781e3240a1c5437f920888ef11d412b8205018e2ecc90280a709b61c64627902888eb3a142c341518a1a054491b445f818e20820a8c28700de0a242a8920b159e0df41e881510361115611e8324888301bc0ec43ed800e12f21bec06d018e008c1f682570afe116432790cb08ca093c27285cf0d020df43aa43ed80da095c34a909508b109d606384f081a3469c22784ed23e610043a58102818737ac0618e0d04ea0ebc70384c9198637c470580c31c1a37ac068830b807616bc5788665080d09ee1dd83dc84eb330c6f580c31c1a056470540c39c1609ec0618db1000e01b406a8275198509ee13d80c31b62001c0688cc304860c2c06a8c0c84f7030c6d8800701a209ec60680d50616330a061d1931bba0fb4061801087db03446ee806f211d0c2e705827584ea37c2068ccc301a238341858d391c1630146f8436b87660562185c30b1bf603447068cc31c1637ac1d2815886170344706830b1b620f643ab8dbf0a86076c0408e0b09f2330c11a85a91bd60d8c01d8159075e381c6f891eb080e146c3c0878507761ddc35a872f073645fc1bb844f07c63802185ce0b000e0dac66140d181a2330c11a8e0a81a3382c0038cc30b5203441858db081a303448c98d3881a3092c66183d901a236c400380db12620fb411b8ddc87db382c66185a908aa36ea068ccc31c1616a406d80d107d9101e27e8235221248821b5c5a906170dac6f842b18a9e113c4048ce9004e100429c84e10cf216d48d0405f9602017c03084da83f7021c18582b103f50eae2e6816a86730f942f142cd859a16c477f42cd859a3bd42058ed8859b3dac2038ed682771d5c09d915100920b3409d8fff046e22c2166c3390336065409d8fff0046090435182cd0f9613ba166c13b05990ce609d80b4860f3d540ac8d248277015409d823703e60a141458a2505421be4451873d23fd0abe0d08684853b168422f413b82761dac011805502764264052832d09dd04ee220828b02762e6403b898d014a066c0ca81a1009245e42738414827704ec5cc804900aa19740cd82410bfa1054860829d0b960d2209dc28b173206841db40558756421c220828b00aa04ec0d08685063a0edc4ae413b87562e6202ac3ab210e))))) (q (q (q (ReplayFast.packedGroup 6 0x15464d80e9197e105c20682c503da3472074c221009a421c162840b03d2347202ac0d7198a08841158c9b00aa32cc0269087058a102c0f48cde80ab105c20682c503da337a005c0d7198a088400580e901d608ac02a8ca3082e012c8b982c481d703a406b800b198a0884656804b22e60b140778417197d03a606b800b198a08846a882350452012c8b982c501de105c6db40d781ae08d41148e7c81af34341158cda8017331411081f7001601546568cbf207e421c0c482c5177202e407585a719d5015666282210456328c659903f1772015405c818907b2000405585af09521e42005c1f7000e3314110800b01ae32b481f804b031245cc16280b90cce0cd467540d783ee001c662822109fa08ac1bc8ca30e5640fc3c580b90312035c66b400b83ee001c6628221001608ac651903f009602e4241818922e6335c26f85af074a0ebc162854322de33742388667021602044048cde801707dc6628221195a40fc025818901d2002a0fbc007198a08846a88235045240fc0258e8f03fa07dc8b980b909be13841628e670cce09342a18e6b01d636dc2cb800b075e3f747eb84710792493c452874b05ad07be3338ff709a2136429985ea83db173426b41e982ce45e2077c04902760004063812d0256066c07740d98906137c06c41b7818e093c14f84e3015206da0edc24f05460a7c107869b0062213419e41d7849e125a0dac57d07cd05ee127833703821192018c023049e1b0419e828d02f607c4018816b841e22c20aac80d053242c2094c59d184504764c78115133d045e33d88bc80af07ec172402980ae00ec27e851d005104363c5847682171e343c9878909f616fc189852f0bd504163388677038503f628684b1069103b60ea908e81d7015400080ab24dd03a604090aa81cf4a5450e8f9312d102fe333826d017d0376003808681b33fec7ee40bf865202fa066c04b050a159a05dc3b3017502fe1af829a81770a0c059c6670a021c0a030c06109b2165a042c2b312dd01ee034801080e70044035c3d900de01a606288a880c314042f887a10f7d017615a8a8280a30f6c225854b0d0500ce0178a2912b9004e04280cd0739001600283a5075a35fc00981e7000a0e9400580491bce01440038033000202a4053849908e6021c4ce8111149900ce00580330026141400283a500d201246f382e7000e07bc378878b00a23c9c2a0916f0b52132444d4051800a0e940098069001600cc0248de705ce34340f381d700a200040548473000e07a44d2805d0dd9014600283a500a201a202ec5dd1db6132431b807b11260f1c59b40518abe3b6c26483d323fd002e00283a500d2004c00582bb05ce379a005c0070016004c2828005074a343401c81ef0de21e2c37a86c90dda1ccc03484c900a2343401c81e701aa11cc03580591e150146058807300c1002e0098505000a0e94686803903de014403483a90342379c7938d0d00721bd436c805d030e08bc37a86c90dda00e47938c6d03ae132403d81ed22e2002c07380e90832247c3a880d90d7901ee35a836702a6043476d8637087a107478580590d660e241bf405d830e047c07680eb1e363adc76d805d23fd014600283a518da01a400985410176379c1768d0d00a209fc7de86670de61bc43c9878b0f8a134c8b785bd0b7616ac3bd87a50c5101862a084ad094e197421f8569072e16a413d40518bba14140f3854120b6132403084ad094e197421f807b04be1e8c37686f10e661e2c2b485a900a20f7405883bb00e60e5a028cd0d03ce038406f84730206008c028407b816a035424c8473000e0a24088808680c3416c68685dd03ce15040cc819f004609fc7de86f10f1645bc2d480bf00f6037c24c80a10fc6040c23a8061006101ee82d8c5f01663a742ec807b1d6d02fe26480ab113502ee094806880f302c463e80b480d300141d283a91e3d004e00283a507523c7c00283ad074a39146bf804b0026379c0d0813b07d2130a033c511170101762508b52802700141d283ad1afe01a476d8d0d0eae3a7403c81db009631b41b3803700ba02ec08e91731cfa088402b83730e121c1436480130df6019c07380e901d6081c10180d9036a148489240bb80ba00dc3ab8e9d04da157c793845f0cce01ec75b8f2705d61d5c02580bb02d20584478818713a2253c78d40bb899227141f3889a80f70bac075807a80bb017417582dd1e4e0fbc75b405d806e1d5c025855f017e0174110822922e639f405d805f030e04448fb850908d102fe01b8757016a061c4f180ba80bb13240a987571d3a09b403c81090096077c2a0855f00ba061c0cf90470176144431b84d721ea10f42e6833881773a74136855f1e4e117c33389d11e360cbc7d684691d6e043403dc5c1058d01763ab8e9d009602c4580807b1e16017473e8237023a1f1c17d84691d6e0954088832913d101a61d283ad1afe012c1b380df00d20a1405180ab1d3a01e405d8edb023a0a7a05dcd0d006e037c070804b03be157c05f8edb03be012c05d40bf9e4e3a740ed81090abe156478d846901da2d8407e879b084200c205dc4c90192129c31c8453066501a6686803701be038402581df0e32014c3f18069030e02844f18f2708be199c17589d11e36040c1b8803080d3014c3ae4005800a36242af84f6800b01a40a98f13075e3cfc15d8df7008a) (ReplayFast.packedGroup 6 0x112c151873d09da09dc1b08afc82031f0400640f386423c340f981f1007a44b44e340e38002105402480e281db04e430384c7084e42cc3b6876900b21e9c3a081390c0e109c13991450f6e458485985bf0a6200dc1b48e7e81d31f8438840d78422035a007d157000e29348ab8007133a291409b80230bba014c521811302ae1b843d58353093a296452b86a701e617dc2fa862d06923034007805c81af43ec41040999016026205dc2b3056a256c1ec8b10816f493c0b88993013320dc0434061842e151a02ec4e520d100ae16e82df01850036030800d0056035a006c3d9001a0174354801120f10176030800707b20f54571800d15d201745738011012501760308007005602dc55d402b80c2014c015820d00ba232c1f68007154e020c1a98ae881070a84354826f010641e202ec061001a00ac003831715ce03b44d58aa70c3a2b7c3fb8adc801b0184029802b001a0c0c015809907aa43e4006802300c2014c04c802b01261d6c5bd80bb0c0a001c02e89ab157604dc57184c70eda1c6c17b40bb83f20c6204cc06101ad0036030805d00a600ac04c800d24120834074409980c2001c015809901762aea04cc061000e2b9c02e89ab00560f5443c8ae280c301842ce90c70056018404c82671c5e42fc0858120810b06941ee4017802e0212030c0991d0a0182059c24f02020a3a030c09910b60d4c4c691290682018415c896e80df0f640374099805602640758458813302cc04c835110b502ce05986a90325042e2ba857b0b3a008c12790931f62070410883db0f3e174c3294101846e07cc0f881d681e317dc2fa827481db00ac18a805c81af0fb407683d701ad03b6003860881d30f5c07440eb818e008c0ed40d7839e031c0158023000e2b8c4658abb0402083c875838501ad03a6003805313562aec5718ae70c8e4822073c06d051d003642d800d07d902ee1068240801b00341a88099945a0ae4494400d80ba3a1403b800d131a026442d80e712e617a405d40e780ba3a1400688dd022625ca05dccb7018622f46ed8dd902b2373a04cc02b048200ac121802b00ba083c03b81f10d2e1cd40bd8266801b00ac02e8077001a3a142fe8b771e063b7c682815900da3c12006c0230126183c1218319001a430202ec02b048600ac02e859d0046001c1208201041a08441ea843b01322aec5738ae301762ba407984b501af321c56f40bb800e01741ea8ae3016f3a3456e40998056017421d83cf07aa0904107859d0002008c86381f100da01040908027027e242405885fd16ee22ac7088e1302323c8c1838f5680bb000402e86d0810b009c499405d80ba00041f68ffb04a2008c015910f041e13bc06981651386090a02ec00100ba2634042835312c1021615c8353165901861a88341047e28b202ec02b048600041f6903d112a01747fd828504b6116202ec0010da101064a885ac80570214193802b010a21ea015c0b7010a0104015855f00da0df40638a6900c2425402e8883246202642c685330edd00ae05d808500560a4205dc0b7010a010406b8ffb051e0f7404c804b018e028c03082fd08ca080427180e701d2455405d40e9856a2d3a073c0410202268206bc0850057093c0158061818e018205bc8a1010b02dc06b83d910d20f643548691056625e41ac89291c5e0d1c04240d787b221a43548a830d2248c4717834714e102de1ec8869016701b483c405d813202cc246805c8167035c4f54099913229f202ec05d172101060208a8101320acc4bb409980822a041ec82b5171d0106020809907b202cc05b82b51105035e15a8a2c81770ad44e640b787b2001c742835a816702640638007149229a49184099805621a4037c06d01250106020806f07b21aa42db857d10d101be020802b000e21c406390cb00c329a422c40558bea17dc0f1831c808316740208b8f056a2a02020c05306fa16942d0869b04ed003e327880c801733cc65f4009886a0ffa001c0030456035c27e80b700aa002c0208007198a088400481890b5e1efc1d98209167a1c9c396872b1216136466e87490f261e2c66b81ef09a20b14335908722e611c4659801923c2337c8f683f0801333140018c9b0456035c27e80b700aa002c046800703be08842879259211e01bc14381fd207615d466b801700ea12ec2da85b3074e0ec466e847118ba47ec10a87e10aca0c7a001c0b700aa002c06b8cc50442326c0019009211e497c037400399c60104046800704421efc1d987270e623e2436d86d300c20b148439173197e412c00c87250006002400782b7023e082416e84d519e2082c17789f680c31efc395878b0e5a1e4c39886d30e4e3e241d98041000e088405980611c5a3fdc16f8cbf056e13546788ff1013213840048f7d05de082a05bc05501ae002c6628c9b01760b1411a822901b602dc6db80070442062c0738e8f0f7e0ecc61e40e78c6e03b42fe40bb846a08a466280d70016015406d8c9b016e36dc04680070442062c17580611d1e423c03780e707b22492030c2eb0766199c03040b78082001c0ef8221009a49648438ff11d1e0b1426f87bf07661cc4396872b0da61e4c3c58003245a061c74180bb03220b7c2388e6b08ae03e400980f080ab035c662822100aa08d41148c9b016e36dc0269087058a102c0f48e86816f042420b80b703da0b1202ac0d7198a)) (q (ReplayFast.packedGroup 6 0x25c2a88055225e1a5c12e40d78a1a089c25782a280a3021404b867b00a2098c81b405180a2025a057c085012e1434902912f0b9e0f84108823c812f025c057814101fd02be08280af00aa021401186a70bee17d487281550c96035c2254155810a02bc1a44141820a015404289e3120104162508323001e02bc0d2916707b902be02a8052812f015404b80af0e7a04140a081c9054505060928123070d041604b873d010a01540e681a7044e05dc81b831b21ea107c15140af812e0154480809704c606aa04bc055010a19dc0578105048605040cb8125024602bc0e682e1070e025a0a0c0af010a01540e68a1d20ea19b431b90f5083e2312082c1ff0cda135c029838a815f0214007805522a2239c0e681a5015e0c5418d90f513ee44bc20f91b70fa502be02a808513c6090a02ac00f00da041402a80770282066405741418046041414a80ad00aa01dc63e844509b60684371410580aa01dc042802302aa041484386a0820b015403b8d97001e008c08286a1024604ec4488290820b090402ac085020a135c02a80850cee003c0d281290715041608281d5001e06948db88be820b01540ea8295033e02b41478c7d010a19c433b800f0046041402f8253052e0a642f281fb089a0304106848880ab0754042814102e606640a881d5028202140b98199051e17dc2aa805483330a54147873d22ce003c0d281cd07f2089c0d3817922a60f2a0b9c511046e46cc24181aa8283075405740cb9eda07b411340af8e7a459c0cc405588b60152050c7350b890216042814102e5021605080af010a1a12057c173039a0284011817721c6096430a81a7141e13ba042c1b5010a028437f408582e602140578023085a0a8c10781c5019624220dac173039a02842a89205227505ce05086ff014205cc0da81211f6d06d6050808500ee05cc3548615015e1d6c01181a5061a10b20b9c0850142003c34287e50dca0072050c4a1001e069409480a1218e0d32050c4a1001e069405086a90699028600780af034a04a4250808500460284339834d0eb615e42b98775048602140d29257232619b421e40a1801e0694250867f02420d32042c0a102e6003c04281b5003a1a120dac4a10645021600780848333003c0d288be82e7003c00880af0d4e05cc3d78343136e02bc011821108f905ce353921d0d4e003c0d2886d2235033e786804d003502be0cc805102e602bc0cc800f004606d46068053052600342bc857301a6033c50981b1007e19cc3e641b5815e07140b981b5001e0a9a057c00f02e602bc074d001181902be0cc8173036a003c0118551015e193c89780f9181a014c149857901d102be0cc855102e606d432b8395015e1a5a0fdc29704e107e6293821f11d21f7a0dac00702e60664847800f131606040be419982e6003c1f38c0c82e7050403b831d04ae07e434289b7036a003c01181a503f602940568199033e111c0b9809683f7003c23f41f984ae0c3c34282af033a0a54148804d082a0a5c00d4141801e07e4036812502460e1c4db8425028213ca0fcc1b5001e06940aa8685136e07e450e82910a2e0f2a0fcc00f11d605543428199097e06d40d2817381a60f720aac00f00d902861f380518022003e5d980ab00d2003c3428023001e00040e7875f1766037c05080a701560f640288447012e05cc2b8838f21be27544e385c5043a0af410940519766029c055800f0002073c3af80df014207e435385f70bea07ec2b890df00a21a0c0aa821a83f72ecc06f81cf001e038c0d341f9800243d4190800d0287463c42c400f9766037c05080a70002069426d802307ca10f40d28bb30342029c01180a101be136c1f28447094202ac0a181f90ce200042fb85f5001e139429a400f93c6090c00741f98002053c18786e50879050e1ec80c50ce619ec8c98755040a050c3a641ed818e04ea0c0c053181a0a4c0c041e3800e07b40f1815786a2055a0f7c00703de294a0abc3d900a64a5c0ab41f78002001c1ec89b500a60ad494b828883eb0ad44da41ef856a2c220f1c00703c607bc826813706a22a8a0f7c007030e223455841e3800e078c00081ed86a225220f1c00706a226920edce912099075e01181d703b617d433780fc83b7092c0eb850d0d5a18b413c41d787b2092c36b86ad002218ec0ee86132326090c3e7803e8323473c1ce4163874600320aec0b102ba058c1df418b875e00320c4c1fb00d905661e8806c82af001c28a41499ee202ba09ccd251cbe0b3c799410b80460e1c1288445012d00be066802e81bb052425b40cd81ba031c53483d9019a03ce51b83511671033615a80dd019a031c53482ca81bb03341ec800715ee0ad452640cd8002033406e80071196014c4d682010422083455f810b07ae2bd48aa8af90c5a0af2075c3851759037606680dd01d6042a06ecacd01ba03cc085c451069e0d5c59d40f3818e0db45d640dd81ba0d5419540cd80460332075c0c724120a7c06289b6819b03ac0638e85112e0334904829f0b461a6c2d280c504ee3074904869f002e000407940cd8002083406683210c6e053a066c21101d63a1444b80c7000203341eb887703f607cc0f884f1089613b4085843d07ee178c02085cd07e61a540fa410b8ee21eea066c20f042203ac7428897018e12dc07081030146031c00083d7048607cc066919309e2) (ReplayFast.packedGroup 6 0x21e00380bb010e2c341a98ab0810f452c003810906b2021c029800f0642083415080bb012203b41c981bb0382031408881a2818b003c1068007018a189c30280ce8213003c19080bb01da0e4c029820d05420244263882508061db43a9810902231d5c11e4109800e26e40e281bb0382407c0d1846d021245840628afb1606106c30e83df1f7503b6048892706a602ec0b740eb800e07244a540e3800e24544da405b800e016a05dc0910022001c048805100a6459c4938351010d029e179876c81230f5c003809100a2021c06a80ba8123003c05383d70122014c904820f0402031c01180cd01c6000407582a881c7000400389b913661214262834713521db438d8759135e066409e860b0306196417c40a7818e038c0668091026e014c0cb80a707ae001c17f808702220f642568e05209a158a053c00f00a60f5c0e780c72412083c0118bad1072040c053857101d641a41e8856d1f8612940d091a90d390246029800f252e001c551800700a6003c94b9209018e08440488ac701da049c0718058824f014c0079297000e000455c89a681db001c0078053007a2a8c31782bd06a62b22048c00700a6003c94b8001134e482410780c700460f5c0768ac101d6021c093809081db001c029800f252e0f5c5618001134e0f64562885f10c20354110916101da45342078272824f00044d38111157d02460038053001e4a5c561800700a6003c94b83d9158a217c06a8221210606cc0d7813507a22af4263859302b61da43a0908b078a00343ea83890122049a0e4c2b9158905be00388d4818b17e45ff409f81f617340b7408f82ce04ac02891fe80bb04bc096805107f50076264801d0afe008c0ec808f000201dc062867b094e10f409580cd18f20fcc02e408f80da007633d81cb0cf207243088051003a10c4253808f019a31e4158845300a6027a0e4c05103aa10ec00381c883ab072c33d801d0002132421e41cb8af2008c0e584b110d613ac293803e839719ec339904500a613a402885730cf619cc82280230cf212d41ea8391079e441c18284a7038246a432b9000839304ac819805881cf000407341c78e460ae43f64045808e09f2021c045008635520dac32100b106460288b48831700147a9418185ce0ba4061415991760c920a3c147091d03a6074908c82af301478240599b9e37640c581571bb632dc0c08d2f02b2003406d8235074e374c2a7920b0322325c02c8dd0832305640ab8ddb056231e20c5c1811a5e32dc2d480db046a091c6e84181830236940ab8ddb196e3764119850b0486001c0b180d512ae37420c0c1572326376a0abc5f3196e37640ab87290d7226146e8416380da003a0acc1591a5e375c00683b11b9d05666eb8dcf0302373c6eb815903160f3c0b1415982b2058e8e981631ba5062e6e78dd70b0e014400680b507460f448e98dd28303062c6ed41578a060dd41bb81570186373c1d983a5075e34bc6e98dd7010247ec61683490992374465b8dd90abe16bc185840722ce0eec0c841578bba373c63c861b07660e9469780d11ba5020e2f480c2801f001c011800f07b2232c4548201052e020c0f7815703022b540e383d9000e01441a38b1083030f6400382590302021c0e78bad014e089422383e5098e2b1417a8afe83030f6400383511565055e00780cd03920ad400783d9010607bc0ab800720b1055e00781c9036a060400381cf02ae021a0e4c00f00020f6400381f5133906d600783d9010607bc4658201000e06d40e49155198107260038c38836b001c52a8ac50d762c3a0c0c00f07b2014c8758773011a020c0f78007119622a414b80d5224607dc10c81e1010e0334088848703b502ee0f180cc81070f5c007c0bb0526303401180530b6e15cc2bc800f100a086430b8082801f02ec606829300a616dc0c08053017630342b983cf222e0f542bc800d001e0a4c028803f036219cc27581c303f20b0425340bb800e02ec0da8a58817702ec0dac00706a6262a05dc0070175002e2cd800a83570f5421e41a18992489a0ccc9b107d626ba060c6710cee03020cbc0c520d105d667b8d0310a21d120b9c5cb039505be02690c100a204ba098c467026232042ca40e3800204ac0e780e281bb21dc0a680dc8127075c049400f87b215f400780b482bb07ac7194155809205745cc41418ada0a3c760403980723dfa027c0ad009d04164129133080503f625283f5244d03a62b6900081af28ec7638c0c815f093c493409780020dbc2fb8511010b3da422a405580461392028c0af001f025c042850d001e44bc21d912c801f035c042867b00a20154007920501fa089c07440fd81ae025c02a800f02be0a9a06bc097039a021433d805100aa003c7b681a9203e05d41ca80e8812f0214337867500a2025c18e83251166179204bc0850a1a19bc02a8023035a025c2fa80fd0ff1025e042805100aa143404b912d22ae001c89788e2815f014402a800f00a6459c606409780a20154879808480a3015404280970cf601440ff9193035501460828085012e19ec02a800f00a20714153822680a304140578051010a025c33d80552002035c0cd816e820b021404b867b1eda04144638085012e19bc33a805500a60302082c085012e19ec7ba81ab0a1a015400780230aa244ec0e681050b9e3ddc1f082a50c2e14940088310820b))) (q (q (ReplayFast.packedGroup 6 0x10ec0efc0a922ae041a0edc0a90326075c24541d9887600920ebc2d105a6008491a4199810600ba08bc2b9022d064615c813c81531ab405441078326018415c810700a20d4c0e440d380c2064c15c8353039201441a8813c8143034c0c88790809b01342798027014102ee31b816702c617f409580bb0d2e3f641cf40458466108c869819880870a5c2784039808a00e402141d585b6370a08dc3470299043621b803c8137026c1808fb302361bc47848f2b021a3cc20e9c4c901e1028e1ea84ac807b3fec07840238046028a000c0010079060e011818280f3000403c41078002041a02dc00100b503ae00080ea819f000406741c78002071a0a0c00102810556000815481af000406b40af800202ba098c0230261073e01184f48397008c3344129800204a2019c001006505fe011817e80bf000402f41ad804606b20e4c00112b9071601189c68387000447841b98002228a0dbc001058506ce01187708363008c30b41af80023b020d5c0012131069e0008944804b00040124193800225a20bac00122a1057e011823882bb00044ac415b8002429a0acc00123ed053e01184468163000405840b5800202d20a6c00112bd052e000896c828f00044b24143800224f209ec0011241049e00089488247000449a411d8002260a08bc0011281044600089248207000449640f180020f72073c6130035038641281170d05037e49582f081bb000408840cd80021d5a055c6a90153007483c40a3824601da04bc01d22c5024600e8290811700742c34071800e146200ec06d00e616cc2da813d048605ac00683d5031201cc00e807300da43b4156869904862ccc2c4854f095a049c91484a51f3e00647c3406b80b20b9c16e8e26807b020403540298002136c05a400181223a14066800100520404000809100520a4401e808b07a20e7201ec001012200a4080855b052100060388097012202ac01e88330046028c05480df07ae000425680dd1d2a462c223885503a5037604880ab007a064c0148142819b0f5c01e84ac812f01c404b8091015600f401483d7019a0244055803d0f3220ca066c19309563f5c42c40978046024405580a3015200f40a784470fc620cc0db817a80e30244014901b09da137c04880df09e2120a01ec03d00e218dc01e8071012e02440008321064a008c94b820d028e21fa038c091000201dc038800107b204ac0a6802f00b20ad408e4071812200f40788071249a000401e83d70486144406e80cd0bfe17347dd40dd8002039a066c0dd012101c601e80710b922d2c12140718c5a00f61e8803d012200a400083d900e215b434289b7051e47c40ac8077019a113c095815e819b0e641cd84df0b0501c6028802900e2126c1eb846080e300f40488029001a056c0ba8029132a02440008077136e42548348a35050a08bc0ae403d80e200f2020cf051dbe0e94779403d8122000401e8077005204ac0068059132a037c07080a9019a3f3c4db8103008101c62b68091000200f403b80710296113c0958c790199052e04880291fce0a420a3c14b028d05de4128177080506860c4800c833700144ee419989f23e3c0b641978b5e01820cac091124d063674b8d5707663a6a0c4c8ef0362153c036800f00a643b42c283cf220d020e0898082830717d402a818c82df01cc14a41638cee17f2021c0431b4d057e63c802e81e703cc0288baf06a62ce20a6c12b0fda01620a4c073052104fe0118122827b00a40b141178d8e193c412410782561c8c02c40d5827e041a063c3a5001901b6014806c80e3057c342406194ce0d441a989ef00a22a7a00fc60d0bb5005600a801f00c101ae02b909880d316bc003813a805301ac00083d901aa01a41eb81170052161c3de826100a218b421e841d085248f4135813d029900a603483d900d6045c1eb83d10002035445e867500a219bc01180c700e2070c0a482bf05b210f413586211db239d477d802919fd052630c84b8818f01a41ec88bd00460f5c00085c90bea1734063843d1f760fdc0dc814880d3057c1ec80691776065a034c15f00d201ac06a850f07ae05bc20e8e8522ae12b411d814c82df0f5c0358001032e14ec21e415f80d6007437f8196829b3bec67f8ee307823b6208ec491023905260a6846a82772acc63a805106c9049600981cd034d048e00986a08217224c1a98b671125034e1a9816e80af004c02b80d3012606aa069c01301a6042c09d8325002603fa085c0570026039e1eb843c81a718dc06980ab007a003a069c4370026066c1ee804901a6105202bc049145e004c21990410641004e02b801301ce060a02bc0130306048c09281cd0216065402b401382460494488800d02be04940fe84df24b2000409d812300461f0400981488307057c007413982723d520b7c3471641057e0af8023065a110a0b5c3d90611038e04880e2828b00540a24029845a00a2023c01502d500e6023803882b715dc14e413d8442003a09bd06912cd04d60ef8330824f10c422041118b0e01441b28926819f24d415c8a76809b013406741098ada0402008c04d0022033e024829500220134024818880230134067809102ce4414028815100a604241a9801102dd042602989270023004486c40cf809a0316121800e817704ac02891c8810f10d4219832480f701ec04380ed000e014c8b390fd1625) (ReplayFast.packedGroup 6 0x2ac1ea80b5095a00dc14280ef0bfa289a01bc2430003006c000816b050a11ba000c01d003600d40558001044216a41e783d5006e08ec05a80a304be0a3c70f800d0ada026a01bc01d003600d41e78037044e02cc074800700360f3c7f380ab07aa037c00e8e1f006a000411085a90136003201bc03702c200dc00d823d09b60a5c002c005005100de00d823d07aa024c01b84db052e001403d40378036024c60f8320806b015c02480ef00f1006e04b8035006e02a41ea807b015608dc0f88f93038206ec00d84ad006a00dc00e82371f62443c084401b817e068c00d8320806f00b4110801d0b5200344ca83cf0ada063401b8edd04ca35a201bc01d001a26540c483cf077a113c2b6818d005a000411085a906c6238401d80371ad635d46b7851b23d61e043c286b50d8a1cbc8bf83e306ed00de01d801d11c2000411085a906d6036c60a8ee6806b090c00e80a907aa0a5403d4023a3fe127a002c01d051d00060548035218a003405983d504be008c00e80051e4a00dc0008f450746062c02d80cd00fe39840dc8e090bae12b491392291eb2067c2e681bf0741016e110828f046e01c201bc01d006a00341e78023033615b40a44005806a00341e78023000a15b40a48001879e15b401a90c500463f9c7ee8001249e473c2248557089e156201ac0350046024c1ea807a806b003400383cf0046007401a8d9b076a00146bf856d07aa32b401d803708de352201bc023003a366c1e7856d1abe150c11085a923ca05b432e84a5089e3644205840d1b3a02ec69a4035879e007401a856d033500d601a83b3044216a468682651d3900d600e8ea9006e01d40c38221003a349c79a80db006a02544e4838c806f003401b801d033500de1ea83cf0ada04a480091170156070486780988047003400e8023011a2a4a011c3cf001a0344002856d018e090c0f881f301b2061c0118d011ae63a6404980ef1fba01648e780371e06020c02d8ef703ca3aba06cc3cf001a0344002856d018e090c0f8801d0522020604080b081a3007478040c7818e003400e8a92818f05ac1214071800a3cd47548f4500e23a3a01fc0b31c5d00b667b802d00aa340a016c107005a33fc06880ef199609fc08b80d101de332c13f8049005a33fc20280d919fa00fc07d81bd025d00b608380d1005a031c67d40d1820e016400683a5075e33ec67f80e5081a034467e40e5821e00fc00683a519f6020402583af19fe017c40780e523f60334058913300a606bc03b81870be6016428183770e621b6c4b1811e821f001c0838ccb19ee01640878cff0826045e8ab8580821f332c67b800d074a33ec0688cfd081a175206cccf7021e036467f8c49022e01641d2840d02ea33ec8f08cfc81b3104c202805919fa012406c9178822f33dc624805905ce230a087ccf71a0a215c20b841100b212cc67f403f807e34040018241032d041e2af890f0019041604091f48063193c01840eb809602c2073c051003e1a9c02a84370675007e028801e81c70d041a88a1a81bf037c36140e18c66058a06ec02901c5011e02b81548043008402340d980260e0205fc01304b502e600a81a68167007409040a7a3a60502045c0b901b101ee014807a81071404124406f80e602ca02dc2eb017d00ce00a803280a7004c0e5402980a6016c039806f22ce00a404181770249020e03980828053016c0b3802900b601cc041806e8053016c0b081cd00b601cc037812100a6459c0149075080500a6007816b005208f414b810480df03b402dc43b00b6003c037805b003a020e8db882480b710e40078241041a03ac100805b02ba065405384c680df004c5ae824302d6233a02ac06d003a0372026c06d011500962e581dc803f10dc00f84ad0c5a18dc21b80c102be1664078401f8c5a18cc21b801f004a1804094838a804b17d40c180550a52084400a401f887604ac319850d0a2217dc21d84370866188400f81c700de038200fc83301c2097c1278829023237bc65e8e03237636aa00cc17d090200440a28734802b02a40178015003210ec18e8025032618dc039800f003e004414080ef03d204ac0738697029e05ec1488051052e0724415834b107a260411a80ce803f02a40c98083039201442318a3a803310ec00c80a9002a18dc012819300a20724039800f005e020c02b8294803302a400f80610322064c05481d9021e02a403084370866045c8b08018803f005400f8473015200bc88284170015007e31b86a480330ae40a14015803e005400780190c5a18cc1a484b90b420a640d9804d020e421c14741078152064c21d8025033200ba026c0a9117900660548018803f10ec054801f0006041a00fc01f0d2210ec00784a3009a02a4012802f032606660898058809b1a6c34c91cd009a087a07cc19100c1007e21d80a900a204ac0e38058802b02a400a8019800610ec08340158032003c0548663039214ec3098015009a10ec05481930332009200cc53b001e006400f82a3223a13740368ff1051d007e00c801f002602a402881c9001e0a5c0ef8ff1050e13741db821f1d9a1c7200fc00f03ba14ec00c801101f2075c05481931f0a007c0ed88ff001e0a1c155883283b70a8c88e84dd1fe2120207cce2f049e3eac50a817f01f20cfa00cc53b03ba003c0ed824f2126070488e833f09ba13a416a801903fa)) (q (ReplayFast.packedGroup 6 0x1b4015825304a2009c006893920dd00260a880078022002c0078241000e07c40f9806d207a00240c785cf0b9a035400e4009801e001c00980510016000400280310012038a009c011000e002c2fe800f048207cc21c80330042010c14c8245007d003e21c8007001608dc00b400b8002002c02883530079002e00083510035001e036800b000e003c11e800100a2004c0e6806d07f6013c01585452481003e036800b000e014401e83530001002e005800f22ae090c02e4007804608f418a800100da10d413181690056015c14c829712e249041fd848906f6030400380e2804701b40114007800e409a007c0071c71002e0038e3a801300fc0048c78800f015400881e7000e002c01d4007800e00a402f80010072023c00740398022001c014805f0002002c0f382c88053000400581e7045e08c4014808f026500a611782310051003e16d804b0b5e003a003c1e704860004003800f8016079c295808f00c1001e03980010442013402380070002002c0f391dd0092003c01c82db0772012c37785af0d720114267865d0c4217f2026c07303ce05bc00882db00b6012e00582e71b9500a60058c2e801f002c17382db1969002e0f38001009a018c047800f05ce002a007c029001e00a402680730002015c1a0804a80530134039806303ce3c348ca80570c6e00a4042406380020186008818080bb16bc02f404d80220004173805880930b9c0ea403580220162013c1b1038900460138011005e0312013c035004e00441214027802201547638027006a455c0918345036e014409e403580aa004401a8294804f0acc15c805e803b22440154011801a0042001c0030482018a008c011002f443c00b40118022059c11b8015064900667748f0302ae35da008c01901de0684008812b02ca0d7409780f7002e0f243f3401980aa00740088051002645e409680f5004e20ac1db82cd0031009e0138f5f002d009e1e48016803b14440d6809f03fe03bc008805d00da009c07b801d026204042a9839f0c6643d200ec011011e14440d6805d01ea03dc843824103fe038400e860107f605cc0ce812a803b01b40608299005500361e684c9099a0184026801d000e0034084802a801b0f34030804d00c200343e0856d016e02240d48824803b10dc030801d00ca17f41e684c9099a01840268431001a019c02480ef006a029c42c4067844e46d4249822280cb018402680b5000a1174147401d886e10e401b800501fe007201fc48b000100ee03580018002001c01d82b9024d00ee02a80570076014401f811b029500ee01d80010572044201dc00100aa00ea02bc24f005500fe15c800080770ae401d803f068a0532000c00700ae0154000803f807e00aa030c4c900ca0184032806d0d56019c07381a5026a008a033c06501ce1aac0d28067048601cc037802b052a31f411e8159052e061425f815080cf039c02a8134805700ac148406580ca1aac3418171034a0f3405a9085020101960d280b500e60682030c06d02e1006600c80608003000405040638002034a030c00101e5017e000806080b700040344057800204ea029c00101b9012e00080ce808300040e3403f800202ba01ec001039100ee0008194806f00040ad403380021ac2017c00101d900ae002828e8047000406b40219ff6005e00080f0800b0a1400280170002014408685fc802f00040028511050a012c14580ef016202040ac807d002e039c01085ff0b9a172c01583051162083421c802280573dec3414021800a012c8b9401780ce09544194005805603bc1428005002e00bc025802100661a6c419817f224d00ce00082a1038e08dc02c4017802e00be00280ef000202e401781930bce030c08a801b8036000415a82b30205006e00080f8802f0014025801b046e005c058401b81de1b8c002828505160a8c34a80c9003500160008033002a00141428ffb03a500ce00080ef006e46d421c800d00a20a2c01d832500660414020403b806e132400d403780020a1401e402b850a012c1458051136e056450a4023838e06d200ec001005d006e1458685050a012c0778a27014a032c006813709960d8442c401985720472002c28b0d0a0a1402580ef144e032c09b84cb0a7500060068019000a000400e80630336005411a80ab000a006400e801b0002245c011401b801a0064002801d132900661e7801b0ada0244002c0190002024c0028324803700040074005887200640b48161000a070c02580b504be0004049801b02a602ac11d84ad0272074448b4005812600640b08167003602ac0008439079e021c01b8005097e136c0bc83fd08121122002c3cf005600047ee84df090615b4002402b803210e40558167044e12940b083cf0002021c01b8093003602cc91280090892042c23d802b08f20acc0a3814b0bc24532015c5e7005602f201bc4390a0e218c11391a90949006e05583fa8033024c05585fd0b3a1dcc00c80eb003200042ce877301560f548ab8065035612b430d4019800216743b9800f003a02b4029801b006e3b1c2ce8773003100de000800f015600fc8ab8478803300647b1401b8002003c056859d050a03bc50a81370156000404580b307aa03f421e4001812e006c0558093000200dc121824102d60a1402580ef027e0f5421e842f0b3a04dc02f84a507ea073a01bc01b0126) (q (ReplayFast.packedGroup 2 0x1c1214005800600540038243000a0004036802d00b20bac00c4007800600540038237086e005a003c0030c6e000c00a8317000201b431c823d0056490402b82990b71000e008800700120164036804100ee015c2fe802b007e24e40068003087a00cc14c91470b7100260038325001207c40f9809d0642) (ReplayFast.packedGroup 1 0x1802f0006014c0008035022600da001c0110006001400f800700124304012843702520d22004c003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31483 : (runProg 6 (evenMask 217) (s31483,get4 s31483 0) p31483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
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
  intro h24 h30 h32 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u28 := (R u32 (R u30 (R u24 Z1617 24) 30) 32)
  have u16 := (R u32 (R u30 (R u24 Z1620 24) 30) 32)
  have u64 := (R u32 (R u30 (R u24 Z1621 24) 30) 32)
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s31483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4086 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5085,Z917,Z917⟩,⟨(R Z2134 u106 106),Z6140,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7162,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4388 u90 90) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R Z5283 u102 102),Z1095,Z1095⟩,⟨Z2358,Z6616,Z2358,Z2358⟩,⟨(R Z3226 u94 94),(R Z7361 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4704,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5406,Z1375,Z1375⟩,⟨(R u49 Z2546 49),(R (R (R Z6826 u28 28) u68 68) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R (R Z7685 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z659 79),(R Z4886 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),(R Z5805 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2800 u102 102),(R Z6999 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4156 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z5136,Z970,Z970⟩,⟨Z2204,Z6232,Z2204,Z2204⟩,⟨Z3071,(R Z7199 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z275,(R Z4444 u106 106),Z275,Z275⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5312,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2384,(R Z6714 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7457 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z485,Z4751,Z485,Z485⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5529 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3598,(R Z7764 u98 98),Z3598,Z3598⟩⟩,⟨⟨Z715,(R Z4928 u102 102),Z715,Z715⟩,⟨Z1923,(R Z5841 u106 106),Z1923,Z1923⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7038,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4222,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5189,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2300,Z6348,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7251 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4592 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1241,Z5346,Z1241,Z1241⟩,⟨Z2454,(R Z6746 u68 68),Z2454,Z2454⟩,⟨Z3351,Z7610,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z543 79),Z4780,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5580 u90 90),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u49 Z2706 49),(R Z6908 u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,Z7813,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z748 79),(R Z4975 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1998 u40 40),(R Z5960 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7095 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4263,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1077 24),(R (R Z5228 u90 90) u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2341,(R Z6488 u28 28),Z2341,Z2341⟩,⟨(R u30 Z3184 30),(R Z7290 u116 116),(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u104 Z394 104),Z4640,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1296,(R Z5385 u102 102),Z1296,Z1296⟩,⟨(R u113 Z2527 113),(R Z6775 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,(R (R Z7652 u28 28) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4817 u90 90) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨Z2767,Z6944,Z2767,Z2767⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5051,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,Z6052,Z2084,Z2084⟩,⟨Z2977,(R Z7129 u98 98),Z2977,Z2977⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4098,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,(R (R Z5106 u90 90) u102 102),Z941,Z941⟩,⟨Z2143,Z6164,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z7170 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4400 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1112,(R Z5292 u106 106),Z1112,Z1112⟩,⟨Z2362,Z6624,Z2362,Z2362⟩,⟨(R u63 Z3237 63),Z7387,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,Z4720,Z459,Z459⟩,⟨Z1387,Z5412,Z1387,Z1387⟩,⟨(R u49 Z2550 49),(R (R Z6842 u68 68) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,(R (R Z7737 u98 98) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z678,Z4898,Z678,Z678⟩,⟨Z1875,(R Z5810 u102 102),Z1875,Z1875⟩,⟨(R Z2804 u102 102),(R Z7013 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z976 24),(R Z5160 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u108 Z2218 108),(R Z6256 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z7217 u98 98),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z285,Z4460,Z285,Z285⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5332 u90 90),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R Z2397 u106 106),(R (R Z6721 u68 68) u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3292 127),(R Z7486 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4759 u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u30 Z1452 30),(R (R Z5554 u90 90) u102 102),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6882 u68 68) u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3633,(R Z7768 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R Z721 u94 94),Z4940,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1932,(R Z5847 u106 106),Z1932,Z1932⟩,⟨Z2859,Z7047,Z2859,Z2859⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4228 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1045 u23 23),(R Z5199 u102 102),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2314,Z6420,Z2314,Z2314⟩,⟨(R u127 Z3151 127),(R Z7256 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4602 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z5351,Z1273,Z1273⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6751 u68 68),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3357,Z7628,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),(R Z4785 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1506 30),(R Z5585 u90 90),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2719 49),(R Z6914 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,Z7817,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z755 79),(R Z5023 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2007 104),(R Z5980 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),(R Z7104 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3958⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4284,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1081 30),(R Z5233 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2345,(R Z6548 u98 98),Z2345,Z2345⟩,⟨(R u30 Z3196 30),Z7305,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4656 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1306 30),(R Z5389 u102 102),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u113 Z2531 113),(R (R Z6784 u68 68) u99 99),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R (R Z7659 u28 28) u99 99),Z3465,Z3465⟩⟩,⟨⟨(R u108 Z610 108),(R Z4823 u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5789 u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2775,(R (R Z6972 u28 28) u98 98),Z2775,Z2775⟩,Z3758⟩,⟨⟨Z886,Z5061,Z886,Z886⟩,⟨Z2095,Z6072,Z2095,Z2095⟩,⟨Z2984,(R Z7135 u98 98),Z2984,Z2984⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z950 87),(R Z5112 u90 90),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2153,(R Z6188 u28 28),Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R Z7178 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z265,(R Z4412 u90 90),Z265,Z265⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5297 u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2366,Z6668,Z2366,Z2366⟩,⟨(R u127 Z3248 127),(R Z7396 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z472,Z4733,Z472,Z472⟩,⟨(R Z1392 u95 95),Z5416,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2576 113),(R (R Z6847 u68 68) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3555,(R Z7744 u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u30 Z691 30),Z4905,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1887,(R Z5815 u102 102),Z1887,Z1887⟩,⟨(R u63 Z2811 63),(R Z7024 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z983 24),Z5166,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6280,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3107 108),Z7226,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z295 u102 102),Z4484,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1198 24),(R Z5336 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6731 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u96 96),(R Z7576 u28 28),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4768,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1490,(R (R Z5559 u90 90) u106 106),Z1490,Z1490⟩,⟨Z2658,(R Z6891 u98 98),Z2658,Z2658⟩,⟨Z3641,(R Z7792 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z732 15),Z4947,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,Z5853,Z1942,Z1942⟩,⟨(R (R Z2880 u40 40) u64 64),Z7052,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨(R u87 Z1052 87),Z5203,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2327,Z6444,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z7269 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4614 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),Z5358,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z7632,Z3378,Z3378⟩⟩,⟨⟨Z562,(R Z4792 u106 106),Z562,Z562⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5640,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u113 Z2733 113),(R Z6929 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3707,(R Z7841 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u79 Z788 79),(R Z5029 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6000 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2952 113),(R (R Z7109 u28 28) u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3984⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4298,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u30 (R u24 Z1087 24) 30),(R Z5249 u102 102),(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,⟨Z2350,(R Z6564 u98 98),Z2350,Z2350⟩,⟨Z3209,(R (R Z7333 u28 28) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z424 1),(R Z4672 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5395,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2537 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7665 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z634 15),Z4848,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1730,(R (R Z5797 u102 102) u106 106),Z1730,Z1730⟩,⟨Z2779,(R Z6978 u28 28),Z2779,Z2779⟩,Z3762⟩,⟨⟨Z902,Z5072,Z902,Z902⟩,⟨Z2108,Z6096,Z2108,Z2108⟩,⟨Z2990,(R Z7144 u99 99),Z2990,Z2990⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z961 87),(R Z5129 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2157 u44 44),Z6212,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3061 127),(R Z7190 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z270,Z4424,Z270,Z270⟩,⟨(R u87 Z1168 87),Z5307,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2372,Z6700,Z2372,Z2372⟩,⟨(R u127 Z3253 127),(R (R Z7431 u28 28) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z481,(R Z4742 u102 102),Z481,Z481⟩,⟨Z1430,(R (R Z5523 u90 90) u102 102),Z1430,Z1430⟩,⟨(R u49 Z2596 49),(R Z6862 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,(R Z7755 u98 98),Z3572,Z3572⟩⟩,⟨⟨Z706,Z4918,Z706,Z706⟩,⟨(R Z1918 u102 102),Z5824,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z7033,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4204,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5176 u106 106),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6316 u99 99),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3116 108),(R (R Z7235 u28 28) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z299 u102 102),Z4504,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5340,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6738 u68 68) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R Z7595 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),Z4776,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5569 u90 90) u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2672 u36 36),Z6900,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3661,Z7804,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z743 79),Z4951,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1950 u40 40),Z5867,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2912,Z7066,Z2912,Z2912⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4246,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1063 87),Z5207,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2331,(R Z6464 u28 28),Z2331,Z2331⟩,⟨(R u127 Z3166 127),Z7282,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4624 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1287,Z5362,Z1287,Z1287⟩,⟨(R u49 Z2518 49),(R (R Z6767 u28 28) u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R (R Z7648 u28 28) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4797,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5679 u102 102),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u113 Z2744 113),(R Z6936 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7852 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5039 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6024 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2958 113),(R (R Z7115 u28 28) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4306,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 (R u24 Z1091 24) 30),Z5257,(R u30 (R u24 Z1091 24) 30),(R u30 (R u24 Z1091 24) 30)⟩,⟨Z2354,(R Z6588 u99 99),Z2354,Z2354⟩,⟨Z3217,(R Z7341 u28 28),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1367 u31 31),(R Z5401 u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u49 Z2542 49),(R (R (R Z6820 u28 28) u68 68) u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z7677 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z648 79),(R Z4875 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1737,(R (R Z5801 u102 102) u106 106),Z1737,Z1737⟩,⟨Z2790,(R Z6993 u98 98),Z2790,Z2790⟩,Z3767⟩,⟨⟨(R Z912 u90 90),(R Z5079 u102 102),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2128,Z6120,Z2128,Z2128⟩,⟨(R Z3012 u106 106),Z7150,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4088 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u23 23),Z5086,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2135,Z6148,Z2135,Z2135⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7167 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4392 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1096 30),(R Z5284 u102 102),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2359,(R Z6619 u116 116),Z2359,Z2359⟩,⟨(R Z3227 u94 94),(R Z7374 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4708,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,Z5407,Z1376,Z1376⟩,⟨(R u49 Z2547 49),(R (R Z6827 u28 28) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R (R Z7686 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z660 79),(R Z4888 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),(R Z5806 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2801,(R Z7000 u98 98),Z2801,Z2801⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z971 24),Z5137,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2210 u44 44),Z6236,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3073,Z7200,Z3073,Z3073⟩⟩,⟨⟨Z276,Z4448,Z276,Z276⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5327 u90 90),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2390,(R Z6715 u68 68),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z7465 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z486,Z4752,Z486,Z486⟩,⟨(R Z1445 u96 96),(R Z5530 u90 90),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2610 49),(R Z6879 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7765 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R Z718 u94 94),Z4934,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1929,(R Z5843 u106 106),Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z7040,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5194 u90 90),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2303,(R Z6404 u28 28),Z2303,Z2303⟩,⟨(R u63 Z3138 63),(R Z7253 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4593 u102 102) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1242,Z5348,Z1242,Z1242⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6747 u68 68),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3352,Z7611,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z544 79),Z4781,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5581 u90 90),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u49 Z2707 49),Z6909,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3683,Z7814,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z750 79),(R Z4976 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),(R Z5964 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),(R Z7097 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4264,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u30 (R u24 Z1078 24) 30),(R Z5229 u90 90),(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨Z2342,(R Z6492 u28 28),Z2342,Z2342⟩,⟨(R u30 Z3186 30),(R Z7291 u116 116),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4644,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1297,(R Z5386 u102 102),Z1297,Z1297⟩,⟨(R u113 Z2528 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R (R Z7656 u28 28) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z603,(R (R Z4819 u90 90) u106 106),Z603,Z603⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,Z6945,Z2768,Z2768⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5053,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2086,(R Z6056 u28 28),Z2086,Z2086⟩,⟨Z2978,(R Z7131 u98 98),Z2978,Z2978⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4100,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z943 u23 23),(R (R Z5108 u90 90) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2144,Z6168,Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R Z7171 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4401 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1121,(R Z5293 u106 106),Z1121,Z1121⟩,⟨Z2363,Z6628,Z2363,Z2363⟩,⟨(R u63 Z3238 63),(R Z7392 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z460,Z4724,Z460,Z460⟩,⟨(R Z1388 u95 95),Z5413,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2551 49),(R (R Z6844 u68 68) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3546,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u30 Z688 30),Z4901,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1879,(R Z5811 u102 102),Z1879,Z1879⟩,⟨(R Z2805 u102 102),Z7014,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4176,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z977 24),(R Z5161 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u108 Z2219 108),(R Z6260 u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7223,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z287,Z4468,Z287,Z287⟩,⟨(R u24 Z1195 24),(R (R Z5333 u90 90) u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2398 u102 102),(R Z6723 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3293 127),Z7488,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4761 u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u30 Z1453 30),(R (R Z5555 u90 90) u102 102),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2652,(R Z6883 u68 68),Z2652,Z2652⟩,⟨Z3635,(R Z7772 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R Z722 u94 94),(R Z4943 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1933,(R Z5849 u106 106),Z1933,Z1933⟩,⟨(R u24 Z2863 24),Z7049,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4230,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u23 23),Z5200,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2318,Z6428,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7263 u99 99),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4604 u102 102),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1274,(R Z5354 u102 102),Z1274,Z1274⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z6752 u28 28) u68 68),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3359,Z7629,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),Z4786,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1507 30),(R Z5586 u90 90),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2727 113),Z6915,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3701,(R Z7837 u116 116),Z3701,Z3701⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5024 u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2029 u99 99),(R (R Z5984 u28 28) u68 68),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2943 113),Z7105,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3970⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4288 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1084 30),(R Z5234 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2347,(R Z6556 u98 98),Z2347,Z2347⟩,⟨(R u30 Z3197 30),(R Z7329 u116 116),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4660 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1307 30),Z5392,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u113 Z2532 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R Z7661 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R Z612 u68 68),(R Z4824 u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5790 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2776,(R (R Z6973 u28 28) u99 99),Z2776,Z2776⟩,Z3759⟩,⟨⟨Z887,(R Z5064 u102 102),Z887,Z887⟩,⟨Z2096,Z6080,Z2096,Z2096⟩,⟨Z2986,(R Z7136 u98 98),Z2986,Z2986⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4120,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,(R Z5113 u90 90),Z951,Z951⟩,⟨Z2154,(R Z6196 u98 98),Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z7180,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z267,(R Z4414 u90 90),Z267,Z267⟩,⟨(R Z1127 u94 94),Z5300,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2367,Z6672,Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z7397,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z475,Z4734,Z475,Z475⟩,⟨(R Z1393 u95 95),Z5417,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6859 u68 68),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3557,(R (R Z7745 u98 98) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R Z693 u16 16),(R Z4912 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1894,(R Z5816 u102 102),Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z7026,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4190,Z35,Z35⟩,⟨Z986,(R Z5173 u106 106),Z986,Z986⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6288,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3109 108),(R (R Z7228 u28 28) u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4488 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5337 u90 90),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6732 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z7577 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z4770 u90 90),Z512,Z512⟩,⟨Z1491,(R Z5561 u90 90),Z1491,Z1491⟩,⟨Z2665,Z6895,Z2665,Z2665⟩,⟨Z3642,(R Z7793 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z735 15),Z4948,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R u104 Z2888 104),(R Z7058 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4240,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1053 87),Z5204,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2328,Z6448,Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z7270,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4616 u102 102),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1283 u90 90),Z5359,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2511 49),(R Z6762 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R (R (R Z7643 u28 28) u98 98) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z565,Z4793,Z565,Z565⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5647,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u113 Z2738 113),Z6930,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,(R Z7849 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z789 79),Z5030,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2064 104),(R Z6008 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2953 113),(R Z7110 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3986⟩⟩,⟨⟨⟨Z194,Z4300,Z194,Z194⟩,⟨(R u24 Z1088 24),(R Z5251 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2351,(R Z6568 u98 98),Z2351,Z2351⟩,⟨Z3211,(R (R Z7334 u28 28) u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z426 1),Z4676,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5397 u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u113 Z2538 113),(R Z6816 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z7666 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4869 u102 102) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1733 u36 36),(R (R Z5798 u102 102) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2781,(R (R Z6979 u28 28) u116 116),Z2781,Z2781⟩,Z3763⟩,⟨⟨Z903,(R Z5074 u90 90),Z903,Z903⟩,⟨Z2121,Z6100,Z2121,Z2121⟩,⟨Z2991,Z7146,Z2991,Z2991⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z962 87),(R Z5131 u106 106),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R Z2159 u44 44),Z6220,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3062 127),(R Z7192 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z271,(R Z4434 u102 102),Z271,Z271⟩,⟨(R u87 Z1171 87),Z5309,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2373,(R Z6704 u116 116),Z2373,Z2373⟩,⟨(R u127 Z3254 127),(R Z7432 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z482,(R Z4744 u106 106),Z482,Z482⟩,⟨Z1440,(R (R Z5525 u90 90) u106 106),Z1440,Z1440⟩,⟨(R u49 Z2597 49),(R Z6870 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R (R Z7756 u98 98) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z708,Z4920,Z708,Z708⟩,⟨(R Z1919 u102 102),Z5826,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),(R Z7034 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4206,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5177 u106 106),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6320,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3119 u116 116),(R Z7236 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z300,Z4508,Z300,Z300⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5343 u102 102),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6742 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z7596 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z525 15),(R Z4777 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5571 u90 90) u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2673 u36 36),Z6901,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3666,(R Z7805 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4970 u90 90) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨(R u49 Z2914 49),Z7067,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4252,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u87 Z1064 87),(R Z5222 u90 90),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2338,(R Z6472 u28 28),Z2338,Z2338⟩,⟨Z3175,(R Z7287 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u24 Z365 24),Z4628,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u30 Z1293 30),(R Z5382 u102 102),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u49 Z2524 49),(R (R Z6769 u68 68) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R (R (R Z7649 u28 28) u98 98) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4798,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u30 Z1517 30),(R Z5689 u106 106),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2745 113),(R Z6937 u99 99),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5041 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2076 104),(R Z6028 u68 68),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2961,(R Z7116 u28 28),Z2961,Z2961⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4308,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1092 24),(R Z5280 u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2355,(R Z6596 u99 99),Z2355,Z2355⟩,⟨Z3220,(R Z7356 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z441 65),Z4692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5402 u106 106),Z1369,Z1369⟩,⟨(R u49 Z2543 49),(R (R Z6821 u28 28) u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R (R Z7682 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z656 79),(R Z4876 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,(R Z5802 u102 102),Z1782,Z1782⟩,⟨Z2792,(R Z6995 u98 98),Z2792,Z2792⟩,Z3769⟩,⟨⟨Z913,(R Z5081 u106 106),Z913,Z913⟩,⟨(R Z2130 u106 106),(R Z6124 u28 28),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u90 90),Z7151,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4068 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z939 u23 23),Z5087,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2141,Z6156,Z2141,Z2141⟩,⟨Z3018,Z7168,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4393 u90 90) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R Z5285 u106 106),Z1108,Z1108⟩,⟨Z2360,(R Z6620 u116 116),Z2360,Z2360⟩,⟨(R Z3228 u94 94),Z7375,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4712,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z5408,Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R (R Z6828 u28 28) u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3519,(R Z7687 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z669,Z4891,Z669,Z669⟩,⟨Z1873,(R Z5807 u102 102),Z1873,Z1873⟩,⟨(R Z2802 u102 102),Z7010,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4164 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5158 u102 102) u106 106),Z973,Z973⟩,⟨(R Z2212 u44 44),Z6244,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7201,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z281,Z4452,Z281,Z281⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5328 u90 90),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6716 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7466,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z496,(R Z4754 u90 90),Z496,Z496⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5531 u90 90),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6880 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,(R (R Z7766 u98 98) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z719,(R Z4938 u90 90),Z719,Z719⟩,⟨Z1930,(R Z5845 u106 106),Z1930,Z1930⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7041 u28 28),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4225 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5195,Z1023,Z1023⟩,⟨Z2312,(R Z6412 u98 98),Z2312,Z2312⟩,⟨(R u63 Z3140 63),(R (R Z7254 u98 98) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4596 u102 102) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,Z5349,Z1259,Z1259⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z6748 u68 68),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3353,Z7622,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z545 79),Z4782,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5583 u90 90),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u49 Z2712 49),Z6911,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3684,(R Z7815 u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z751 79),(R Z4978 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z5968 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),Z7101,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3884⟩⟩,⟨⟨⟨Z158,Z4268,Z158,Z158⟩,⟨(R u24 Z1079 24),(R Z5231 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2343,(R (R Z6536 u98 98) u99 99),Z2343,Z2343⟩,⟨Z3194,Z7292,Z3194,Z3194⟩⟩,⟨⟨Z406,Z4648,Z406,Z406⟩,⟨Z1298,(R Z5387 u102 102),Z1298,Z1298⟩,⟨(R u113 Z2529 113),(R Z6777 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R (R (R Z7657 u28 28) u99 99) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u108 Z604 108),(R Z4820 u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5706,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2769,Z6969,Z2769,Z2769⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5057,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2087,(R Z6064 u98 98),Z2087,Z2087⟩,⟨Z2979,(R Z7133 u98 98),Z2979,Z2979⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4104,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u87 Z948 87),(R Z5109 u90 90),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2145,Z6172,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z7172,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R Z4404 u90 90),Z247,Z247⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5295 u106 106),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2364,Z6660,Z2364,Z2364⟩,⟨(R u63 Z3241 63),Z7393,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z463,Z4728,Z463,Z463⟩,⟨(R Z1389 u95 95),Z5414,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2572 113),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3547,(R (R Z7739 u98 98) u99 99),Z3547,Z3547⟩⟩,⟨⟨Z689,Z4902,Z689,Z689⟩,⟨Z1885,(R Z5813 u102 102),Z1885,Z1885⟩,⟨Z2806,Z7015,Z2806,Z2806⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4180,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z5162 u102 102),Z980,Z980⟩,⟨(R u108 Z2225 108),Z6264,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3100 108),(R Z7224 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z290,(R Z4478 u102 102),Z290,Z290⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5334 u90 90),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6728 u68 68) u116 116),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3295 127),(R Z7574 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4765,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u30 Z1454 30),(R (R Z5556 u90 90) u102 102),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨Z2654,Z6884,Z2654,Z2654⟩,⟨Z3637,(R (R Z7773 u99 99) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R Z723 u94 94),(R Z4945 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1934,(R Z5850 u106 106),Z1934,Z1934⟩,⟨(R u24 Z2866 24),(R Z7050 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1048,(R Z5201 u106 106),Z1048,Z1048⟩,⟨Z2319,Z6436,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z7266,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4608 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,(R Z5356 u106 106),Z1277,Z1277⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6754 u68 68) u98 98),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3372,(R Z7630 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R Z4790 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1510 30),Z5592,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2731 113),Z6916,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,Z7838,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z785 79),(R Z5026 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5992 u68 68) u98 98),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2946 113),Z7106,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3976⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4292,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u30 Z1085 30),(R Z5238 u102 102),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2348,(R (R Z6559 u98 98) u116 116),Z2348,Z2348⟩,⟨(R Z3198 u64 64),Z7330,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4664 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,Z5393,Z1308,Z1308⟩,⟨(R u113 Z2534 113),(R Z6791 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7663 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z618,(R Z4825 u90 90),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5791 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2777,(R Z6974 u28 28),Z2777,Z2777⟩,Z3760⟩,⟨⟨Z888,(R Z5066 u106 106),Z888,Z888⟩,⟨Z2104,Z6088,Z2104,Z2104⟩,⟨Z2988,(R Z7139 u99 99),Z2988,Z2988⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4121,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z952,(R Z5114 u90 90),Z952,Z952⟩,⟨Z2155,(R Z6200 u99 99),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z7185 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z268,(R Z4416 u90 90),Z268,Z268⟩,⟨(R (R Z1128 u88 88) u94 94),Z5303,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2368,(R Z6692 u116 116),Z2368,Z2368⟩,⟨(R u127 Z3250 127),Z7421,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z478,Z4735,Z478,Z478⟩,⟨Z1428,(R (R Z5514 u90 90) u106 106),Z1428,Z1428⟩,⟨Z2594,(R (R Z6860 u68 68) u116 116),Z2594,Z2594⟩,⟨Z3559,(R Z7746 u98 98),Z3559,Z3559⟩⟩,⟨⟨Z702,Z4916,Z702,Z702⟩,⟨Z1896,(R Z5817 u106 106),Z1896,Z1896⟩,⟨(R u63 Z2820 63),(R Z7031 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4192,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z989 24),(R Z5174 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6292,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3110,(R Z7230 u28 28),Z3110,Z3110⟩⟩,⟨⟨(R Z297 u102 102),Z4492,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5338 u90 90),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6735 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R Z7588 u98 98) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z513 15),Z4772,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1493,(R (R Z5567 u90 90) u106 106),Z1493,Z1493⟩,⟨(R Z2670 u36 36),(R Z6898 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3649,(R (R Z7794 u99 99) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),Z4949,(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨Z1944,Z5857,Z1944,Z1944⟩,⟨(R u104 Z2899 104),Z7062,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4242,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1057,Z5205,Z1057,Z1057⟩,⟨Z2329,(R (R Z6456 u28 28) u98 98),Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z7279,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,(R Z4617 u102 102),Z353,Z353⟩,⟨(R Z1285 u90 90),Z5360,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2514 49),(R Z6763 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R (R Z7644 u28 28) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z567,Z4795,Z567,Z567⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z5673 u102 102) u106 106),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u113 Z2739 113),Z6931,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,(R Z7850 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z810 u96 96),Z5035,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6016 u68 68),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2955 113),(R Z7112 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3987⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4302,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1089 24),Z5252,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2352,(R Z6572 u99 99),Z2352,Z2352⟩,⟨Z3214,(R Z7339 u28 28),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5399 u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2540 113),(R Z6817 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R Z7674 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z646 79),(R Z4873 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u36 36),(R (R Z5799 u102 102) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2783,(R Z6980 u28 28),Z2783,Z2783⟩,Z3764⟩,⟨⟨Z906,Z5075,Z906,Z906⟩,⟨Z2122,Z6104,Z2122,Z2122⟩,⟨Z2992,Z7148,Z2992,Z2992⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z963,Z5134,Z963,Z963⟩,⟨Z2189,(R Z6224 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z7193 u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z272,(R Z4436 u102 102),Z272,Z272⟩,⟨(R u87 Z1174 87),Z5310,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2377,(R Z6708 u116 116),Z2377,Z2377⟩,⟨(R u127 Z3255 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z483,Z4745,Z483,Z483⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5526 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z6871 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7758 u98 98),Z3578,Z3578⟩⟩,⟨⟨Z710,Z4921,Z710,Z710⟩,⟨(R Z1920 u102 102),Z5828,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7035 u116 116),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4208,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5183,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6336,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3124,(R Z7237 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),Z4512,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5344,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6744 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z7604 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z531 15),Z4778,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5572 u90 90),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2700,Z6902,Z2700,Z2700⟩,⟨Z3668,Z7807,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4972 u90 90) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,Z5870,Z1989,Z1989⟩,⟨(R u49 Z2917 49),Z7080,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4260 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1074,(R Z5223 u90 90),Z1074,Z1074⟩,⟨Z2339,(R Z6480 u28 28),Z2339,Z2339⟩,⟨Z3177,Z7288,Z3177,Z3177⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4632,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u30 Z1294 30),(R (R Z5383 u102 102) u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u113 Z2525 113),(R Z6771 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R (R Z7650 u28 28) u98 98),Z3432,Z3432⟩⟩,⟨⟨Z594,(R Z4813 u90 90),Z594,Z594⟩,⟨(R u30 Z1519 30),(R Z5691 u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2750,Z6940,Z2750,Z2750⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5042,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6032,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2965,(R Z7117 u28 28),Z2965,Z2965⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4312,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1093 30),(R Z5281 u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2356,(R Z6600 u99 99),Z2356,Z2356⟩,⟨Z3224,(R (R Z7359 u98 98) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5404,Z1370,Z1370⟩,⟨(R u49 Z2544 49),(R (R Z6823 u28 28) u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,(R Z7683 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z657 79),(R Z4884 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R Z5803 u102 102),Z1783,Z1783⟩,⟨Z2794,(R Z6997 u98 98),Z2794,Z2794⟩,Z3773⟩,⟨⟨(R Z914 u90 90),Z5082,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2131 u106 106),(R Z6132 u98 98),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7159,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4096 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u23 23),(R Z5103 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2142,(R Z6160 u116 116),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z7169,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4396 u90 90) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,Z5289,Z1109,Z1109⟩,⟨Z2361,Z6623,Z2361,Z2361⟩,⟨(R Z3229 u94 94),(R Z7385 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z455,Z4716,Z455,Z455⟩,⟨Z1382,Z5409,Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R (R Z6840 u68 68) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R (R Z7735 u98 98) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z671,Z4895,Z671,Z671⟩,⟨Z1874,(R Z5808 u102 102),Z1874,Z1874⟩,⟨(R Z2803 u102 102),Z7012,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4168,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R Z5159 u102 102),Z974,Z974⟩,⟨(R Z2214 u44 44),(R Z6248 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7215 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z284,Z4456,Z284,Z284⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z5331 u90 90) u102 102),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6719 u28 28) u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),Z7484,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4756,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1447,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R (R Z7767 u98 98) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z720 u94 94),Z4939,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1931,(R Z5846 u106 106),Z1931,Z1931⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7043 u98 98),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4226 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u23 23),Z5196,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2313,(R Z6416 u99 99),Z2313,Z2313⟩,⟨Z3149,(R Z7255 u98 98),Z3149,Z3149⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4600 u102 102),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1260,Z5350,Z1260,Z1260⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R Z6749 u68 68),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3355,(R Z7627 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z550 79),Z4783,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5584 u90 90),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u49 Z2717 49),Z6913,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3688,(R Z7816 u116 116),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5022 u102 102) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2006 104),(R Z5972 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),Z7103,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩⟩,⟨⟨⟨Z162,(R Z4280 u102 102),Z162,Z162⟩,⟨(R u24 Z1080 24),(R Z5232 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2344,(R Z6540 u98 98),Z2344,Z2344⟩,⟨(R u30 Z3195 30),(R Z7304 u116 116),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4652 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1305 30),(R Z5388 u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u113 Z2530 113),(R Z6778 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R (R Z7658 u28 28) u99 99),Z3463,Z3463⟩⟩,⟨⟨(R u108 Z607 108),(R Z4822 u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2773,Z6970,Z2773,Z2773⟩,Z3756⟩,⟨⟨Z864,(R Z5059 u90 90),Z864,Z864⟩,⟨Z2089,(R Z6068 u99 99),Z2089,Z2089⟩,⟨Z2981,(R (R Z7134 u98 98) u116 116),Z2981,Z2981⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4108,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z949 87),(R Z5111 u90 90),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2146,Z6184,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z7176 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z262,(R Z4408 u90 90),Z262,Z262⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5296 u106 106),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2365,(R Z6664 u116 116),Z2365,Z2365⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R Z7395 u116 116),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨Z471,Z4732,Z471,Z471⟩,⟨(R Z1390 u95 95),Z5415,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2574 113),(R (R Z6846 u68 68) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3553,(R Z7742 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u30 Z690 30),Z4904,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1886,(R Z5814 u102 102),Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z7023,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z982 24),(R Z5164 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2241 u99 99),Z6272,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3101,Z7225,Z3101,Z3101⟩⟩,⟨⟨Z294,(R Z4480 u102 102),Z294,Z294⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5335 u90 90),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2401,(R Z6729 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R (R Z7575 u28 28) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4767,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1464,(R (R Z5558 u90 90) u102 102),Z1464,Z1464⟩,⟨Z2656,(R Z6889 u28 28),Z2656,Z2656⟩,⟨Z3639,(R Z7783 u99 99),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z731 15),Z4946,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,(R Z5851 u106 106),Z1941,Z1941⟩,⟨(R u24 Z2872 24),Z7051,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3865⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4234,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u87 Z1051 87),Z5202,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2326,(R Z6440 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z7268,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4612 u102 102),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1280,Z5357,Z1280,Z1280⟩,⟨(R u49 Z2509 49),(R Z6760 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z7631 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z557 79),Z4791,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5622 u102 102),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u113 Z2732 113),(R Z6920 u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3706,Z7839,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z786 79),(R Z5028 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5996 u68 68) u99 99),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7108 u28 28) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3980⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4296,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1086,Z5244,Z1086,Z1086⟩,⟨Z2349,(R (R Z6560 u98 98) u116 116),Z2349,Z2349⟩,⟨Z3208,Z7331,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z421 1),(R Z4668 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,Z5394,Z1341,Z1341⟩,⟨(R u113 Z2535 113),(R (R Z6808 u68 68) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R (R Z7664 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z622 15),(R Z4840 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1729,(R (R Z5796 u102 102) u106 106),Z1729,Z1729⟩,⟨Z2778,(R Z6976 u28 28),Z2778,Z2778⟩,Z3761⟩,⟨⟨Z889,Z5070,Z889,Z889⟩,⟨Z2107,(R Z6092 u116 116),Z2107,Z2107⟩,⟨Z2989,(R Z7141 u99 99),Z2989,Z2989⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4122,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z960 87),Z5115,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2156,Z6204,Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z7186,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z269,(R Z4420 u90 90),Z269,Z269⟩,⟨(R u87 Z1167 87),Z5304,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2369,Z6696,Z2369,Z2369⟩,⟨(R u127 Z3251 127),(R (R Z7424 u28 28) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z480,(R Z4737 u90 90),Z480,Z480⟩,⟨Z1429,(R Z5518 u90 90),Z1429,Z1429⟩,⟨(R u49 Z2595 49),(R Z6861 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,(R Z7747 u98 98),Z3561,Z3561⟩⟩,⟨⟨Z704,Z4917,Z704,Z704⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨(R u63 Z2823 63),Z7032,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R Z5175 u106 106),Z998,Z998⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6312 u98 98),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3113 108),(R Z7234 u28 28),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z298 u102 102),Z4500,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1201 24),(R Z5339 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6736 u28 28) u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R (R Z7594 u98 98) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),(R Z4775 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5568 u90 90) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2671 u36 36),Z6899,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3651,(R Z7796 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z742 79),Z4950,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1948 u40 40),Z5865,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7065 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4244,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1058,Z5206,Z1058,Z1058⟩,⟨Z2330,(R (R Z6460 u28 28) u99 99),Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z7281,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z354,(R Z4620 u102 102),Z354,Z354⟩,⟨(R Z1286 u90 90),Z5361,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2515 49),(R Z6764 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R (R Z7646 u28 28) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4796,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5677 u102 102),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u113 Z2743 113),(R Z6934 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,Z7851,Z3718,Z3718⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6020 u68 68) u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2956 113),(R Z7114 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4304,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u30 (R u24 Z1090 24) 30),Z5255,(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨Z2353,(R Z6580 u99 99),Z2353,Z2353⟩,⟨Z3215,(R (R Z7340 u28 28) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z437 65),Z4684,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5400 u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2541,(R (R (R Z6819 u28 28) u68 68) u98 98),Z2541,Z2541⟩,⟨Z3496,(R (R Z7675 u28 28) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z647 79),(R Z4874 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u36 36),(R (R Z5800 u102 102) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2788,(R Z6981 u28 28),Z2788,Z2788⟩,Z3765⟩,⟨⟨(R Z911 u90 90),Z5076,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2125,Z6112,Z2125,Z2125⟩,⟨Z3002,(R Z7149 u116 116),Z3002,Z3002⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z5135,Z967,Z967⟩,⟨Z2203,Z6228,Z2203,Z2203⟩,⟨Z3068,Z7196,Z3068,Z3068⟩⟩,⟨⟨Z273,Z4440,Z273,Z273⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5311,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2378,Z6712,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R Z7451 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z484,Z4748,Z484,Z484⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5528 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2606 49),(R Z6873 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3579,(R (R Z7763 u98 98) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z712,(R Z4923 u90 90),Z712,Z712⟩,⟨(R Z1922 u102 102),(R Z5838 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),Z7036,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1020 u68 68) u116 116),Z5186,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2295,(R Z6340 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z7249 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4590 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1236,(R Z5345 u106 106),Z1236,Z1236⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6745 u68 68) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z7609 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z539 79),Z4779,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1499 u95 95),(R Z5577 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2701 49),(R Z6907 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3672,(R Z7812 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z747 79),(R Z4974 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1990,(R Z5956 u68 68),Z1990,Z1990⟩,⟨(R u49 Z2920 49),Z7081,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4261,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,(R (R Z5226 u90 90) u102 102),Z1076,Z1076⟩,⟨Z2340,(R (R Z6484 u28 28) u116 116),Z2340,Z2340⟩,⟨Z3183,Z7289,Z3183,Z3183⟩⟩,⟨⟨(R u104 Z383 104),Z4636,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u30 Z1295 30),(R Z5384 u102 102),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u113 Z2526 113),(R Z6773 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R (R Z7651 u28 28) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u108 Z595 108),(R Z4814 u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1525 30),(R Z5692 u106 106),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2753,(R Z6943 u116 116),Z2753,Z2753⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5050,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨Z2968,(R (R Z7128 u98 98) u99 99),Z2968,Z2968⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4376 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1094 30),(R Z5282 u102 102),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2357,Z6608,Z2357,Z2357⟩,⟨(R Z3225 u94 94),(R Z7360 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4700,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5405,Z1371,Z1371⟩,⟨(R u49 Z2545 49),(R (R Z6825 u28 28) u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3503,(R Z7684 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z658 79),(R Z4885 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),(R Z5804 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2797,(R (R Z6998 u98 98) u116 116),Z2797,Z2797⟩,Z3774⟩,⟨⟨(R Z915 u90 90),Z5084,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2133 u106 106),(R Z6136 u99 99),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7160 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31483 ok31483)
