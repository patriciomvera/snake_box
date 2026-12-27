import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 891810587452260388) (lf 57349)) (node (lf 720662262378037388) (lf 927848738507571264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128106595147913) (lf 900819986669961270) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 1062972120894373958) (lf 16846250155) (lf 16846250155))) (node (node (lf 40133315338245) (lf 3227987) (lf 972886382303821862) (lf 40133315338245)) (node (lf 15503581351) (lf 9297843639466133225488) (lf 15503581351) (lf 15503581351)) (node (lf 50033618231379) (lf 1080977167783460942) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 6272640657369000624136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 107214597963811) (lf 945863679390810168) (lf 1224996691971784716)) (node (lf 12282388627) (lf 9297942723055982067736) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388745191374922) (lf 122610043158540) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8389615731) (lf 1044912086343516172) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 990910678431400004) (lf 12282159239)) (node (lf 8389107741) (lf 8855301932278463594524) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 1004418176765280294) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 765693304271880212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204359) (lf 3359031) (lf 14496006180) (lf 1204359)) (node (lf 1319055) (lf 981894683016511560) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 9150449853951027707962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 1098993770618060882) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 3440993) (lf 891806189405831210) (lf 2885787659)) (node (lf 837765199679471754) (lf 9150368766067990708240) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158341) (lf 9298276037806919712880) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 1044909887320424456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812111379) (lf 878307490117713936) (lf 127557845188664) (lf 1812111379)) (node (lf 31339772698647) (lf 7600923333064909127704) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369947) (lf 1004410478975811604) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 9002776796880513089548) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307280490633) (lf 963877534318641198) (lf 1098997069622706246) (lf 119307280490633)) (node (lf 140750441922720) (lf 8043744272225569259548) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047274535) (lf 122607492366386) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 1044916484390223892) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 1062958370958917668) (lf 4630618117)) (node (lf 4362346525) (lf 117653516222531) (lf 4362346525) (lf 4362346525)) (node (lf 15906463885) (lf 8043681241621995257920) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 1099005867393450088) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957195) (lf 3285391) (lf 1044953872215113770) (lf 1140957195)) (node (lf 25841409253391) (lf 9298023783451228373008) (lf 25841409253391) (lf 25841409253391)) (node (lf 1540295949585891350) (lf 105012487716872) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712130775) (lf 8707754990291166740488) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 837759151089598488) (lf 990900775847247932) (lf 1220629)) (node (lf 66524816023607) (lf 1134990677303263256) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 122606955348004) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 1044912086343712780) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 900827140072210486) (lf 8707908153360427843666) (lf 6107389979)) (node (lf 15369576645) (lf 7379562416274619760686) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 127556167467064) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 8117513229723985657876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1062977062656868388) (lf 4764852231)) (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 1504262753983479822) (lf 9150666030031676768320) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175177961) (lf 666607515668217864) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 3506553) (lf 9002902918560800620594) (lf 9731956875)) (node (lf 1433745) (lf 6715317487938654404632) (lf 1433745) (lf 1433745)) (node (lf 136903762043033) (lf 1099000913752653832) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872528070710259417144) (lf 666609714423037964) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537345173) (lf 878297595318222876) (lf 1098999263142838332) (lf 10537345173)) (node (lf 138001260109979) (lf 7084369465202851627036) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 120959097602084) (lf 1876163) (lf 1876163)) (node (lf 14093889000144529899582) (lf 1044953870201847820) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 51129237020685) (lf 107214866645050) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 1116988373153251374) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 1004413780731969604) (lf 16712016073) (lf 16712016073)) (node (lf 3490073) (lf 990883183660941348) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 4026990628) (lf 548869)) (node (lf 990878240020267148) (lf 963877535526600768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107668906181) (lf 9150512902146787754038) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 122610043666506) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740205138888510980100) (lf 3359063) (lf 1044953871946678310) (lf 9740205138888510980100)) (node (lf 1368201) (lf 7379400270195359711248) (lf 1368201) (lf 1368201)) (node (lf 63228026183699) (lf 9298239990318203011150) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 765686707202113544) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 117660831105059) (lf 1062957271447273528) (lf 9731956873)) (node (lf 102816619585683) (lf 819738700702728216) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1062954524816015372) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 747674507984289804) (lf 8255332443) (lf 8255332443))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 8560280149878373056580) (lf 1253401)) (node (lf 516151) (lf 8043681221830785957916) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1062954526560845862) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 9002812830075578630164) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3211577) (lf 134148203708452) (lf 1335435)) (node (lf 1269903) (lf 1117002666804314147) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 9150485882748046737466) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 127558315868264) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3539297) (lf 990885382684377130) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 819734302656217104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 122609103093823) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 118756383096840) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422773267) (lf 107212048072720) (lf 1062977062656868408) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 9150449835259330035736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1004418175557320724) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492573) (lf 76969840934924) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 972865490711134356) (lf 1116988373152940067) (lf 9003056051943247773766) (lf 972865490711134356)) (node (lf 614467) (lf 9298239962830412316700) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 122610043469874) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 7453367392674450538516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 118761349333028) (lf 9463472261)) (node (lf 270361) (lf 131954482479188) (lf 270361) (lf 270361)) (node (lf 1941725) (lf 927847081992372288) (lf 1941725) (lf 1941725)) (node (lf 1974385) (lf 630578717038575624) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 3482023) (lf 8707908131370195288106) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 9150512881256066826256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 1004410478170505224) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8117513223126915891208) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 1062960569982206012) (lf 46731190542357)) (node (lf 1405189058732695606) (lf 9298140881439586730008) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 193522637176864) (lf 14965735460) (lf 193522637176864) (lf 193522637176864)) (node (lf 9445872513900345131228) (lf 7748515293456293724172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 1062970472834891868) (lf 14698127515)) (node (lf 56630687948871) (lf 8855301942174068244526) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960349040712) (lf 122608700391484) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326221) (lf 1062968269248233492) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 7231889380094826070054) (lf 10134560903)) (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 9150512912042392404040) (lf 16040714439) (lf 16040714439)) (node (lf 1974505) (lf 8117233999950018412552) (lf 1974505) (lf 1974505))) (node (node (lf 11745222795) (lf 3375485) (lf 1044953872751984690) (lf 11745222795)) (node (lf 1581201) (lf 8855139800492854706200) (lf 1581201) (lf 1581201)) (node (lf 136354006220952) (lf 122604942032908) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905775456473) (lf 9002677717688710758412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237015) (lf 878304192388087836) (lf 8117459212916736180292) (lf 1237015)) (node (lf 1126004372998078618) (lf 9150404801462079504412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 129749620351012) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 9003074034455920082956) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259970569) (lf 9298276001523035996206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 1004423676336767044) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 93462515236900) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 120952453529636) (lf 286739)) (node (lf 270351) (lf 1080971125838446656) (lf 270351) (lf 270351)) (node (lf 14564270217) (lf 1135007169977679926) (lf 14564270217) (lf 14564270217)) (node (lf 13429788193594314408036) (lf 122610043732050) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13490004103) (lf 3490135) (lf 7305712387385840779306) (lf 13490004103)) (node (lf 15570616456) (lf 9150287701274697891856) (lf 15570616456) (lf 15570616456)) (node (lf 1089990970954113218) (lf 1080983764853276756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867109) (lf 972870987127537672) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940489) (lf 878287698908119056) (lf 1044943972181000248) (lf 9731940489)) (node (lf 1999026) (lf 7084387477402337886232) (lf 1999026) (lf 1999026)) (node (lf 138003407855771) (lf 122605478903828) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 765688906493804556) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330320810210796666888) (lf 878304193596047406) (lf 9003056050843736145988) (lf 10330320810210796666888)) (node (lf 1564855) (lf 7896134290838605381660) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 882810541734133802) (lf 16443580645) (lf 16443580645)) (node (lf 1056881) (lf 118757188370452) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 118760409694244) (lf 7158066364012550996100)) (node (lf 1564823) (lf 113255335444515) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 1116994970223018042) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 134155385634932) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 3309923) (lf 972885283060613162) (lf 10403029131)) (node (lf 4093992973) (lf 7379535378184181071888) (lf 4093992973) (lf 4093992973)) (node (lf 12544200348022960848916) (lf 860264503768612872) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 1098953083654209544) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 909834881834975292) (lf 10403094675)) (node (lf 135801968418983) (lf 8855337958876459368472) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 1044940126843371540) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 990868890009927692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 1135002771930857507) (lf 9003002010946742485066) (lf 1269787)) (node (lf 1663171) (lf 819750795330633774) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 107756703440952) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 8707745989688981749780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 1098993765584617508) (lf 13221601413)) (node (lf 10805813401) (lf 1080981571400237142) (lf 10805813401) (lf 10805813401)) (node (lf 14832672909) (lf 963875879145603136) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200723052) (lf 630578718380752904) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 3195253) (lf 118759201669170) (lf 1171471)) (node (lf 11745452175) (lf 1116971880478834704) (lf 11745452175) (lf 11745452175)) (node (lf 118211661586583) (lf 945860934235734024) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 1062968268442927112) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187346) (lf 963859940656201752) (lf 1062964968028782652) (lf 10182981046451145187346)) (node (lf 67624059232307) (lf 6715398554930970476572) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 122608700391460) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 8707745985290935238668) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 1135014320695902262) (lf 1099008065946943596) (lf 14698111115)) (node (lf 127008023060679) (lf 8855337970971087274030) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 14497079356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490065) (lf 9003056024455457079316) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 118758396330022) (lf 13355835527)) (node (lf 1368103) (lf 6862873421732043227152) (lf 1368103) (lf 1368103)) (node (lf 1974479) (lf 1135017065582329928) (lf 1974479) (lf 1974479)) (node (lf 7852679219) (lf 882780298319003656) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 3506557) (lf 9003056040948131495986) (lf 13892968591)) (node (lf 131954281660560) (lf 6862972505321892069400) (lf 131954281660560) (lf 131954281660560)) (node (lf 1794139) (lf 122604942196748) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 76969572335628) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838659603) (lf 900827138327379996) (lf 8117477227315245695044) (lf 5838659603)) (node (lf 35738222026781) (lf 8043618171436002656284) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 134155384815652) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 882786895388770324) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 1116999922454822970) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502125765) (lf 9297996782744185028662) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 1062972120760156228) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 945849385739436068) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 107756703416356) (lf 1204357)) (node (lf 516119) (lf 1135014321366990912) (lf 516119) (lf 516119)) (node (lf 1663051) (lf 7379562422871689527354) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1044957723190165586) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490069641) (lf 3277149) (lf 882798990016839722) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 7084333429808762830864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8929206034056095482002) (lf 1135039055815114836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 9002812823478508863496) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187977) (lf 878301992559493136) (lf 990907372917112888) (lf 1187977)) (node (lf 1998996) (lf 8855274908481676066840) (lf 1998996) (lf 1998996)) (node (lf 9224371956933029609626) (lf 122605479067668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 972870987395973132) (lf 16846315739) (lf 16846315739))) (node (node (lf 119307280507029) (lf 927848737299611694) (lf 8117513257211776352326) (lf 119307280507029)) (node (lf 96718788228421268288241696) (lf 981870486714220572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1044940128319766570) (lf 16443547845) (lf 16443547845)) (node (lf 17249050865) (lf 891794094777925652) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 1098986069003108388) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 1080977171206242382) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941707) (lf 9298276008120105762874) (lf 1941707) (lf 1941707)) (node (lf 16175194319) (lf 1099000919389798492) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3260777) (lf 8560181056392919564330) (lf 11476885643)) (node (lf 7315365925) (lf 7600923328666862616592) (lf 7315365925) (lf 7315365925)) (node (lf 65426781003847) (lf 122604673597448) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 8707745983091911983112) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 878287699444989976) (lf 1044942872669356092) (lf 14161207443)) (node (lf 1107989974220161174) (lf 9150512885654113337368) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766813) (lf 1099000914557960212) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 891789696731414540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 837769597188259894) (lf 1062968273408983122) (lf 6107144219)) (node (lf 11953868501719538221060) (lf 7084387489496965791790) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266164902) (lf 122608834625592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 134154915053604) (lf 1006706695)) (node (lf 12953329817) (lf 1080983770423492698) (lf 12953329817) (lf 12953329817)) (node (lf 61028197556295) (lf 1135012667535818816) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 972854494452875272) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301739535) (lf 3252619) (lf 972885283597484082) (lf 5301739535)) (node (lf 96218744414351) (lf 9150666003643397701648) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 1044940126038065160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 8707908112678497615880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321931657363) (lf 1116999920173121560) (lf 129756868476988) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 783712102706954268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 115461539381284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 8707754992490189996044) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025421) (lf 900827140340645946) (lf 33537051025421) (lf 33537051025421)) (node (lf 7896134315035445444742) (lf 9150512897748741242926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016101) (lf 129755190755388) (lf 16712016101) (lf 16712016101)) (node (lf 3293461) (lf 882796790993436708) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 1062940778772791334) (lf 7305658333200028598407)) (node (lf 10847144907794593103878) (lf 684626313834856464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974473) (lf 9298239987019668127816) (lf 1974473) (lf 1974473)) (node (lf 16846332147) (lf 990866690986508296) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143082815497) (lf 3506559) (lf 127550328635448) (lf 18143082815497)) (node (lf 11289920813158002606098) (lf 783709903683698712) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398212635) (lf 1004411577950584844) (lf 51133398212635) (lf 51133398212635)) (node (lf 1121531563521933528) (lf 909804095509135372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282175639) (lf 107212853379100) (lf 8117513256112264724548) (lf 12282175639)) (node (lf 68723570860061) (lf 7379562406379015110684) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 105014501015590) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 1062930883167944724) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 900825489529700416) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012103) (lf 8043645207327418089526) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 122610043633734) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 1062942977795899428) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 118759201587236) (lf 90117)) (node (lf 8117288054694580748428) (lf 105558753935395) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564270277) (lf 8855337975369133785142) (lf 14564270277) (lf 14564270277)) (node (lf 15772246187) (lf 1098987173548294214) (lf 15772246187) (lf 15772246187))) (node (node (lf 40133852274697) (lf 3277139) (lf 972892979373686822) (lf 40133852274697)) (node (lf 12282290311) (lf 6420169578360718196752) (lf 12282290311) (lf 12282290311)) (node (lf 63227757764691) (lf 1117005965339295822) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 7748380183268449107976) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 107214866432035) (lf 118760409694264) (lf 1224996691971784712)) (node (lf 16308953267) (lf 6863008534118911098904) (lf 16308953267) (lf 16308953267)) (node (lf 12765561280206010400794) (lf 1004423672578670604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8389615723) (lf 1062926485121433612) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 1044953873959944260) (lf 14429642887)) (node (lf 11658900736126696767516) (lf 9150449837458353291292) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7852630117) (lf 122610043371558) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 765693304540315668) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335431) (lf 3424567) (lf 120952453562404) (lf 1335431)) (node (lf 1564833) (lf 1080973869248479267) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 9298023806540972556346) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3473761) (lf 909820588183748650) (lf 5033271307)) (node (lf 1053944579064422562) (lf 9297942718657935556624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 122605479125012) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 1062924286098341896) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 900809545336029200) (lf 129756868476984) (lf 3422724115)) (node (lf 65424767508519) (lf 864774696976515096) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241869853) (lf 1004411578487455764) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 801717703244398604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307817394313) (lf 981891932828155950) (lf 8560280150977884684358) (lf 119307817394313)) (node (lf 1597507) (lf 9150566931048665137180) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 1004410480989077554) (lf 7449927719) (lf 7449927719)) (node (lf 1157563659344281792) (lf 1062930883168141332) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 1098987168514752548) (lf 2483200005)) (node (lf 270365) (lf 117660831105108) (lf 270365) (lf 270365)) (node (lf 1810629) (lf 8855337980866691924032) (lf 1810629) (lf 1810629)) (node (lf 16040911023) (lf 1099008064269221996) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957189) (lf 3375473) (lf 1062968270724628522) (lf 1140957189)) (node (lf 61026049810471) (lf 8855337954478412857360) (lf 61026049810471) (lf 61026049810471)) (node (lf 1540295949585793046) (lf 122604673761288) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712130743) (lf 9002902895471056437256) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 878304192119652376) (lf 1044943972181000252) (lf 15944596496403)) (node (lf 66524279136281) (lf 8043744270026546003992) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 105015306240036) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 1062926485121630220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 927848737836482614) (lf 9003056058540317540434) (lf 10537361555)) (node (lf 1026930679425286276) (lf 7600923345159537033262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 127558314950712) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326217) (lf 8707809040083765051412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1099005860212703268) (lf 4764917767)) (node (lf 319523) (lf 1135039058432458864) (lf 319523) (lf 319523)) (node (lf 1504262753983447054) (lf 9298239982621621616704) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 17248952557) (lf 7231790284410349322248) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 3187075) (lf 9002920932959310135346) (lf 9731956871)) (node (lf 1974447) (lf 7084252369413516525592) (lf 1974447) (lf 1974447)) (node (lf 136903761928345) (lf 860268902083624972) (lf 136903761928345) (lf 136903761928345)) (node (lf 13872528070710125199416) (lf 666609714691473420) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268876933) (lf 819744752848519196) (lf 1062977062656868412) (lf 10268876933)) (node (lf 138001260044443) (lf 7379517370382741323804) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 122610311200804) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 1062968268711362572) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 963872585778118714) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 1135002771931168814) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 1004418178778546244) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522841) (lf 1062940778772611108) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 107756703383588) (lf 90119)) (node (lf 990879889489035404) (lf 981890282822516800) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 119310502109321) (lf 981884780365381686) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194661) (lf 1044957722653294666) (lf 7584194661) (lf 7584194661))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 1062968270456193062) (lf 9740205143286557491204)) (node (lf 1908903) (lf 7600761199080276983824) (lf 1908903) (lf 1908903)) (node (lf 102158438002440724053245970) (lf 981902372551442516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 765686707470549000) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187983) (lf 119859854393379) (lf 1098986069003108408) (lf 1187983)) (node (lf 8929061901273685835922) (lf 8043600154838469885976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 1098983321835044876) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255266907) (lf 8707610877302113878028) (lf 8255266907) (lf 8255266907))) (node (node (lf 31337759301641) (lf 819750800632234030) (lf 8707854102468317904964) (lf 31337759301641)) (node (lf 516143) (lf 8855337961075482624028) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 1062972118746890278) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 81367887446036) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3277113) (lf 891820483057057828) (lf 1597579)) (node (lf 1564827) (lf 1117002666804314179) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 9298059835337991585850) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 129756869156972) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 3162467) (lf 1044928579018129450) (lf 5033385995)) (node (lf 4093992997) (lf 8855256889685120040976) (lf 4093992997) (lf 4093992997)) (node (lf 64327672045589) (lf 122609640030271) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114405) (lf 990866690986704904) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 963877532305375248) (lf 1099005860212703288) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 9298023787849274884120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 122610043224084) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 882782497342423052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972861642219094152) (lf 1116988376039227438) (lf 9003074066341757288518) (lf 972861642219094152)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1044957721042681906) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 7748515297854340235284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 990907372917112868) (lf 10000343173)) (node (lf 4362346513) (lf 136352529055828) (lf 4362346513) (lf 4362346513)) (node (lf 1810573) (lf 8855365002464456196160) (lf 1810573) (lf 1810573)) (node (lf 62129856946281) (lf 6124949611188743929864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537279629) (lf 3506545) (lf 9003074050948594499626) (lf 10537279629)) (node (lf 11142328850567594819598) (lf 9298086833846011674640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 891817738707189768) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 9002956938666584981512) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509573) (lf 927848735823216664) (lf 118761349333052) (lf 46731190509573)) (node (lf 1405189058732695576) (lf 9150666008041444212760) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 193522637176864) (lf 12818284580) (lf 193522637176864) (lf 193522637176864)) (node (lf 1153060609606975724) (lf 972885281047347212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 1080971125167358006) (lf 1098999269853921372) (lf 12550627475)) (node (lf 47834057990151) (lf 9150449847353957941294) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004680) (lf 122609103093820) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375377) (lf 1098997066267262996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 7305676356389798494246) (lf 11208302727)) (node (lf 1400995) (lf 5756068777307456864272) (lf 1400995) (lf 1400995)) (node (lf 13893165199) (lf 981894675970031688) (lf 13893165199) (lf 13893165199)) (node (lf 2105585) (lf 765686706262540296) (lf 2105585) (lf 2105585))) (node (node (lf 13892706443) (lf 3391869) (lf 1062968271261499442) (lf 13892706443)) (node (lf 1974465) (lf 9150287705672744402968) (lf 1974465) (lf 1974465)) (node (lf 1117012018962432152) (lf 1004393985764278284) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141303956283625) (lf 747674506507878412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 864780749122306076) (lf 8707755023276515573828) (lf 3691192343)) (node (lf 1126004372998013082) (lf 7084387479601361141788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 129755190755364) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 765693303332306964) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1477237857281687560) (lf 7084387493895012302902) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7315742763) (lf 1044942878508122180) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 882798990016725028) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 127550328602660) (lf 77978150488493595035746308)) (node (lf 221207) (lf 1116998271643877440) (lf 221207) (lf 221207)) (node (lf 15638012041) (lf 9150566945342316298294) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 990907379560972370) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268778629) (lf 3359067) (lf 7748434245155675324458) (lf 10268778629)) (node (lf 1400875) (lf 9297861653864642740240) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 1117012562409111636) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867093) (lf 8560054936911655288840) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10805715085) (lf 783715955024183312) (lf 1098987168514752568) (lf 10805715085)) (node (lf 16376021140) (lf 7600896311467144855576) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675210) (lf 1004393986301149204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 7231889365801174908940) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598996) (lf 864786796906020910) (lf 9003074065242245660740) (lf 10330428900450345598996)) (node (lf 1564847) (lf 9150512887853136592924) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1004411579963850794) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 1062930883168108564) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3391803) (lf 990899676335603748) (lf 1089541)) (node (lf 1826967) (lf 113262784577614) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 9150566947541339553850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1044957723861254236) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3342691) (lf 8117450191423830261802) (lf 11476770955)) (node (lf 7315365931) (lf 9150422809263519252496) (lf 7315365931) (lf 7315365931)) (node (lf 12544308438262509879316) (lf 1004379691844468744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147507) (lf 7748515291257270468616) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 945863679390810172) (lf 12013707411)) (node (lf 135801968320663) (lf 9150485864056349065240) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788973043740) (lf 1044957719029415956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419804) (lf 1062926485121597452) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378259) (lf 1135002774548742190) (lf 9003074068540780544074) (lf 1946378259)) (node (lf 1728707) (lf 8855256906177794457646) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 107764957872184) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 9002893894868871446548) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 120960775323684) (lf 13221666949)) (node (lf 10805813393) (lf 1117010368419266646) (lf 10805813393) (lf 10805813393)) (node (lf 15906611341) (lf 981890277923520576) (lf 15906611341) (lf 15906611341)) (node (lf 1657395039200723048) (lf 630578718649188360) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 3277173) (lf 1044932977064640562) (lf 1140973579)) (node (lf 16040452267) (lf 1134986279256752144) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 1004418174752014344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 1098997065461956616) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981044251920580612) (lf 963877532842246168) (lf 1098993765584617532) (lf 10182981044251920580612)) (node (lf 67624059232299) (lf 6862972507520915324956) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 108864469516324) (lf 942183) (lf 942183)) (node (lf 1153060609204256988) (lf 9002893890470824935436) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 9003056064037875679324) (lf 14698373275)) (node (lf 127008023109831) (lf 9150485876150976970798) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 122610311200828) (lf 16712016103) (lf 16712016103)) (node (lf 3522833) (lf 9003074038853966594068) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 118758396362790) (lf 11208417415)) (node (lf 30239724199943) (lf 7084234350616960499728) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695889) (lf 9150566955237920948296) (lf 1695889) (lf 1695889)) (node (lf 8255332435) (lf 891787497707962376) (lf 8255332435) (lf 8255332435))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 9003074055346641010738) (lf 7600842263877932630150)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 105012756185100) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 76969840771084) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 927831143905607708) (lf 8707773037675025088580) (lf 5838921751)) (node (lf 68723839311931) (lf 8855274910680699322396) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 860280998456541222) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 945837291111481364) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 1135009371618508858) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595147973) (lf 7379562420672666271798) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1099000917779185732) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 118758664650788) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 108856349261860) (lf 1335429)) (node (lf 10551816850932691550222) (lf 927851485340483656) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 58829979639883) (lf 7600923351756606799930) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 1062964973599031378) (lf 16175177957) (lf 16175177957))) (node (node (lf 13490135177) (lf 3318163) (lf 118758664765482) (lf 13490135177)) (node (lf 102816082649227) (lf 7379481334988652527632) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 1135043453861691476) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 882780298319167496) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1319057) (lf 837759150552727568) (lf 1044950569250865208) (lf 1319057)) (node (lf 1499191) (lf 9150422813661565763608) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 105013293056020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 8117333081340843999244) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280507017) (lf 95663149137955) (lf 990910678565617734) (lf 119307280507017)) (node (lf 11806492703664705601568) (lf 1080949679992766492) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099008067021611204) (lf 1044957720505810986) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050817) (lf 945837291111677972) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 118760543928356) (lf 4630585349)) (node (lf 1318945) (lf 1080977173353726030) (lf 1318945) (lf 1318945)) (node (lf 1663117) (lf 7600959383852160712768) (lf 1663117) (lf 1663117)) (node (lf 16175194287) (lf 1062977068226936936) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3309929) (lf 8707755008982864412714) (lf 13624500363)) (node (lf 7315169293) (lf 864770298930003984) (lf 7315169293) (lf 7315169293)) (node (lf 47834326425623) (lf 1004393985495842824) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 9002893888271801679880) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 783715955561054232) (lf 1062957271447273532) (lf 12013756563)) (node (lf 1107989974220062870) (lf 981868287690965016) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353181) (lf 105014500835364) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 945832893065166860) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107127827) (lf 878304194132918326) (lf 1098997070428012626) (lf 6107127827)) (node (lf 11953940559313576148996) (lf 837765193840148526) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 122609640030264) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 972888580119150612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1044956066809085988) (lf 1543577607)) (node (lf 12953329809) (lf 1117012567442522202) (lf 12953329809) (lf 12953329809)) (node (lf 43435743043599) (lf 8855419045659984740416) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194345) (lf 8559919828922833928200) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301723147) (lf 3375481) (lf 9002893911361545863218) (lf 5301723147)) (node (lf 131403384971431) (lf 9298239956233342550032) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 1044957718224109576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 9003056017858387312648) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268876947) (lf 1134996726496591896) (lf 134154915053628) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 8855220867485170778140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 122609640030244) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 972892977628856332) (lf 1007735) (lf 1007735))) (node (node (lf 51129237069837) (lf 927843788759089210) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486430125394151096454) (lf 963865983540953134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 129757338239036) (lf 15638241481) (lf 15638241481)) (node (lf 3326229) (lf 891803990382395428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3490127) (lf 7748515307749944885286) (lf 1122313)) (node (lf 10847144912192639614982) (lf 8043465042451602014224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646737) (lf 9298276015816687157320) (lf 1646737) (lf 1646737)) (node (lf 16443662547) (lf 1044909887320260616) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 129749620326456) (lf 10035172900632860393480)) (node (lf 11289920815357025861650) (lf 8043564126041450856472) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 945860934504169484) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315186392) (lf 945832893064970252) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 8560235113882099269700) (lf 14429659287)) (node (lf 4362575901) (lf 7600923335263932383260) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 1098959680723779604) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 900825483422752832) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490512009) (lf 8855301946572114755638) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1004423676470984774) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 1098971775351734308) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 1044932977064558628) (lf 155653)) (node (lf 990879889489084564) (lf 105564055699520) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012101) (lf 9150485880549023481910) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 1099000917913403462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9739988966106397196292) (lf 3293523) (lf 9002956955159259398182) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 6715317483540607893520) (lf 15503646887) (lf 15503646887)) (node (lf 47834460741651) (lf 1135020364117213262) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315699) (lf 972868788104249352) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 107215269134371) (lf 990899676335603768) (lf 1224996691971768328)) (node (lf 12550824083) (lf 7379517368183718068248) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 1044940126306500620) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615707) (lf 1098955282677268492) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 1116999920441557020) (lf 1062968272469459012) (lf 14429905047)) (node (lf 532543) (lf 9298023790048298139676) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1004423674323501094) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 8707628896098669903892) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3506487) (lf 127550328635428) (lf 1597575)) (node (lf 1826977) (lf 1080973869248479299) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 900822185693216826) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211051) (lf 122610312216668) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885804043) (lf 3490145) (lf 945849385739583530) (lf 2885804043)) (node (lf 1053937981793255562) (lf 7084369458605781860368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158293) (lf 14965792804) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 882780298319200264) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 900827137522073616) (lf 134154915053624) (lf 5570207763)) (node (lf 30239992635415) (lf 8043645190834743672856) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 1004413777510744084) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 801717703512834060) (lf 2072701) (lf 2072701))) (node (node (lf 720660063086346376) (lf 1080959579020197934) (lf 9003002008747719229510) (lf 720660063086346376)) (node (lf 565315) (lf 9298140883638609985564) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 1098959680723976212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 118760812396580) (lf 4630683653)) (node (lf 2214797329) (lf 119852807913507) (lf 2214797329) (lf 2214797329)) (node (lf 1941701) (lf 9150485886046581620800) (lf 1941701) (lf 1941701)) (node (lf 16040714415) (lf 1099008066416705644) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946296333) (lf 3408241) (lf 8707854088174666743850) (lf 1946296333)) (node (lf 11142112669538808283150) (lf 9150485859658302554128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441748167) (lf 122604673794056) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 972888579313844232) (lf 16577880279) (lf 16577880279))) (node (node (lf 46730922074131) (lf 864780748853870616) (lf 1062958370958917692) (lf 46730922074131)) (node (lf 66524816023577) (lf 8855419023669752184856) (lf 66524816023577) (lf 66524816023577)) (node (lf 23623368796) (lf 122607492284452) (lf 23623368796) (lf 23623368796)) (node (lf 141304224719069) (lf 1098955282677465100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361547) (lf 107214598209590) (lf 9003074072938827055186) (lf 10537361547)) (node (lf 1630279) (lf 864786791604420654) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 134155384815672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 9002956945263654748180) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 1099008059235991588) (lf 4765048839)) (node (lf 352291) (lf 1135039060579942512) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 9298276011418640646208) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 7748299118475156291592) (lf 1974509) (lf 1974509))) (node (node (lf 11745239183) (lf 3219847) (lf 8117513246216660074546) (lf 11745239183)) (node (lf 16174817455) (lf 702645110390882328) (lf 16174817455) (lf 16174817455)) (node (lf 136354006221000) (lf 1004384090159480844) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775554793) (lf 7231790286609372577804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 1099008059235991612) (lf 10537312389)) (node (lf 855786745484361882) (lf 819740899725983772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 127556167467044) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 1098997065730392076) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 51131384569869) (lf 51131384569869)) (node (lf 40136939708425) (lf 9150666020136072118318) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 122610043617348) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 801734195516096548) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 108856349229092) (lf 155655)) (node (lf 270363) (lf 981891934036115520) (lf 270363) (lf 270363)) (node (lf 128106595131529) (lf 1080963973643927606) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 1099000918181838922) (lf 8389533805) (lf 8389533805))) (node (node (lf 9740205143287027277828) (lf 3424599) (lf 801734196187250730) (lf 9740205143287027277828)) (node (lf 15637733513) (lf 702640712344371216) (lf 15637733513) (lf 15637733513)) (node (lf 102158438020455122562727954) (lf 1080981565829988436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 7231889363602151653384) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88520417976457) (lf 878285499884830736) (lf 945864778902454328) (lf 88520417976457)) (node (lf 16443138197) (lf 8855256894083166552088) (lf 16443138197) (lf 16443138197)) (node (lf 121510733439131) (lf 1099000914021089292) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 6567806579146423091212) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 878301994572759086) (lf 9003002007648207601732) (lf 31337759285257)) (node (lf 1581247) (lf 9150485866255372320796) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 1099000915765919782) (lf 6778560549) (lf 6778560549)) (node (lf 1056889) (lf 882786895388934164) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1335443) (lf 3309881) (lf 909834881834975268) (lf 1335443)) (node (lf 1826971) (lf 1117002671837872200) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 9298086856935755857978) (lf 13893197963) (lf 13893197963)) (node (lf 7449960527) (lf 129757339123820) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3195235) (lf 1062942977796046890) (lf 5033517067)) (node (lf 2885984269) (lf 9150404794865009737744) (lf 2885984269) (lf 2885984269)) (node (lf 64327135043605) (lf 14967046207) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 1044909887320457224) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 1099008059235991608) (lf 5570453523)) (node (lf 93696104730988573316399126) (lf 7600959361861928157208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820701) (lf 990896931314827284) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 945832893065134092) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972865490711134344) (lf 1116988373153112110) (lf 8117513259410799607882) (lf 972865490711134344)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1098983324385181746) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 972885281584218132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 1044950569250865188) (lf 13221568645)) (node (lf 270353) (lf 138551552344148) (lf 270353) (lf 270353)) (node (lf 1941645) (lf 9150512907644345892928) (lf 1941645) (lf 1941645)) (node (lf 13577380161132323242088) (lf 6272523563778688778248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 3539313) (lf 945853783786061874) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 981863889644453904) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 1004411577682149384) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 990910674404868104) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 83568521142296) (lf 990907372917112892) (lf 10182728842672787832836)) (node (lf 1531963) (lf 9298239960631389061144) (lf 1531963) (lf 1531963)) (node (lf 23623368736) (lf 14965768228) (lf 23623368736) (lf 23623368736)) (node (lf 1153060609606975708) (lf 8117450174931155845132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 1116999922186387510) (lf 1062977069904658536) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 9298023799943902789678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 115461539381308) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440913) (lf 8560280123490093989908) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 8707628905994274553894) (lf 13355786375)) (node (lf 1466531) (lf 6420151563962208682000) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 1080973869248577608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 74770549080072) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 3416479) (lf 1098997068280528946) (lf 11745222791)) (node (lf 1974417) (lf 9297861658262689251352) (lf 1974417) (lf 1974417)) (node (lf 1117012018962432152) (lf 860280996711710732) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141303956283609) (lf 765688905285795852) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838675991) (lf 878307490923020316) (lf 9002902928456405270596) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 7379535384781250838556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 129757338239012) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 81367618846740) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 1080971125435793466) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477237857281671176) (lf 837769591886659638) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960523) (lf 1044957722250641476) (lf 7449960523) (lf 7449960523)) (node (lf 3408159) (lf 891806189405683748) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 129749620293668) (lf 1106053)) (node (lf 221199) (lf 1116999922857476160) (lf 221199) (lf 221199)) (node (lf 128107668906121) (lf 9150666024534118629430) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177963) (lf 1004423677276291154) (lf 16175177963) (lf 16175177963))) (node (node (lf 13490004101) (lf 3391835) (lf 9002812842170206535722) (lf 13490004101)) (node (lf 3959808043) (lf 6715398548333900709904) (lf 3959808043) (lf 3959808043)) (node (lf 1089988771729391762) (lf 1135026961187029076) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306045013) (lf 8707628889501600137224) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1187981) (lf 878297594512916496) (lf 118760812396600) (lf 1187981)) (node (lf 16376021140) (lf 837753099212242968) (lf 16376021140) (lf 16376021140)) (node (lf 8191345281055680184474) (lf 1004396185324437524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 7305676342096147333132) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 878307492130979886) (lf 972888583474593862) (lf 10330428900450345598984)) (node (lf 1581121) (lf 9298086840443081441308) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 118760074985514) (lf 16443613413) (lf 16443613413)) (node (lf 1056833) (lf 1098959680723943444) (lf 1056833) (lf 1056833)))) (node (node (node (lf 872488965) (lf 3473723) (lf 1044942872669356068) (lf 872488965)) (node (lf 1564815) (lf 963883583041880142) (lf 1564815) (lf 1564815)) (node (lf 1663173) (lf 9150666026733141884986) (lf 1663173) (lf 1663173)) (node (lf 16175194347) (lf 1062972122370768988) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3178857) (lf 8560172049193664806954) (lf 13624254603)) (node (lf 7315218445) (lf 9297996761853464100880) (lf 7315218445) (lf 7315218445)) (node (lf 12544308438262509764628) (lf 1004384089891045384) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147495) (lf 972885280778911752) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 118760409694268) (lf 14161191059)) (node (lf 855784546461073558) (lf 9298059816646293913624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353243) (lf 1062954525352886292) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419772) (lf 1098955282677432332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378251) (lf 1135002771931029550) (lf 990910679370924114) (lf 1946378251)) (node (lf 1613893) (lf 9150404811357684154414) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 122608700391480) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 972886381095862292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882786900221427845) (lf 3260741) (lf 127557845188644) (lf 882786900221427845)) (node (lf 12953329821) (lf 1135024766928781398) (lf 12953329821) (lf 12953329821)) (node (lf 1062970471896088716) (lf 1080969471202066496) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200706664) (lf 7231754255613330292744) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973575) (lf 3309941) (lf 1062947375842558002) (lf 1140973575)) (node (lf 11745419407) (lf 9150566924451595370512) (lf 11745419407) (lf 11745419407)) (node (lf 8191327264458147414166) (lf 122610043125768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 8707854069482969071624) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981046450943836164) (lf 981891931351760920) (lf 120960775323708) (lf 10182981046450943836164)) (node (lf 94902964506261946789871642) (lf 7084333436405832597532) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 122608834625572) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 972886380558991372) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 878307492936286266) (lf 9003074078436385194076) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 9298059828740921819182) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257865) (lf 127556167467068) (lf 15638257865) (lf 15638257865)) (node (lf 3178773) (lf 765703198936973348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 990883183661121574) (lf 13355901063)) (node (lf 56628540137479) (lf 7379382255796850196496) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893181585) (lf 9298140907827865796680) (lf 13893181585) (lf 13893181585)) (node (lf 7718199347) (lf 945830694041714696) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3359103) (lf 107756703416376) (lf 1187857)) (node (lf 32439284424723) (lf 7379481339386699038744) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278171) (lf 882810539720867852) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315284712) (lf 882782497342259212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893331) (lf 927848736091652124) (lf 9002920942854914785348) (lf 10268893331)) (node (lf 4094124061) (lf 9150422815860589019164) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 118757188206612) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 121506572230805) (lf 121506572230805)) (node (lf 110514274869385) (lf 7600923349557583544374) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 1004413780866187334) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 990885382684229668) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 111055640952868) (lf 1597573)) (node (lf 1319067) (lf 927851487487967304) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 864793388674187322) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 1062972121699680338) (lf 16980517101) (lf 16980517101))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 1062942977796014122) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 783705505637187600) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 9298140915524447191126) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 891787497708126216) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 878304191582781456) (lf 1098993765584617528) (lf 1204243)) (node (lf 31339772796967) (lf 9297996766251510611992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 122605479100436) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 8560054939110678544396) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520954912905) (lf 95663149309998) (lf 1044953874094161990) (lf 88520954912905)) (node (lf 11806492703664705568800) (lf 1116978477548601372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 1062954526829281322) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 118757188403220) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3309885) (lf 990900775847247908) (lf 1409392645)) (node (lf 2214830105) (lf 1117005970372755534) (lf 2214830105) (lf 2214830105)) (node (lf 15906611403) (lf 900825484228100160) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 1062977070374420584) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 8117513241818613563434) (lf 7453250302387237781643)) (node (lf 7315365901) (lf 7896071233846752313360) (lf 7315365901) (lf 7315365901)) (node (lf 1540295949585891398) (lf 860280996443275272) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16712130803) (lf 972886380290555912) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 1098986069003108412) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1080947480969510936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944732) (lf 122606686879780) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792886373586534460) (lf 118756651532300) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959644171) (lf 864791194952532022) (lf 8560280157574954451026) (lf 3959644171)) (node (lf 97926681115941660810297348) (lf 9150422825756193669166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 14497079352) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 9002920916466635718676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1062970465587003428) (lf 2617319431)) (node (lf 864779649611399312) (lf 1135026963804553306) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 61028197556239) (lf 9150566950839874437184) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974511) (lf 8707493781512778776584) (lf 1974511) (lf 1974511))) (node (node (lf 5301723143) (lf 3424633) (lf 7748524321546269409330) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 9298275985030361579536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043081) (lf 1062972116733624328) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872528070710259515448) (lf 9003074032256896827400) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 1044956066809086012) (lf 10537312403)) (node (lf 102816351084699) (lf 9150368772665060474908) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 14497079332) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 8560235083095773691916) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521677) (lf 927848738104918074) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466154191170060422) (lf 981880382318870574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 134155384815676) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375385) (lf 945847186716147748) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 972885282792177702) (lf 13745036271623)) (node (lf 12282355879) (lf 8855121781696298680336) (lf 12282355879) (lf 12282355879)) (node (lf 1974417) (lf 963883575726997582) (lf 1974417) (lf 1974417)) (node (lf 16443662515) (lf 1062924286098178056) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 89620667195420) (lf 891820483057057848) (lf 10035172900632860393480)) (node (lf 92487031319406406267060242) (lf 8855220865286147522584) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 50033349713947) (lf 1004418175020449804) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410180968664) (lf 118756651335692) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12282159251) (lf 981874339434151964) (lf 8707809066472044118084) (lf 12282159251)) (node (lf 8389140541) (lf 864776895999770652) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 900827140743299136) (lf 121506840682637) (lf 121506840682637)) (node (lf 128107668906183) (lf 9150449851752004452406) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 1044943978019749958) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 97860561813540) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1098976173398310948) (lf 286725)) (node (lf 990879889489084556) (lf 107215269298240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490495625) (lf 9298059833138968330294) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1004418179181199434) (lf 1941613) (lf 1941613))) (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 990910676418134054) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 7084252365015470014480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 9298140911126400680014) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 6567806576947399835656) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 13086916643) (lf 1044942872669356088) (lf 9731956877)) (node (lf 16308986035) (lf 7600878297068635340824) (lf 16308986035) (lf 16308986035)) (node (lf 12765696388745191309338) (lf 1044957718492545036) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615675) (lf 6272640659568023879692) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 1134996726765027356) (lf 1098997069488488516) (lf 7896026202252887867526)) (node (lf 516155) (lf 900805693018800156) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 1044957720237375526) (lf 7315693605) (lf 7315693605)) (node (lf 1056893) (lf 7748434233061047418900) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1204363) (lf 3178809) (lf 129749620326436) (lf 1204363)) (node (lf 1269911) (lf 1080973874818842696) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 8855337977568157040698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 127557845901416) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 3514795) (lf 118758664798250) (lf 5033287691)) (node (lf 1053944578863022218) (lf 7379517363785671557136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045637) (lf 122608834625599) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 891787497708158984) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570224147) (lf 927848735286345744) (lf 1098999263142838328) (lf 5570224147)) (node (lf 65424633258023) (lf 8855301930079440338968) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 945860935041040404) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019261) (lf 9002812825677532119052) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7969714099905612644488) (lf 1080971124630487086) (lf 8707908146763358076998) (lf 7969714099905612644488)) (node (lf 581699) (lf 9150666010240467468316) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1004418177570586674) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 1062960569982205988) (lf 4630814725)) (node (lf 4362346521) (lf 119859854393428) (lf 4362346521) (lf 4362346521)) (node (lf 1613965) (lf 9298059838636526469184) (lf 1613965) (lf 1613965)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 9003001993354556440618) (lf 9887580933094851559428)) (node (lf 11142328850567594852390) (lf 9298059812248247402512) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415315) (lf 882810539452432392) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 972892977360420872) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 878307490654584856) (lf 118760812396604) (lf 46731190509587)) (node (lf 1405158271937331224) (lf 9150566928849641881624) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 23623073824) (lf 12818251812) (lf 23623073824) (lf 23623073824)) (node (lf 139104664527069) (lf 7305793435686459179020) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550643867) (lf 963877534855512118) (lf 1044956074325377116) (lf 12550643867)) (node (lf 47834058006599) (lf 7896071250339426730030) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 107764957872188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244301) (lf 990910675210174484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 765703200144965670) (lf 9597689991)) (node (lf 417827) (lf 1135043456478969976) (lf 417827) (lf 417827)) (node (lf 13893197967) (lf 8043708267617806041160) (lf 13893197967) (lf 13893197967)) (node (lf 17248952553) (lf 972858892499451912) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 3244411) (lf 9002956961756329164850) (lf 13892722831)) (node (lf 16174669969) (lf 8043483061248158040088) (lf 16174669969) (lf 16174669969)) (node (lf 119311374549144) (lf 105012755988492) (lf 119311374549144) (lf 119311374549144)) (node (lf 136905775554777) (lf 972858892767887372) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 702645114753925252) (lf 837759151358033948) (lf 972886384317087812) (lf 702645114753925252)) (node (lf 1126004372998078634) (lf 8855256896282189807644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 127558314950692) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 8707908114877520871436) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 981886984287633466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 9298239972726016966702) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 990899676335603775) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 93462246801444) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 14495973412) (lf 155659)) (node (lf 270359) (lf 1080969474624847936) (lf 270359) (lf 270359)) (node (lf 15638143177) (lf 1116992771199762486) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 118761350226002) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268778631) (lf 3473751) (lf 7231925411090868355114) (lf 10268778631)) (node (lf 1908873) (lf 8855139796094808195088) (lf 1908873) (lf 1908873)) (node (lf 133605361377491) (lf 1135024762163740756) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329415253) (lf 7305676339897124077576) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 118760543928376) (lf 9731940489)) (node (lf 1458324) (lf 9297978751853001097240) (lf 1458324) (lf 1458324)) (node (lf 138003407855819) (lf 105013292859412) (lf 138003407855819) (lf 138003407855819)) (node (lf 114248065300118170422165562) (lf 765688906225369100) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 31338296188937) (lf 837765199141748782) (lf 8707908145663846449220) (lf 31338296188937)) (node (lf 1564859) (lf 9298059818845317169180) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 105014769451050) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 945837291111645204) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3326265) (lf 945863679390810148) (lf 1597587)) (node (lf 1237135) (lf 1135017070347386952) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 1080966172667183162) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 134154915668084) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 3228003) (lf 7305793452179133595690) (lf 9597722763)) (node (lf 7315218469) (lf 7084387473004291375120) (lf 7315218469) (lf 7315218469)) (node (lf 12544308438262509879364) (lf 127558314950719) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135043461982863588) (lf 1062924286098374664) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 891820483057057852) (lf 10134659219)) (node (lf 100617327796375) (lf 900803493995544600) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 1004423673115541524) (lf 8389369885) (lf 8389369885)) (node (lf 68727329235005) (lf 118756651499532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972865490711117960) (lf 1116999921649516590) (lf 8560280153176907939914) (lf 972865490711117960)) (node (lf 1630403) (lf 7379517380278345973806) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1099000916571226162) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 8117450179329202356244) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 1062964968028782628) (lf 10000375941)) (node (lf 532513) (lf 981902379597906006) (lf 532513) (lf 532513)) (node (lf 15906611397) (lf 9298086860234290741312) (lf 15906611397) (lf 15906611397)) (node (lf 1657386792662171752) (lf 6567671468958578475016) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 702640716170477700) (lf 3178869) (lf 118759201636402) (lf 702640716170477700)) (node (lf 11745452199) (lf 1080943082922999824) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164807) (lf 1004413776705437704) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1044953869933412360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83418980732527781374738436) (lf 107212584943640) (lf 1044950569250865212) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 9298275989428408090648) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 107764957872164) (lf 843877) (lf 843877)) (node (lf 1153060609606910172) (lf 8560172032700990390284) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 1135007172595253302) (lf 1099005866923688040) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 900815588623450158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 122609640030268) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457297) (lf 9003001981259928535060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 882796790993584166) (lf 11208351879)) (node (lf 1315106069256880132) (lf 6715299469142098378768) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695945) (lf 1117002666804412488) (lf 1695945) (lf 1695945)) (node (lf 7852679251) (lf 74770817515528) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 3441021) (lf 9003001997752602951730) (lf 13892706439)) (node (lf 16174817425) (lf 6715398552731947221016) (lf 16174817425) (lf 16174817425)) (node (lf 136354006106264) (lf 105012756152332) (lf 136354006106264) (lf 136354006106264)) (node (lf 136905641238745) (lf 801717702841630732) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691175955) (lf 900805692213190684) (lf 972888583340376132) (lf 3691175955)) (node (lf 4362575931) (lf 837755298235498524) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 134153237332004) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 81367887282196) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 1116994973108994106) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512069) (lf 9150422830154240180278) (lf 13490512069) (lf 13490512069)) (node (lf 8255266891) (lf 1062957277017636932) (lf 8255266891) (lf 8255266891)) (node (lf 3440927) (lf 909820588183601188) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 134148203675684) (lf 1138821)) (node (lf 188431) (lf 1135012670153392192) (lf 188431) (lf 188431)) (node (lf 8560262138234951729288) (lf 9298276005921082507318) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980484331) (lf 1044950575089516626) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268844169) (lf 3244381) (lf 93462515351594) (lf 10268844169)) (node (lf 58827831894059) (lf 6862972500923845558288) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 1117024657037197396) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389332) (lf 972875385174114312) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805715081) (lf 819744752043212816) (lf 118761349333048) (lf 10805715081)) (node (lf 16376021140) (lf 8043618169236979400728) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675162) (lf 1004400583371014164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 7748398199865981878284) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 900827139535339566) (lf 972892981521170502) (lf 84122774184073)) (node (lf 11806208975238779568160) (lf 963856087936303132) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 990896932791222314) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 882786895388966932) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1062957271447273508) (lf 1409359877)) (node (lf 1826959) (lf 981897981551394894) (lf 1826959) (lf 1826959)) (node (lf 1810635) (lf 9298239979323086733370) (lf 1810635) (lf 1810635)) (node (lf 16175194343) (lf 1098999268176199772) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3211625) (lf 8707746001783609655338) (lf 11476787339)) (node (lf 4093943821) (lf 7379562399781945344016) (lf 4093943821) (lf 4093943821)) (node (lf 1761367) (lf 105012487553032) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8117450172732132589576) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 990899676335603772) (lf 12013723795)) (node (lf 1107989974220161190) (lf 927825091759816728) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 1062972117538930708) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 882782497342455820) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 1135014320159031342) (lf 1044953874899468370) (lf 3959660571)) (node (lf 11953940565910847266882) (lf 9297978763947629002798) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15503777959) (lf 108864469516344) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 8117459186528457113620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3293509) (lf 129756868476964) (lf 1105927)) (node (lf 10805780625) (lf 1080983768276009050) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 1116998268757901376) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 7305541231908302716936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154255887) (lf 3342709) (lf 1098976173398392882) (lf 3154255887)) (node (lf 16040452263) (lf 9298140877041540218896) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 1004423672310235144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122665) (lf 9003001974662858768392) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981046451145187332) (lf 1080971123154092056) (lf 127557845188668) (lf 10182981046451145187332)) (node (lf 94905178124558541550665770) (lf 7379481341585722294300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876579) (lf 122609103093796) (lf 876579) (lf 876579)) (node (lf 1056887) (lf 8560181039900245147660) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 900822190994817082) (lf 9003074085033454960744) (lf 1286173)) (node (lf 8486466157489772093634) (lf 927837186387722286) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 127558314950716) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277077) (lf 91263491948580) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 1044926379994873894) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 7600743184681767469072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16174932113) (lf 9150666034429723279432) (lf 16174932113) (lf 16174932113)) (node (lf 16577896691) (lf 118756382900232) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 3383707) (lf 14496006200) (lf 9346855575561)) (node (lf 11289920815357227327522) (lf 7600842268271616311320) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626206978123) (lf 1004410478438940684) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315284696) (lf 891789696731217932) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10268893319) (lf 89620667334684) (lf 972892981386952772) (lf 10268893319)) (node (lf 8389107771) (lf 9297996768450533867548) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 122606687027238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023647) (lf 990873288056274964) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 900825483422728227) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270279) (lf 864791189650931766) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 1004418178912763974) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 1044928579017981988) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 115454224334884) (lf 1138823)) (node (lf 1319063) (lf 109964249694280) (lf 1319063) (lf 1319063)) (node (lf 58829174300683) (lf 8855301948771138011194) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484325) (lf 1098993765584617535) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 3408225) (lf 882798990016872490) (lf 1138699)) (node (lf 129204361715851) (lf 8855220860888101011472) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995624981) (lf 9298276025712291807322) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 118756383064072) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1543675923) (lf 864780748316999696) (lf 120960775323704) (lf 1543675923)) (node (lf 31339772796951) (lf 7379562404179991855128) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241869909) (lf 882810540257738772) (lf 6241869909) (lf 6241869909)) (node (lf 16846250171) (lf 8707628891700623392780) (lf 16846250171) (lf 16846250171))) (node (node (lf 119307817394325) (lf 107214061338670) (lf 1062968272603676742) (lf 119307817394325)) (node (lf 17248559265) (lf 1134992876326518812) (lf 17248559265) (lf 17248559265)) (node (lf 7047274567) (lf 1062972119015325738) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 990873288056471572) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1044943972181000228) (lf 2483134469)) (node (lf 2214830097) (lf 1135020368882270286) (lf 2214830097) (lf 2214830097)) (node (lf 14832722061) (lf 7896107289032050409536) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 1099005865245966440) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 3244397) (lf 990910676686569514) (lf 1155085)) (node (lf 1433647) (lf 9150449830861283524624) (lf 1433647) (lf 1433647)) (node (lf 1540278906820018198) (lf 1004400582565707784) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712130791) (lf 8117459179931387346952) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 878301993096364056) (lf 118760543928380) (lf 14161436819)) (node (lf 35737953558553) (lf 1116976278525345816) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 105014769303588) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 990868890009960460) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127819) (lf 878307492667850806) (lf 9003002015344788996178) (lf 6107127819)) (node (lf 11953940565910645915652) (lf 9297996778346138517550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500755017) (lf 14967046200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227913) (lf 972892978165727252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 1098999263142838308) (lf 4764803079)) (node (lf 1335331) (lf 1135026965952036954) (lf 1335331) (lf 1335331)) (node (lf 1504245711217672206) (lf 9298140903429819285568) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16175177961) (lf 666607514057605128) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 3449251) (lf 972886383109128242) (lf 5301985295)) (node (lf 1581231) (lf 6420169582758764707864) (lf 1581231) (lf 1581231)) (node (lf 119311441666201) (lf 1098983321566609416) (lf 119311441666201) (lf 119311441666201)) (node (lf 13872496543863466164280) (lf 666609713080860684) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 1062970465587003452) (lf 86321931657349)) (node (lf 138001260109995) (lf 9297942725255005323292) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 14967046180) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 990910674673303564) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 102265520816186) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1080959575597416494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 1004411581708681284) (lf 16712081641) (lf 16712081641)) (node (lf 3424537) (lf 118758396182564) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 8707745999584586399782) (lf 13745036271621)) (node (lf 11745419399) (lf 9150269686876188377104) (lf 11745419399) (lf 11745419399)) (node (lf 131955221397648) (lf 981897974504915022) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 1098953083654012936) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 107214061027363) (lf 909834881834975288) (lf 1224988445433233416)) (node (lf 12550856883) (lf 9150368770466037219352) (lf 12550856883) (lf 12550856883)) (node (lf 67626072629275) (lf 118760074739724) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056315) (lf 990868890009763852) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 9002956971651933814852) (lf 14429642899)) (node (lf 68723839311901) (lf 8043645193033766928412) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1004413778718703654) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 7748380189865518874644) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 927847087293972544) (lf 121506572181645) (lf 121506572181645)) (node (lf 119310502125705) (lf 9298023804341949300790) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250187) (lf 1044957722384859206) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 882803388063301668) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ba91cd239201d486e1d283bb00823cbc058921aa473488c3d3d00f0f4e440c2cb9123246b0ae487b47a7a01e011c1d2826110d244942bc87a700963e4491b92148f4f403c02382610f4e21a489285790ac615840189235246f215c3da87fd04dd48d61d29215077e3e442508135222d48be12881a88f4f1e9c87b50718b2e403c02391028f4f1e9c80780472206165c45fc2b92245216e06781f303f208e2400c8d9117d1e9e3d3900f00d641c4131922e8f4f403c010805700da443c3d391030b2e448c40082af21351e9e3fe87b510ae1fdc3d3885b0b3e0e9c43491250af215842af83e3079e0ef425b84a1092a445a400c55d0ac601b4887859f00d641c43fb87a71002015c1318279057e0a92919c72d0d3921a62bc8599201e440c1d2804710d248cc3fe87b510ae0eea919d00f0b32440c0238261245f15e41374869a45e403c2cc9103008e09842ca91230af215842ad83e107c60fa48878e9f00da0f6c23291150bd221a4137522187c24882434c7fd0f6a215c80785992206011c1d2857910d23e441dd85992206164489085630ac2156c6de8dbf07c20f8c1f4910f1d3e01b41ed804b08d600c4004819d022e0272434c7fd0f6a215c3fb87a710d2403c2cc9103008e0e942c891210af215842ad9233222a0efc1dd84a907c20f8c1f4911f221e3a7c03683db08ae108c051844b1e5d48ce2cc9103246612a421b911ea467403c2cc9103008e0e942c891210af215842ad83bd07c20f8c1f4910f1d3e119403683da8f631ec4469869ca4631b340c28338a44348c488a80bb016a426c9108f2ea46348c491a923310ae1ed43fe884f0f4e21a41d285790ab6027c015801f07c6443c1ed84570846155c137900ea46b36f46df8041008a00ec7978f911d3e487e058921ea46748cc892922f8b2a48ba919c3a50af20efc90a84a709423e4488f9117246a48cc88752358056157c013849703a212542ad801f002e36f46df83db09a203ac11c81fb02ce067474f83e9246148ce1f19231a242163c917d00f2446448a913c86911c6213a911c2af0576426c0598f2ea4430ab4807521f803e005c05781112432027290dc3a5242a3e4401380171b7a36fc1db83bb094e010401d911f1e5e3a7c0ff80af02ce48660ce8197047148562c48045095a0efa909c4a5024a0552907c243043615243f588f7113948363fd87d791821f5a905c5070436225447687eca4071b94375877ea05b1b843f088a711c13ffe38a85169df302cc067485d881e178c404c6e90de21dfa401c3ad08120f0a1e0c2cf05490026098812f047100060008009088e002401d8039244102062d092270b96488c4004009807600e401a92028003035c04080d901ea03441e08001088e00223d5c5430c8a11b23a9c2b31fe91d467f782b32039002601d8039006e00cc00480031aa2353c7b8843b205a17a4211886b0f56200c42e922724363f648158269075e01dc2db91e7241607cc0fc80c9101100062238000800f1d443b18752800300ec01c90352426483401c803b087640b4907886b0f56200c43487a7119e112c81990350cd200dc7b8800700023be413c82772056153c2a9859d07f2178c368900b063a3ffc18690390e561a62906c039007640d4906921385163f62906c03b0072158c2b0855d087640b4907886b0f56200c01b8f711a9e3544019800700023be413b902b0636484c14980b3054e48340e381f9047247d4097807523f2061a909c03b007248467f582b32031483e0048003242148060bc81a4901347e411c47b98f72202277cc009000e00042d28279079a22f64038861913621821e0c0d70102036401d8039006a00cc00480030002480477a83ad242a3bac1e08f050b32487a1e0c039006a00ec77a83ad240215ec0048003241e156c21a844307823be477f85e908461cac434886b0f4e1eac45a88bd119e21749098611243616f477b921900ee12741ee8efb098a3bf290ad2010b42489c40088070f4e1ed445a886124364852916c8f7118548ae4718868a4531e9c42d5227800e00042d08278a44b216c911c8e31169202e471880aa443113481b520ba41600ec01c9018a4170acc905521f878610d41f78ef91dee17a4211859f079a485c435520f807200d401d8ef5075a00cc0048003086a3be42f4842310d61eac42e921b241e3bda90ec17b047120be3dc882e91071ec4441521b801200042cf83cc916f1eac45b52198b96154c34b481b8f62206a90bc7ab10b9485601d8039006a00cc77a8ef7075a0fbc1e192138af216642e58f050db23bc2908c5e90845483e1f783c2a41b00ec01c80332402482e06780b3088e3faa904c3ad0785480601d8039006a00cc9008ef51e020eb420283c2a40f1e14329520591ca200a901cef5088a3c0a438c7b510e1480677a85931e0147fe4718800a05b111c81651fd820a47ee45187cf91921f3a8fcc17f030600c28fbc18102fa00c28fac17702ea00c28f9c7150392145a8f8c0d7020547be41888f711d147b61c2839aa3d7031407d51e9a206126c88b51e787ba11bc1ef51e5843e089c10351e38ed21d9c1d783b108d947861108229040d477e253849b223947761f183e91d79476e3b58763038e0da272fc06f00e608e2723d1db1c8e00d401c8ede9c8f476c72f803f1c8d476e01b803d008639228ecc24f0731) (ReplayFast.packedGroup 6 0x20c2410c8f7104122ce46088d29133230444c483b918220ea415c8c110551c3e46c870e912f236444b486d91b221b23e3c8d90f8d20a647288289157238c45547a591c61e9243fc8e310fd1d8647d8760916323e43b048af91ea1d82387c8e70e1d15664578558915b22b42ac48ab915615623fac8b30ab11fce458855884371fcc10d47f18fe2086a3f7c7f504351fae3f7821a8f6f1fac10d40138f6e004a3d9c7b300251ebe3d780128f5b1eb400947a98f52004a3d2c7a500250d561c3835486b30e1c1ac435b870e0d6a210c3a9084110961d48424891b0eac24652f984d64be2986c24f25d14b3e1c792ce87870eb41e14fff8a7e3ffa946c38d251949c62a09270a56709ac9595293871e4a4a941c0cb25054aa61d992a88a9709342a552238f2a488a92ec68724b948561d29214a1370e1c84d47b5874e1ed2401c593100547ce29c91f285bb0e4c16e446d8a8611b2150c26b05410a9613582a4854709ac15145138a7e144a219c3b108650cde1c8833686770e4419d433d87220cf2248c3b309210db61c7836c86cf0e3c1b34365871e0d92143c269050d0a9e13582a689330ecc24c44938766124a1eec3af07b9136e2a084da89b3150426c44d78a82135a19ac39106690ce61c88338861709b418542a984d60aa21efc3af07bd0f6e1d783da87af0ebc1eb43d9875e0f6224bc3b3092d134e2a084d289ab150426a43a1871a0e8228dc53f0a35145e29f85168a2b14fc28a45198a7e1462978c3af25e14aee26f92baa5430ecc950527d84d649f2918c39124614c2e0c9930991421f7e46f87de8fdb1fb410d53078a564b5a982c04507794c0e93583bca6032094448c8a71121208e46f8822a5ff1a6c97ec3bd11ab215c46a52fb82464a6297cc2d1016e0a9297bc66711a94bd62da85ad0de9186630986190aed4bce0358077082d4bc603b85b707bd4bbe13687170e220c2a976c0ed01d200c21dec3a507794bae1c886c302f20ce2974c7950a914b9e3ca852d02924b0c92592e0a5c70dc4971507ba0f612942508faca0f73efc25691769eff1c5429c874c892b0ecc24a4f7d9efa3dfc256907a9efb12942508f7ca5cb0dec971c52d25ad4aee0bd92baa5c309041b892df836e07aa96ec4a522f1222e3c692d50902224c44a88f711da22744458549041e130296dc78d0a5a4b0c12188a903d61fa642687e8a5b307ac15e81e8a5af093c95a52d583821c34969c4810a094b4612b81a4a59f1c5c1b3523f818a48fc0f4528fa51e40bc7b8849f20650f0e02683c2a59b150427252cb8c6e18d42bb52c9872205e419a52c78f1a152436d92c59142237646f88dca587090c2968548a5830b3c15152bf9f9e463425191bea57b1d943b68748a5330e94022815324d60ef224ac68709292dd694c8b8306de2dd295dc5410d920f4426c52b99a72388c2518df2a2a73e948a984a32279125609f8494a56f2ca41b78b1aa56b1e542a4923723d94ace1d886030aed4ac60278ef886d30e3c1b452af843a089c0d252ad844a08cc0d252aba53609441138204a55304d424b52a7a092126c81852a58a8213a2951c30b00620a6c0e7836aa54314fc2a08490a53f16d42d8877e85f3099c17c529d89463ad294dc25103494a661ba837b18414a5e5ce8c3106e2315a94ac3b3026a1252949c71706d14a46766849f1d8d4a3e9478f7309363dda947c4a90946412a45fc799117d4a363cd83a0a5170ecc24a52898b3e017c2e5808b250f22ec3e0c89b0f8148b61c6825907412036916880ca50b035c165528384a614ec93f436b871e0daa940c38f0e2e0daa93fc1c7040d49f630180bb054d49ee2bf85caa4f3190c31f857687730e941dc519da33a460c1f39166a4ef479c20b519d87d20f948ce527587d215fc1de52738eda1d8c37d527182f6135a937c04124db16141df48579136215a3ecc21d044e06b2333c89b0fb1196e333865b0efd1ef61d281e1242a1ef4935c8590fb720fc3ed4ed79d923b5c2508eb6a4d315942b38722a4cf1e6c3a752658c560e2c06b82c8918b23ac47688c487371e1c1c2824f06fa0e6a931c62b0c1a19421ccc7890731152e3c8854aa4c3490c3cb877ea4bf0ebc2a1854107bd205e4718816835f06bc2c58587232506be81b8583207106ae0d5821f035d497609f849886530e24194525b80760eec04392598af22142911c3852445495e01d83baa4ab0ebc03880f107bd494e2a091f90062070c11c52519082493e47b880ca49b152c0f4924b913e1f9647687e4a4930964923c17b035949163c8862908c6194c9168874a4871c4c3888576a48317ec323523f842a040291ec7150a721d3a91dc1b90a0d48e63158652a46f2124452c8a71149488e127839ca443013c0048030a43705e412c81aca1371c340e08358a0e30e3c38f88bf8c6a1dfa105c53f071e1c843bf42098412087410547bd895a048c0aa426f8b0209ba3dac5a500ca0f3a3d3c0890dfb1fe42bcc8e50f790f0687b83c12242403c2c788be878316ec3d38291201e15e42cb91230ac6157415792230782426a2bcc7a71d3e440c1f4900f04c241c43da9115075215e491b83ba8df31bf43b286f8a0e300e480747b58f6a10d4881486984c209ba3dac869076a16ec21c859a8f4f48e4891857910d244943d385972206488490d88570f6a1ff4807826120e2)) (q (ReplayFast.packedGroup 6 0xdaa217c1c9085e14629eac08327a9513e3c8860d0e0a148439c544d84aa4a32a25c27d05b951260e2934f81d64d3aa06c1732819511e2f18290a88b0d6ca2191eca66f093c14a836f0e1a070499b835b288720cc4215441816650f2a1fd3f3077550f62fc82a4a4a34944164543b849e4cda9cac535272950e60e39292a86f06841485435a816074c9b3836aa86708a497c836aa7ff06dc386852306b64ffc0f653cd915e4f32a18c0d9047e23ee47d942fa3f604023f8c7f1020150b61269381a702040aa15c049019d496e0b6925b0a9950a602e827aa84f020c0ca5425848623eaa11c7050e715086025809ca83f05f419a531981ae4c64472541d88c2506e43c88a2a83314ac1249412a82f061426c541582f613629a2c52b2689504e2a492a3a5461cda960c787258150461d983b10a29503e10b8102a81b1aec194540b886250260e88518a80f1e1411f860d2733031491d4877a73221daa02c7ef10f9500e03d8102a8034d940f653ff8fce20da3f5c7df0fd54d163069344a7fb01742d0924ca7f7013c06753f9837214129fbc2290a314fd645b88aca767118c230859f276610929f9c5cb27e322dc42841b383661e929dec38f27794fbe025925700614fb69518548a7d71f7c422839ca6a31c549a85367854a0a843019366a7d3223445053e78e2e4f96149836aa7c705240f44895912a227a9f0d1ed03da1f9c42453df81b204029eed38707794f6e444889d0a994f6626d84d302f613ba3d7c81b0f5d4e9e0db93a6901b203432853d78386071401853a786f24e9a9eac16b03294f4e0e48206a7a319ec94a53cf84720cbc16e47f18f9e1fc29e6c8c30ca14e2e9c58102a797071c94053c9849a15329e3d38102014f162a693b78c56035c44e88a3249e1f3c4639265276e04029e1c7650eda1d3a9e0c6c50efd4efe3198460a77b1c6c1b486818d021dfa9ddc63305914ee612a927ea76f0ad432853b58b9622dc3fc53b390e21fca9d8c71f06d54ebe06b862b24754d661bf9358a62f4c5c08053ad81ae04029d5c7870a914ea60db93a78e0e0d6a9d2c5f905454e8e2cc9208a43b150490e53a18f124e7e8f687391182210a433c86711454e760af815900614e6e14a835aa733223426153978106040a9cac715272707249a85321a64219429c8c24d01064e3e2a6930903294e363159368a6ff03149bf53698f264da27ffc2291ffd4e2e3ef87cca71321a49c3c7ff10b14e160419383820a4e068fd854ca6ff035c14a810124ca4df692787caa6f708bc0d25379a3ee0cea9bbc0df08c54dd62979334a56b090429792b4a6e71c8428d5335848603142a59335114608543e78100a6e30f1c35d817309854dbe0bc8338a66718a4999536d81b2118c1f38652a6d7035c9a0d1ed268204029b4d349264619429b3c1d30a311fb63f287eca6cb1fa4479536383821c341ad53619e320aec86140fb81a203ea184c30906694d7e0bc833aa6bb0a941b6535ba68247b29acc78923d94d5e0e48518a6ab18a423053538b6e0f72283c7050a0d4d462148518a66b090c99a534f885a02f29a2c785268a152a98fc70711ca18ac14a88c3249e20c498f82c8a69b10a49a5c1d30e42146232ac14903d5193e32a87590c9d4d261209346a68b227c45188c1118e4d129a3c79323d94d1639c875d0ca14d0e14a82c8a6831f44424533f849e4cf63ca91ed2677212499cc8a50a994cde3ca91eca66b152c92581eca667036423053318f9e040a997c7910c524c84329532d918e194a995c1b703d94ca60f69327a4961522992c629078e118a991c84b11994c8698d854ca63f08541ad52d383721c14969531d8a924c6e45288caa6331f4c081531790ea1f2a98ac63305954c4e3e98652a623220c42a530f8e0a141297fc22f03594b062a487392547230444f52898a964a168fd8102a4eb0eec936c8570fe5498e457889ca4b71edc44e525780ce01a411c524d8f661fca8fed1fd0a9548fe10d88b0a477040432887d38fa623328f5c58925fd479e382923aa3b3036408148fb8f0e14bc2a448f984da4a8a47bc23f247d216e027885a91171adc44548f587ce4a22476c243249923ae1d2925a91cf1e342a448e58f0a498a471c23f23d5237e01d9274917f1c4c45f48d984d24b02469c38b25090e661c2839891930e9493648a7874a495a3dec0450f7909be130826e873b0e141ce42c987160b2214cc2650531109e1d484269137092c8f843cf874e0f3a195c389065509ee131827a84f3098c13c427784c609da165c38b05950b161c582c488470ea4211432d87120cb21abc38706ad0b361c582cc858f0e2c16342fd84ce0bf217dc26705f50bde13382f690f70e148ec4397870a0e5a426c3af23cd0eee1d283ba876f0e941db43bf874a0efa245c3ab09150f361d383cc8fdf21343f7484b909a212a41cc84d1071205642688148fc721343f147d3909a1f4a10dc8a704351f9e45387e6907f229c43d47d1914e1f423f0c8a70fc1004e41f80128fff20fc3ff47c9907e1f223e1c83f0f85207e41f881e8f67226c3d9488591362212463c8c9118d21e6464887890cf2324433481191922042443c8df110d223646f888c90cb237c43248c191da23aa44ac8ed112920ce4768832915f23dc45747b791ee1eda449c8f71125222647b888890eb23dc43a483191ee) (q (ReplayFast.packedGroup 6 0x3654a858d969bab0aac1478dd495df0d041a28aee9c070a3c71f4db7871e0e4ca7c4d3b809e34ec710849b1c5e542c71b4d3b809e12842538e0f2a16384a693d5130cda0c346bc8d271a5a34ec25084a70d323734709872d08a6386a69dcd2d1c42126c2258e369a5b011c9c44d278da2011ca89855f0ace21a43fe88571a760eec66fc3e1198319a42f147cd80ba022a304cd7905e632f413185a11b3a0e940238d27061a544c336826f0fee1ff43fd87f923fe22ac42b88b3116e34b43048cc100ba0fa413d87cd04f1182630483ba9983334466f8cc109421a6a696ccfb1a1634b4677460987c616eca6b8e030c121b6471394df1b6d182665e85a10b8e0efc34c84a10c12386a701ce031c5e537e036950e9a5b128436c869a9a4f36746bc94df1a4e338ca8a849b089634b2a99c27100f60a42a96d4f111bd545602394c584de53143fe54df9b3a011c13787fd10ae4854023826f0ffa215c33383a51af20e3c1c894df19f6342c09284a30cfa237c1de8153061632c41f0818929d700640109494a9bf011c13787fd10ae35e4a6f83bf0952112c70954df8ffa215c6fec4a3077d367667a8d892a2d36661c783930bf253e269dccbd04e20a423e6c7f9116e1ff43e080890116172c06b824502d60d0c35c81010652208c3e64ccb814613cc2124cbd997a545469d951d1996366415682bb088a36726cccd3b2a3a545467682af088a3422665c447197b34ec6658d9929d634eca8e9515055a32f26ccd515199634eca8e8e3b1b321604a998dfc9c7733d41568d90999734ec1448e3b2a5a34eca8a8d990b02537c66583bb2a6721643ff8e3b2a2a09bc6cc552d9a765474a8a8d91055e11346f754eb851232c271dcd3b0512545401c803f008e331c2238cb09b3353aca968d99089a38ea6ccd51529d634ec1578d98aa5b53ac682951529d634ec1568d99aa3a36626fed515007237f41dd55159a760a24a8a9533196e00d46735515aa2a54cca96953aaa6754dca99953b888e353aa9cc403241154dea9b8ce71ad654e415a8d3eaa73547469d5537aa6611146a75535802a4822a99d4eb1aca15fc69d94df0512332c1dd8851116e21643e1884f2452354c65b805f0b3e5294a8183cf0da2062425b84e91ab937f6a758d3b29be0fa41f28dfcaa6319ec945552f90d24e1e9c383baaa5b011c01d8cb6aa572fcc1a18c44aa5315b415455278dde178aa92c3e52a05548e01d83bd24b20222a90c65f0bc5547e01d885910a21f0c45b808b068649ea665c3e307d2332aa8ec38f07220e4ca6cc2a329b20a82a8dc3e924f5546618c95130621545e6c882ab1b8d54561448d3aaa270e3c1c8951182660c2aa87c1112a1b012c0d084110139542e0d081ff02cd542625184ad095235646b78d610cf6541e2ca87470d5d4bee25692faaa0b1b44a7fc04729fe21a2a81c05f0115330666f86d919815406021818d28f953fe3fc88b729494f769ee8868a9fb00eca7b8868a9f7017c0c6808aa9f302cc1544cbd851232f2a7bc3e70ffa215c45354f58c920bc2a79c38f0726180c05d82a8a9e321643ff826ea9df224445854ed807209ba9fad3f50b9553ae1458d3aa9d317c42115339a67220929dac581276a09baa73c37125ad539606f821aa9c7485c3d454e194de0d0453954b1824652c2a6fc391072653762db8077050d389e6de8e2f0db2389aa6dc043031a52c2a6cc565003e0a1aa6bc393071a199408a82f0a9ab011c2c69389a7120efaa69c7ff10d1534636884eea99f058427754cd898a532e03683dca99302b42f88424a98f131427354c590ae0efaa61c599080e0f0aa60c7fb11661a62a5fc39107260e34a5ecbad06862bcaa5dc67b0d5d35e61c783911ae704fc343830a9a7734ec6bc480380a6200a69dcd3b05720aac6b94bfb98c20d0c5fd54b987260e34a5bc66905e136261c78393296535ce6c48d73296b0e3c1c993a4903b19c409194b505f2207440b8667119e054c1a2869aa96b0d0419f92f782a64bdc34d548fa91e21a2a59c0b3054152c60a9920d04dd52be1f3859f00be0f3aa56c599078552ae02181532953483443454a7a9320a42a52c3e30b3e49eaa51c393071a0bc2a50c4c52529527e26283fd293b16ac1ee549b851e1beaa4cc599292f102c1e1549582320272a49c04b0b32102c904548f8d3622cc3fd440d881a523aa48c6710d35523e2c983c2a91b19ec954548ba3f64f22a44c3870e0e22ba9a0c24b2681521e127824d15711a063428680a90b1c1c39c54838d6e1b6aa40c5c50c9d51fe3ea8152a83b16eca018416a77f037c9df488f849a0364a0e854c9113032c43cc253040d1d6606c888f111221e444e84630eb24f22a3ec08b0dfa21a2a3dc05d0076022c92c83b8a8f309240c987df11421532a09c787282551de07080e3006151d60db870706b151ce3c385210a9151c63ca93c8a7bf09349ef432b8d7605cc19553a987020a549d4546f8a5e07b2a36c16d0d6e1302a35c2f30d120c5aa34d1f700620c0419c54678c521942910c0b304d64882994c2430372148c99453ff84864ffaa2cc34328b151961a1816b0d720caa773c1e303ca3b9aa31c60d0e7951860c284daa8bf1484576545d8e0a4b02a2dc6b70db951660b5938ea8af04f409c8238a71f1e34124938ea8ab071c1005453871e071c11c5451838e) (ReplayFast.packedGroup 6 0x28c0a687d50fae1e9442a805f242a336ca4b8dec966f112c58b47c7aa12386206ecb1701ba14ec5a48d332aaa38f428e8543086e112c2218e0b1a0e37b42f4803d014616143e383bf15ca2cdc42c885303be1f244008611266a18a4aa440dd969234cc58b8b410f8e110c6f640db81b603743d24b49948214fca848e19193a2d242408b40993b32743548c8d8ed215043bb86f5191955562248b16aa8714fcaa155538a8214fca854b178ed21ddc58b86f51939554619c833b06064eee1428576962f38cc29f8b1727762b9e57385230a5e2d229ddc5412775550e59d852315c92c5e71987710ed21504112822d1bae0e84102830d06d22c5c9ddc6a919192c5e29f93bb164a2c5c1b98b48a777148428f8b40993b1504646c4e91c512e8606f93ba9687187423f4a41948232347198b431c661dc43b49543193a2e84aa7c44d0e9d2e862a08e330a3e14fc2968ba1044a08b40b082029687150429f851f1685553615b8dd6991b112c2248c8caa971aa429e4b9787fe53ca520cb97148237b42218b978a7e150464587710ed208941168e332a86148c64e8b972a8a382c2798e192542542433d8203089a1d22aa2c43b08723236aa28d0694832904628c4371c15290628e853f0a82322c2a18c7d148210746288c8d0c5211242258e3d1a0e49bc02088590f9254f4aa4c791018e551e121953b0a9131462a0851d0892112c71e8d07057a4b5c1758c50aa8b54dc71e55438a8214fc290852b191532762a0853f191e147c64e5541808e359a935d26b029d494606f863324a154fe092866f24991f1e25684a31c82545c70c47bf8f8e1efaa9ec7910a9654ee98d8652aa6f0aec6b3532da65a211aa90c8b3117154262a0853f2a2953e6a8494f91a0d545e33d92a0aa2b04d4249550b87664972a7cd4f90afe0eec42c87ff10d233a267cccf925e233aaa84c04719d153e62a0854307c20fa41f18cb319f253ce03683d8a9bf2e7ca6bc5211731534e39081d306d54e7e3c48705273d4d4e03b9352a8bf14ac34988e7258a1b72573d45f15cd52fe3ce86faa953045c23f54618afe11fc32483b727c34fc42e4538980ca09e2988c2ad1d2948ce2aa848c9c7f16ac1ed4e3783be484a717c7150a25206e167943c900b201440d82fa9c4f13bc70b879d0efd38860e4851a9c2f13bc36084e69c27168402e82789c1f028c6f54e038b3e0f9c02f83cc9bd717a42114dd587ce467a6e6c7170e95371e2d094289b83167c1f385ca9b6f1f6c0a94d998d9a51826cbc03f007239526bcd311077d2fc65f88cf29acb48143fc4d618b1a34c26a3c58b0ce221a417c8d35902e1fda68dc7b71081343e23882f099eb09049f04ceda9520552671c12d0cea12325fec609061d2fc615582b919da52d46844bed84961e549c2481f87d2022a3fac2fb103e1fd211ac6091a9e08d46a3476b99ea055211acce717da08d46a18cbd063a0e3c1c8838d1a96362469f834f17d60df45f84235846a350c65e831d071e0e441c68d4b061e0c443b586a91ab22fbc5fe849b06e235840ff8b688ed7352c6a1838f07220c3c18886a917de1dac1a78d991a7d08d611a8ce299bf1574668c56d0d5d1dae6b587730ed608ac09a867b092e112c6b0851929e634fc3a7838f0722352c398834f17e108d63688d431a3608d4a848d0e846b350c1888cbd063a08d46ac849b19a108d62ca804f1b3234fc65e827104621dcc1c7823504560e441d981350cf6125c35787470a32352c05a834f1aba2c0c4dc94a1034201e40184bed9a8632f418e8ce719be16145f68d6a9a37366469f8cbd063a0e3c1c8838d03120d14a5f829517d52fb66cc8d3f17da0d3c6a54bed871e0e445f64cdf9a8632f418e838f07220e3466f8d1b17ee2fb41a28c0f06221aa46a583731821346e6878cbd063a0e3c1c8838d17ee2c245f681611a960dc45b24cdf9a86339c0918045022a337c0a98cf58fae21541df4cdf808a32f418e8ce7031a32dc0248cdf197a015c0368d530b4a0a3c6b283e3077a09ec677c7b910b1337e66f84111ab918263048ce729ae338e6a58d891a7e0acc6b54cdf8312063404e8cb699b31e943ea4cd188a63582663c3f90bc532c60c683e925311826304858d0b0e33d46f78d992a2d18266638cdf0c1232c46688cef19b2011c6714cd99af2385c2518125008e0e3c1c88e3f0cfa0c2c6e08019004221a43fe866710ae054c1de8189031a0f8404e8cd899df33bc0238ce3008e35e468d93889a63011c4344d1b8946383c3778e2099df35e469684a3095212b47108e130b2219f435787471b9a0ae470d4ce390d21ff442b921499a334c468d8d97057234d2658ccdf196204546714cb1997a33bc07a8cc7008e18246bc88690ffa1f040428cb11a5a128c0878cd09a0b0d0c1a28bf6996332f402380f510d21ff43e080851a0a0a3c6584cef822a33ba6d9c5ab1981347e2c79520998f337c3048deb19ea347ca5c80f5008632f46d988690ffa1f04042810f198d021602e818d0109365e1c9838d0cc20bc26c8c1d7019d34ee252866f2465337e30495130ada337c67a8dc71b6e0aac6c84cdf808e337c693d4d311ad337e02395130abe19b42b3830d1af2349c6828cfb1a16128434d88690da21ff442b8cdf0779349ea89856d0cda04cc1868d79009e349c69d8db71c061a746ea8d8f0e5e)))) (q (q (ReplayFast.packedGroup 6 0x35ec9788dde814b17b42f788b1114a0f8427980a3091a00342a681dd01f202940634a459be654246f1849d09e61da43bb86f514611efe3df8de4946314fc64944f989f213dc91f47bf81520fbc030857f00821efc1df88590ffe09bc6af489999aa217e02f859f07c615fc2a1946101ea548a3eec5410a86360c9788df88f7f129c71846738a82150c6c692f11c0912e608c847e83171da43bb840301bb1bd496640a980c20374054818b07df358c15b8dd28317062c1f7849b097112ee2a081a10822139a25ccd51090f0adc6e443efaa2e121a0c5c18b2a2e0fbc27984879ab60adc6e7445b8bf218821f7c0bf08aa16540c580a32a2e116c6f1857f00820efc42788552456226421285e507de14cc39280a688b702fc112822d0a7e116c1038dc903ca2e6222dc53f017e062c112822d0afe01041df884f2456332c1f7820717310fbe0c585ed0a7e02fc22a860703ae07742978b490c3a32441e5c791264106fe98d86508317372c15b8d56815301842cc805324120f842228403080e0fbc23d84791c12545c1d480a31c4a38440df8e2d19aa37e42f4803500be167c66580a910e6217c1e784850316004a054c86d015106fe05185410a7e150c2798c7f148a322c5668c91049a036431487911bf20ea425c8cad1c5a15342bd85e9113a21d445786732765062e1308d5e81bb545c05f8225045a14fc6978d25040634a4279818b01ba2e620c5cd2f03ca347206ec49b1a4234ac06dc599292e4ab46c340ab89e6338a054c5e919960aec6ad40a78cca1882052c7bf0111018671480611c6e37b2030cdd71ace018415c8e3c80c3359c25d95171c32018424d8e3308a655346834061814a550403040a58b1a359a030c4bb2a2e38640308125025a34cc1868daa80c338a49228e41077a213ca9b8dff09761504a8b8e19075614fc2a1806118fe291464580db07961e9405280a901563232052c53f0a82322c06e8249195e496c3c884791921027e3f788a90a8d01867149245077a213ca9b8dff0976545c70c8061014e03747208249097615040c484e91b86545c70c8caf013e13cc22d85470822227466d818b0f6d027e06e824910fe48a425d95171c320eac6578e0b162e366c13280db013e122c2a983cf014a19cc031920a814b12ec2a085210d52323a04fc3ab090e027a030ce291c8203746e180611a6606342088cda80c312eca8b8e190a86150463e80dd02da38a4a9b8dff049232bc0a080a500c2017c0c887dd0f6e029e27a8c511c6502960a080dd0a86150463e816d146249141de884f049212eca8b8e19075632bc3d281bf2a9206443ee87b7014e0294646cc8d1c1555262a1854118fa03741249245195e548c069925b0f221e5464082eb1891551603285a5079954de1fb8e40813f14fc2a183cb07921e94455809f083a17942198e0a9c8303740c485411c81491606e81890a820f84720c4e71c5138de06e81891b0f150420184e698a313f46284c8d962e366a59bc2490f1a1524464d2c50dc112ee06e818919190376aa28e0b097617a406e8ded166e38cc71b8e1909e6126c0018d871c8219bc246800f000a109491388c89b0f38dc70c8b371c66551470584f301ba37b424d84bb0006338c6d58d87061a34ca001c5e91102220c4368855084a000c4644d8781ba37b459b8e331c6e386424d84bb008a04946c34e37966e38cc25d80dd1bda150429f83b324ba36aca848d33008a12a40918d87993a232259bc44b1a0e54dc25d40dd8886037470c8b371c8212ec30395451c161dc43b4853f1c661d2424e84f3034f1cac64a40ddaa1203741198541044a14fc24992a10032157c90484070806069a59bc59901ba38a4a4b92ad148316643e3c0532a711ec63d88854897712ec683844d1c7912ee71e95451c16037411985410eee14fc2a184bb089238cc2228ded0082545c70c84f30f7a126c6998e290342370c66d87c707ca37fc9788d8706760c34605831d1b551f1ea8b8e190772213c43f830d19c636aa3dec0bf044a08b429f814103c2080c279849f173112ee71e8e41097638cc3de95091c3219bc06e853f089e37b4020858909420efc42a88b30d3a1c9459b47bd9c8234cc01e87c71c3229043eb8855242a1ef2520c03d1c6e375a3e3c7c70a8214fc249811d089e054c6f687d710aa48523e3c4ad0f7b113c6f644bb9c7a12ec02084451bd912ee72087bd088a1f1c7208ded094e16241df884f10fe48acaa28e0b014619bc2798ccb084212342f7812b2a8a382c2798e411bda129c5208caf0ed215043bb84bb1c5236de37a84e4897714fc23c847b19222b343c8824d01b212ec92247bd9a661ef46f685971b6d1ef625581e10f7a48546d588592aa61f6c70c8125029d36de06e8233044a06a4a4b92ac993b36dc42c4b498a7e2e7c2918c94966f058429e4b178a7e150c05d8603086512ee25d84b908b6116491f494d803e033a06ece290a82139c4a68e0b01ba0fdc6ff494d886e2c5a06eca4101ba38645a48ded166e341c2a08e2909ce0f8458b894d089238f24a6c0a300820eac2c285e90776213c42b922b1c1e10941e48481090e25343f94b4988862c5a06ec0dd166e341a06ec53f254215b42a185410926009c2198e0b0752159c010925f1bfe5424699867b1c8212546d58267023a157c58b80dd0e4a14f40eb8e29007a) (q (ReplayFast.packedGroup 6 0xf842e7834b011a54043c983710482035468d91ec99f316842cf8cdb851235f2655c3ef0eee167c3b485bb03124ab45cb8da50136069ca5892cd0dea545ca4c8df7094631f2211c2330eee0ce42d0859f0a9e16742dd814100c6069c6478ca503120684656803910d21ff43e08caf1afa108c66d83e91955336e2a1808b011a015c07a8287199b0b8c23f44238b42167c2ce85bb0282069c0c481a1195a00e46578d7d00c6323c1f0808b00ae0a1c1678d93055e11342114caf8a82150c1eb925f07c2015c0454cad8a82150c66692f1197532962d0859f0b7605040d38063191e150465284e71952011c01c8c7d07e2524c6664ca987c2153c43487fd10ae32a4655c44718f932a62a783ba994b16ec3b485410eee328e37a84e8992715042a18db925e235da647c5410a8633e2633c04727b9069e2a08543034d291605982a4946315042a194f29123126c6f24883a5e20a42431c7c310c517ae01c805d28f902960318ce5014a113469b40a580c63394448806100c633942f580a5146117ae68882610bd6291469c888300c20fbc2c083a90fe6215c6338d21191b011c1dd4c6780c6111c6724a459a22018c6728061146229142c08047270e09ba5c8c0472a5d29160528a450b32348258bc53f0a8602d421945eb8bd217ac6928b171a2929161f080a51a4201449044a31888e3482448c43b1a49220e2a0853f0cde19c43f1cd292a16345a3e4d5210b8d1efe1f18de48daf09348fe46d383424a922f6c063089a53e42228cf68aaf04b433a87f48aab0bb4310406380c610e42ab855500c62c5c15a8d408b934fc493d45578aaa35b2211c5410a8616842cf8422814b02941f18d228aab018c58b855505760ab46cf45558872018a27cc3e9114d13d60eb853c884738049788d8a80c7018c2118ddb056e35b2244c3e92a3d108e15d82bd1a99018e2248062879b17e415341a78b42167c0b7cd3d25e2355207cc24f0f2a0e7491b930c81531e9424488aa814b15042a183e107d20f640368cb480c702fc0308541044a08b42a180a9014a34bc6928ca3040634e41d480a30afa069c6908041094e0efc427885910a247fc91587c30f9222dc69583ef00c610942ab85ed0bde0f3469192f1172e344c65a805d07d203e43d2927b011609ec0b786d30db21b5c3f18192879b34e46978d21017e0894116820300c634e46978d21094e0f8c05f8225045a080c29f8b9918d611ec0628acc80c70fbc253857d00820efc42a88b3109e48a41d48ca30a8214fc27984f71a520ecc92e8d1704ce19c4a4886d30dae22ac2f6841b1162224421184bd09820f8c03183cc884715042a1852317210fbe2a085430b42167c68992f11a45076e0ed8c92834f34e403081a71a55077651881db8a462e720d3c57d034e34a4337849d08060774691859f03b507762a0854307ae16740edc011088a17a469b41a78a8214fc95084930abe062e00c953881ef1da43bb80dc814b0fbc05480a501ee54240c58e310ee21da429f8e11093a13cc2228749034e38b207bc18b1c1102961f780a900c21efca848883074a15fc02080a501ee381c706849b0cde0efc42781db115609846ab41db8a82150c2d0859f1afe4bc46fa40f7808201842bf83a52a1215042a180a309ea32ac71181dd094e0fa446f80f7109e2164428922923fe48ac3e187c9116e109421180f909ee076c6fb92f11b02168402e8dc704f251ec2e585c90d7218ac0b586d709f1076e2cf805f08b2076a27ac0410936332c91383be83bb01842bf95090a82388c66984a703422e5c1df8df710a222dc20884ed024f1b44a5240a587de02a43df8883008201842bf95090aa202947038e23014617a42f685ef094e38741df88551166049c66995091c4615545224127808215fc25383bf10a222dc42c87c3109e48a4a848cab0a860fa409380f50cca11fc1fb8df700be076e1e785cb01161b4c36b94ef28d9049e25380f7008215fc1df88590f9203e41f48851116e32ac06381db2a36548c36986d700b648fa07bc3e90afe016407b40a58aaa0fbc05487bf11060104030857f09360efc4278859245221fc3e480a5195238346468ccf07d213d4246800f001a049c0958c670c5a03e40ee80f781ee548a0eed40508c103e602081dd01f2031a633c53f0a86380c6528c6689eb0fa465480410afe126c1df8851116e213c8ff92290aa215042a1870b09ea323c7018df525e235fc02e8dc704f251ec2e595230b921ae4315816b0dae03dc07c923e991f32a46474ca587ee37d2647c62d0e1601042bf849b077e215445985550a421a5c36986d7115e22c444e8c8f04221532646c0a9014a38341f787bf110601842aa8c8c991f20fc23047e38fc61d825cbc5410a862e5a646c0410afe126c1df885511662912052c3ef0152220c02080610afe126c1df80a51ae221643ff804104dd029605483ef1106126c0208061014a15fca624c8b81b250b2052c55501520fbc3df888309360104030857f077e215445980a5148b1a6c0d085410da2104427640a581520fbc441849b00c213cc29f80a519720fa463540a581520fbc441849b008201842bf83bf109e21fc42888b70aa20f842e580610dae1b4c2aa8ca5014a32e2441c0611bc237cc52286d91b69004627983a9199621bc43888830fe600442464c7d8a82150c2d0859f18a3) (ReplayFast.packedGroup 6 0x36e07b83c50b76037425d818b00c60294a8480db0ce60a2420b46739a0238443df81530a86112c712889110be51840888cd48317062c14480da831712ec06e80f7078a16ec20b818b01ba226407b44bb81ba3792093c1252955037609380dd1aa212ec243c48719ed17960218cec8977037409384bb089a37c225dc0dd024e354415c8dc8824f214c2cc85bb0f8e029206ec12701ba03dc2bf85bb0bca018c25d8ce929fa19ca2f2c0f707c615fc0c58045024a0ef442c87db0ffe21a46a685e519d112ee2dd84bb014919ce07b83e30afe16ec6598cb900c600f40c593dc8bcb077c0aa441f8c52223a093c0dd2a2e33f42dd8063007a03dc1f1857f03160ef442c87ff007a107a06ec0f707c615fca8b80dd024e062c02283bd10b21ffc20fc8691ab5049e2bf85410b760294a848d5b008e21a4a7f94f70da2334c0d084e881bb037407b83e30afe107c0c58045024a0ef442c87db0ffe05544348d6d08a6049a20fc3e30afe15042dd80a50bda35b4023886929fe1ff436887c109d206240d0950319b9049e6b181e31a99037607b83e30afe054c2a185bb01ba049c0528045077a21643e187ff10d2352408a9461082253ec65c41a781660b3c150412787c615fc6338127007612ec65c412787c615fc0a983bd10b221443e188b70b961b4495284bb0312540c65c40dd81ee16ec0c5849b014a037429f803b008e32e46b186d303fe552a06ec3e30afe0e9c0a980dd024e48a40d388ab04c2099c1868d44834f0f8c2bf8153090619d41e7805f061a32fc6a295050da5049e42783ba81bb15fc2f285e9162e355ca7f88690da253dc3698cce81b703dc1d381530b76036c03180a519d634f4a8482610b02360406e8127061a35d433a841f1af6069c2f688691b161fdc33988aa883f16ec06d8d83014a018c67595091b020374a5381279b1a128424e8d7b08a2361206ec0dd1a7a160407b81271af60f8c0d393dc824f16eca538d8281bb360c2dd8d3d0b0203dc6c68d770db253fc6bd80dd0521036e0c580f701b635ec1f181a70afe0ef442888b7083e360c94c8189024e4a9263ec4f32466332a06dc1411b06036c6c187690a821ddc2dd84031b6d108e2a0853f2542124c2af80192411107e2a0853f024a048c6c0950b1ae9069e0238d3c8317107ca8b8c7d031603dc64981a71bc6127c6f484231bc9069ea8b80430b02128c0d38e109927107ca8b8c7d0b0203dc2a08ca309463844a7f86d11925328e63e80430b02062c6f28869194a1b446514ca58ff222dc2c081530a86172c2e383e10c9212e2651c541192713a4647c09b09c9107e0c581410a8214fc20f8df3094a378c1d9925d0629107e63e80430b02062c0a080f702a6150429f8543095a4ae4718849325420474013866d0ada10cc70694ff0da213a4272841f0136338220fc58104c20e9c02f88690fee48a43d288ab083e380a63ec18b18fa35442568d7098fb31f4a8b8d5a834f36ec0a08cd3255a069a63ec18b09463542211c4230af631462248df08847332401b8141255a36d40d3d2a5031a1b4447a418b8316157c95085990886108a0c5c4430282069c0c580db0847108c71c84a51c29108e255849f1c45062e0d385410a7e062c24941a7834e545c71284ab1c61069e712849f1c2105be3b485410eee4ab465140f781ee15042a1816e81ef16ec0d380a501ee542421146738bca17a458b8d7e81ef0eac0d385bb00c6323c07b84470ce503de0d380f718fa32b401c952c8fbb045495846738a82150c62840f78b76018c64780a50a82150ca84842301ee4bc43398ddf0936112c6fd46738b76018c2238c8e81ef16ec0529509084635f4649867309421f746bd83f101ed324e2dd80a52a12108c0318c8f009e324c6bd849b08963612649cd7d0b3248241f887dc834f15042a187dd034e329421184a50946127c3398c9325e235ec1f88599194f54d41ec4ca58a8214fca8b8493254219cc0108567095612b492f8c939bf6377c228844f191e0aec70041a7992604940918ca508461a1c0d34c9398fa32b4a6d8c9298fb31f466d4ca58a8214fc08e81250932108a63ec3fb14612e5e0218868834f15042a181a690a7050406d48018a82150c1f883d68c23153c9ee854f0aa616fca4742fb90a6200430841538b3e16840a987dc834f36949788d7482a716842cf8c930a9e0becaa98153195a069c0a092ad08462e5c6c38c7c972f04942518cb0884715042a18d8125e237da0d3c1a705f616ec18680a4834f16842cf8153195a16ec2118063191e069c01c8ca901ed173e2508df688471da43bb85bb0dea054c1f7c54102824ab4274415382a60becaa9859f172e37dc21183ef194a173c2a785410b76037463e8ca70ffa215c1de83e109cd329e2e7854f10d2069a3ebc54109cd054e17d95530b3e2e5c6fb842307de32942e781250a9e16ec0c481530fae215406e83bf18f9037620587690eee526406e4ca58b3e168425184a518fa526433944238342329217dc42307de0bec2e7c043034d0bee17d81a6863f2d041bb8b1485f7108c1f785a10b3e324c2a7859d0a82150c43487fd0f820bec9788b971976063465742fb8b42167c649854f10d21fe445b87fb10561ff43e086670fee205c2118cab07de154c2a08ca71b4a048c17d82f9063e33e4656818d029a4a9427381b70da2))) (q (ReplayFast.packedGroup 6 0x1d9c68b952f2b17157432355558ad25552ac4c40f2a5d561e8c691d307c64692ac2c0b1015e08e2ac1c051019d560600a801701e501c603883daa6731adc1e39339098555fe2fe82a4aafb02e411c557b8a5a38e2abcc4a311bd55768fa955d006155de128816125560814049808f03860714018826d061d55d60b99566aae70bfc9499571844e0ce2ab7c3e91cb155b60138166aad71b648e55301829214c43c393009b371c1c1bb8d9aaad314b4a37470f8e1e225aab3c5230372483a993c52f264e367aab2c5fd0545558e81f82131049236e1838e08904b052496d4821928e0d0c4df47e18652209441088a50fc2236c473819309561b72919c5af246555861e3854d28364ddaaafc02307b555760ad81a4aab7159c2b686469bbf0d9c6ef8368aab3073c15253658a624d92aabc3f709b555562b78646aa9b099c2ab554b8be61882aa4c1c705fe0da2aa0c26904da0cdaa9cc5fd14894c0611e85491142227c3ef87e52602064aa9bc76f0ece1d2aa9ad4890e0e0de44748736aa5f169c2f14cad8c8232b2a96c30706d1548e3c186930db94c2629681490a8e06469848190aa3f3eb47da83e51ccd546e13f8078aa0b09f4a8254ef8b8a53baa85c04f02cd54161818336a9ff1d9c3ba86a30de953f626b84d303060f6aa7dc3b3075e134aa7cc26d07661a1c2bb54f786060ce2a77c3411c395396181936ea07f09240a4930b25851d5e81f83e520691b8e8fc84d88dbf1b8c3ab86dea9b7072424b4a8784862a1aa62c5350a311b4e369854682ff13640bf84d2a96302dc15254a9a516146aa53c51b2927089c26d5491849205aca37548f836e1f943df487781be05cc43b53658e6e4d940f54e3f86fa38faa3ec419277d4fb69f694849c6f0d1471b4877878e1aec43b547b829207baa3ac53926ad51ce3c6854ca8df4c2c2a3433d830a0cf2925c17309811b4e92586d290c7017ca578863011151963b387750de9518e9229358a8c31e1c295854890ef21dc231545f86f644d260ac345067e30529eac24927a905fe0bf8496a8bb0bfc949545b844e0cf2a1ac16b06511ea62bc87a8a657090c1ba932aa85b146428981cd2515505e3c69416a8470f1ca0cc6b70985505e124919ca80b1e442a6540182d6064a9f8c7910a894ce610b8462a33b4ce4a324ecfa33a3b3a9f0c3e907ce40aa9eec59f27694f6e02383bea7ab1e44326854c8fd71fac0c953b383a6072c24b5393892e135a6b2cd6510d14e260c2833aa70f008404e5385a30a0f8c8cf5375a19242dc1f190baa34f00e401f8e5c9db33b648c783e5234d4db6126854d26d747ec07e53598b4a4e229a8c16127f50e66120837f07314c7ea2b8496a60b06e4a00942283e33b448c283e5233d07be0f7820d03e14c0610981eaa5ab310c601833f16614b4e64b8c550682303295cd0611cfa0fa481b525980d2136a464c78d1191023692c808ca05b1ae48168d96a3bb1ae46e14ecf9d9e477475a526f9d863b6c1f18ebaa4bf01d426683dca47f1ae40b5923ea4bb1e3492dc2490a99253600a894ca3e7402c8f98e6ca48b201c43087b4a46711a403b83da9c07005c70152279cfe0f94821520b9cee40c41f2903aa3fb0f9470a51f387ca4032720c7670eea1aac2ec86f490cf219c2a64e37848e38da71fc24f1c6d38f61f383e922d538e6986923710f538de3ca933b10f51c3e38692628ab31c3c2ac4e33804e033a464c8c90a9938a613e833a9c4b09f49af4e1d8d721b8270ac03b1c2938669369214880310040368e3e9c2b0224705d259114d38260e383688c9b228c463864c9c0f0b6c3234de18d7220846f04cd999b20552701c01f0139380612982009bff01b41ed4dfda7c20eea6faccef077537b609184ba9bc3236c36e4ddf81720a926ebc2db0545155e1d585569ba709149c24533893614ca429c51f10a5184602386109b8f01146fe4dc38f06517a6dbc52128b936ae2bf94fe9b4b1e14a314d9f848651ba6cdc7872831365e12293d49b271c84a1a4d8b86ee4c7a6c2c24b26d533ae2d38cea912f090c44b4cab849a32aa6c1c10f285503762bf80dc9b031044a544d7f80820efa6bec38b29c935ee12593ac9aef0e049ba4cbb8a4e4b4a646c58d191906060c08cba9aeb0dec9a44d6d808e365a6b3c37928e910be29b842e9aaf09049ac4d4d8a6a4d426a0c537272534f61d2926e91bf0e9446f487b8f2a21ea69bc79b245934ce29f91f289f315fc27c4d2f8a3e4c3268ec6cd282d345e2d385a90efd0ca635c83289a2b1524a0d84629a0f466c8cb84f3232933f62b485610bc5123e38c848e99f301d41ec4ced844e087c101448f8392123c29b851699d717cc2c7857699b714dc24b4ccf8b5e0f6a65fc071047132ee141833a9963168413c4953848e064a4a8c4c12602503244bc5230a9122064a889530aed14ce27980ab0a66225c4404caf8c52036442488470fa220fc463936d020532b631e85769957035ca17854a995318343c28650994b03643148462994719f43574c9381660a9a58bc7670ede1d2244cc71705fe0da41138334912309541d0485f8c5254f2429d2d5112a151a3dfc24303d51ef612694728da7090c0f646738f1a516a25dc67105f1062e3c6824927b651b206ec3e32609036e06e80db2a2e062c6808e11088616ec0318e250f7a10d4704418b888e) (q (ReplayFast.packedGroup 6 0x58fe2ad85650c4158f61599024a60b08fc1c080c5260958e66499639054d58ee2fa8620a7db1e2c9f6544585120692419c24f2bad203e1b782950f2618ac40782c904220854a22480f901e493c419884106b608349a3415797424efc41f881282a3036c03041278b1a128c093400582ae00140a856398172081aaa3c7912a8d58de2d39526ac1f1e443c38c6296ff14b428f8b7e810b00dc0424d3b8b0634ea445c51f1115381e2fe8e06abef1634b0755058c0e57daa7bc6c729ed53963639504a86b0d0ca1a53778c664dda6ebc5fd1bad51d636394e491b71c6c46d53898e2a51d2217c6cd27110eae38e842e81530eac05447f584ce1fd29e7c393279d49de5b49276a4b301b492c5349a6925012667c469199d58d615d8fe6832309240c855e39dda578ab11ca5114b212045244eed9dda588aac9d0612b263d9a776c2bd05660ae47765623ac463bcc1578f10ac470aecb11563381720d7409d81d4ac6344d45c89020ac5f01b466756198b4e191a7a0d0251e820ab4855560996fa148c62955898b2e0f0a620c52318813c5e7898f172c320ac477d84a11e093c5e15b82ab1e2e12847904b918b1a2e427f5ceeb05623f52789cf131fd53f468e184a31fa13c4e15582b71e253dce7b996091ef53dce25084ad1ee51a7e2c48045095a4bf434f5361a6c256220dfc791037e4fc2b16c9ed06e2260a98ec791263a1942b15c2ff259d381e2d88e06ac530adc78f56278b020f9c02f87a6ac4b405479982ad213955a612181492ad1588e15a82bd1fd157feaff82b5057639aab10c5af08d2191aa37c24928dd396eb1093469caf395c1f18e5aa3530fa41f291a8ac434c8c5f754e9815a53a27f5cfeb05623bd2b0fc2b705563c1ab0ecf3d20420ab4853561b85563932b0ccffb1fd612847f85617894e126c765561584b64a32b09c2b11cd54936032924c9fb716248314f9580ba017c7ed4f8f9f1a3e542508f8ea53304942519298abb70c64aed8310ac2312848f545e589461792b07c5850afe4182b06c5810b0e16348c7560b807647aa88ed60b095a128c88e560ba2161294880560989464142b03c6710d395816427922b0849580e337869cac0340bc7b884a520711b4e12186d2abd713bc272817b09b555561b895ea81330464aaa876f0ece1d3c23d8098abff39341578e48960f0d045835593855a4322988ce5d262239f2ac6c05d0f4d56267b19057055a430a04cc4432b1a16c414582ed05c20454aaa809901ea564c767958908e6191c2fe9361abfe0abc9b0559388e6564aae6c57b0b0a460aac6c2ed05c20264ae684732b1a0a42affcefd056a3fca16dc2db2afd57363b387752b9957f67ba818d201d1e9e01c87a710d157ee81b90b7055644eaaddd1f503590236453803b0119563e1559158ab1746148e884a1237156268c2919f239a563c7685241808a12b48f54099aaaa1dbc3b380990d521d2a919c66f0d31143634395ba8133143404c809709dd143617682e10a1a11ccac595888ef7161c434450dabf60bb41709555022a0a4423d85b104d257f40cc816302b6095c3ba84e52466136c1d9947708e6556cac592410ef648242868454abfb095c23d95e8abf711ec27755f9abf20ad415d8feaabf33c4c1578ef4abef16140d754f1807653c427c55f5868203e2af6d5ed16f20dd460c53498f2254ea996c793265a4d22af9c40f052157c69278ba0a837506c9df55ef89be491aaf6c37b06de2db2af5c1b719e9529e27287d88a1b1df490e850d294d57a60d295e7835605ec2724aeb86862fd2570cae115d557967a082bb2049578e7a190ad055a409a5b9c37b06de2dca570c34515c1578614a8ba0a7db50142e2953aa63f1714329477b8efa1dec98f482190424fb2aefcfc109423ebaaeec1b90a461efaac7c05f2b1d56be3c9839c904356bc1a28820a6374c6c32755db8266059a7abc3e51ead57561348290ab5309241e553e3847a4f8aaaac2ed05c217cc3be876f0ef61d9c08c84732ab65554ad4864719d65752aecc7952baf4cec91155d5a53e0a42ae9c7670eea574635486f4ab9f16849da55cd8d521bdaae5d323268d5546aa09550a77755040c2938929ee4eeaaacd2cf2ab24a4a5f7c7930ca12da61d783ad082d2bae5b4833f15d52c6e58d833f17dd4fb69f68958982f2d3c19f8c16ab93147493f55c7844e08bc05e91f4ab8b1a4c2959412ab87136c50455c180ca09ea32ac5310ca956fe127854cab7b2304399536ba6d61522addc13f092d56e603884daab6f058494d557185fe55c41b454e180920272556caad29c20d141a18aa4955b2afc53f833f1559232612688c8ab6b0f948d055b39eaa0f9c7b055b1843e0ceaa53c76f0eea529a570cae306822b82581cb1106822c0aad7c821068224faad6d10f22420f8c88153ed942a0cfc4e648678a5e4fb21f5c86707d556ae02380431f5956a62b585710c8d305609a816681c7038c03c4b0d961a0d045934bfb982a2feaad3c05f00ba4202ad2cc4318ee0d1459855a1849e5682ad1c1230f495686121824915c5567e0c09468ab3b4604766959b87ca466aaccd157226a0fa475455978a4614b463555958b5e0f5aac5c55b2b15008e011801f002a0a0c8fb8078ab2701dc6675591a07639dc1f3905498d30d1463446e3a9f61b8aac7c57f1c2956363be876f0ef6) (ReplayFast.packedGroup 6 0x24a4b8ed67d2cfd5c6e4e28d9914855c6651987ab133d5c5e17182a48387070c0ae8204ae2b0944a29571386e657121abc70706ad5c46124824f164d5c3e35586f8ae1b0cecb85c5b30d9a532a1f5c7910b8a0faab84c37329095c1e297824325815c162d986c1299558be31c962eae0717cc2fa877ea8332234a0c5701a06241242518f74adff19ec24b560d8eea1d9c37d55f7ac1a57dc81b857b20691a9e35086a70aed5b7682a86d920b13d963cf96dc9b9b1e6c6e64f5b9eb612847b256fd854a0a843008368ad2f09ac03683af00925a5a97ed2fd0d395bee36084d69947328c18756f9808a0eeab7bc5890afe44aab7ac57f0b4237f2591cb3b1645319e2c68c66ade705ec36084e109ad51ce1269472a6074c0c002433d8d9a0cf22e4c3e90b9213e2b78c25924015bbe00f8017292902ee05d860305495bb633f8496add71574660535b8ace157c2f1522d8b223302284c67b0a12125a715c6c326bd3746125837b018a4d6a6aec79f245933fe6ae96ed19fd36562538d7e99ff357467f8dd12dd638ac1c9944105563652b76d6eb1c5652d41568d94add75bac6ca8d892dda33fa13ac81704c619c409188ab0f4a09d425d56ed85763572b75c2af1ab94f062a093c0ad271a041854355836e0d5297bc66f024a4bda108cbfb16950416025969281ff03fc1088104add30e240b587eeadcb089c1b44b418f1206e42948cf496775b941748a7916822b9406282df15f232ac9bf8b150a3a148c6c98b3aaaeb1e34aba552d8e3654b2b73c71724cd5726303874a96832d04b3c8b3e968351345a0878304aa22443d08b3d05be572457c531ba636152ab72c2eb16795726b72862b0c1a035c1268d8b24764edc2a48b15017e5722b72c2e914f15b8e344874cadc314ec003557d854202dcabe56df8d521be2b6ec6c30df55b6e315953b8f2254ecb3853c58f224f129bfc23f26fd5b6628584909f1f44747c756d78a1a3662b6ac48128d95a46096969099cf174c2ec857697e32fc46734f1f9e060aac78f56d384da5b46b578310ad9f0af477856cd8a1a523418856cb8b1a16048834fdb8afe3f6ab64d103222e128c7c856c1ad82459ab63c5650aba178ab2cc26b2cb15aa62ef94beac071b0c19c55f986020cd271dd3d7040137be04d81aa9b3b57e485b9037055a3d426a7cd4f1b3a353c05f82bb1c7652d46f7524d821e538271acfc9230a128c8dc4dfb8f1a59f243bc63310ed37a635496a89ac7168418e85cb116a47fc40b827b001a0be2518ca311ac5340e131924c99af1bbcaf54a319462340c5c88de89463340c6f483e11c6a335c5188dfb07c60a3c0304e3587c215042a183e907ca0184b5c8dfa9a07111c68182bb088a38d2693c58b1a4e580ab62c11527f55b0e2c786610c415b068d084a1232d5afe09284a50cde12327c3d6bf1f1212847c356bf895a128c87353f98a5e090ca095237ace248dcad745278a4e4fe2b5ec6c109a55aee1c986430efd5ae62d583d6ad5714d4a0541d183a25aaa479c8f30e695adeb5396a10a312fe62cc86ae96172fe41a2834116152fe6592834317f15ad62e286daad63074c9b984952d615ace0e996b18e420da2479c8f3109647b2b57c5630aea1abab56c5910d5d5a861d885952d415aae0e68030ad531e5c37b502d868640b29b9c1d326e55a9e38c871d0aed5a960299208ad47006c0168166aadb005cab646c58b521b142bb56a18bee15da32cc6590efd53361ff94ccad3f00840b3569d87fe5a6e02581a101395a660ff93fa821b02c4ac29219021a5382b4bc0b300615a56010928aad2704d401856918cea0be2aa3c5e9084912262d0805d109e12248ff9428a7c318a42969546a65b1384b344d7b8d421a9c656421b87221b0c3bf41d9848218ac3c980d72472232c99687d1043607646bd50b580ee5a4a857c6c10de9397e72f82869d1b42bc85a83e71d191d5eb4893e10ead5a4e2db83daad2339ec73883e31ce519fe341867f0efd5a3e24e902ead1b128482551efa3de0d6ab45c7830e0e4e9c8f78736ad1319e433b877ead0f08fc1c080c503d95a1638285250e655a0e125968186fa47b29ccc23f2731510e0ae816525d90d5ea218356acff092c98ac36f23d94a8e95185449b7f037c98a437f86fe57726decdbf1b7a08e2419c795106559f642488a5279159ee2c785e28d7b1afc35e8576a7d7092c19f93eb1b2d3dfe3cb86a91efd59e63cf88908c331e7430c86bd0d421bd2b3bc51d01f117762ee94beaceb1b0c712495382da1adc3c7839d108a1f7c44688dd12a651b425286dca83305b4a0c5427848a509ab39c79b2ba159c63c893c8acdf1e2c9e488a11146237446386db0ebe194ab36c345244559ae268807507b959a636084d8ac870944b2156678b264822b32c165019a0822b31c3af00da024c92956618b661dfab2fcd170bc559762cb9208ab6b461cada8ed2a387126c25391c2acb7057c0ac839325da08e40e2939cacb309a416e5657a4fa0b72b2ac24b1cb5546e047951aaca733b40d45651849647b2b27c5c5247132be1258793195e47b298fc78b263d055e14a8156ac9b188422a564b838e0812906c04310d248340a65649851e0692a23c2690ad6158ca234cd18b2a334431056478ace178aaafc56b2abd59163148e5aa6b74d6c0825643a4320812b20c67d0615))))) (q (q (q (ReplayFast.packedGroup 6 0x24a4296851f2ea32444a08892cae9f1e343c88a60ae9b252ca338956ae9709341e5414585be0512ba4c9651b3225eaba3c52314bd586e729961b1c9138be1d883b31c5d5d163839706ae8718a41e557418a5e14844bf573f8a5e14ac4bc4e6392f2398c4b8573d89ba5cee36094faae730ebc1d986b90d6e26fc6cc8a08813f086c36089bf141205cc04f5737849a151cb96c8a30f9e4f7ab8ed4111419590e17f8310ab0f14dc5068a070d265a128cec2bd27bd241628e8546828b0b8c0a24485a7da28520a2ca110e46280449082bf2b0e11fc3c8824d00f618a448283a3075a0ec41f0919d0da217845b484dd09c61534990888f1412251c50388a1113a228c303807d00fe221c43a87cf118e32949ef8653079202fc051857b0b96172422a88b50a3a1e940a28485096146761f08791049a18a448283a3142a46740c4941d14121adc2a6888f11422274451888d10ea1f3c65293df00be028c01a808b0f76281c3d28171090a1302a0ec3af076605ec26f84d4a33b28541f08791049a18a406c83ad075e0ecc4a3925d113a228c43a87cf118e3294329941d09d212dc6cc9463233a26faac3c92114221c8c50080d9235f0934081918b8f9e228cb3850c586f25212764c53728211c8e32287229cd32754382937314191d661e3875926e11c8e1d783b101e211b232fc3ad0766441488c84a1224d18ee113821f04090b96b91865f05ca0f842b985611cd243148d7863b0d5e1394859463b875a0ebc1d9863b0e463b5c76485df2e5a12841f291989d930eb41d78ec88e47177c39150b3875a0ecc8b84723875a0ebcac3872303421be2391c3ad0766590c8bc84a51f5d18ee3ce8a31282215cc015856f075a0584b9482091d7e08ac0e386ef0dce1c8c3bf863b2afe590c89b90b3089a0acc8c55643875e0ecc7e683e32332128c7db4fcda37a128c7e651af87c215cc2b083ad075e0ecc27391b52336460425083e32396471c2ef86aea18b39a417283af076643143ce86c109b6089c10f8231040a468c1869411146215cc015856f0cba1dfc391971706c918e61d783b10c7211b28d1c79d0bbe1bd2862c2e507c215cc2b083ad07661abc86284ef22e346d48c084a1239543162b985610d5e0ebc1d98d99005e09440b08205038e0c2c1894ec9a34a0f948c64e698cca39a2732c00727860ebc1d98e649d6f1d4c8af90a9055e408a3a9ceb70ea6417275fc3ad076646d48c084a31f8d39a6238847d075a0ec422a82e50f321d3c38b8773004a00ac17180f3005615bc1538007278628c41f08025075a00741d98e69013a590c0f9928f1d6e457c15790a89d6f0aac15c90c49cd30f841d683af07665674732c6a92bd50b96a0883ad076214ac28f8a5f0f32187422a874f017e032c2388717125a28dc4f48de7141a0b944d182952e41379e3ca971c8cbf5c8c1d883b30cbe14ac28f89891c5e25fa32fd7231cca0eb41d783b31bce11c44ba865f236a466cace84a3078e3f1c4bd819709a9197eb918de708fa2444126854711461f3c44e8e65004a0ebc1d9865f2332128c7db950d1d7e0fa433491a28cbf11c44ba80d9049a0eb41d783b107660f8c1f283c701fa25ec05f8d9908aa259432f8389237a39a48d74de7ae4611f4488824d0a8e227473283ad075e0ec41d9918122f245a48b88de71cd211c44ba4e6987c20ebc1d883b3078e11644bd8d9909c225944c295eb0f1a1ae43b688af0a2613ec4bf4e65805e00740b3847d1cc724e41f08025075a0074488809d010639947318eb7094639a2731c49f0936398a732c3ad0766399476484a91d6550460e49410ae5b0eb41d791891d6e0f9c8b457239bc225e2b8fc76f08d93786b8f8de10392291c0e389e104525cb4494824d2e6e29341bb9722ae6f0934b9986070c3a29243c893212e6b0ebc1d886230c5211b45195733875a0ec422a572dae3e37840e48a47038e2784b9682e9140d5cb61d683b1049e1e541b79337133e0b9c52491ed108e231c22a860708e62fbc3148a32ae3f37840e389e104525c7c503972d022a24a2b96c795017e5c641b79340ae3f02fc6f081c713c20454494971f05ca267c14a972108e228cab90d3df26fa2e82b8fcde104520454494971914921e4412680bf278d5c661d783b101ae0364b8c5639a5261c5c186874c9bc35ca44a782492c725c7c4f0945d25262714a268a072e425cb43ca8de0ae5b1c5c3a68799149248dc94189289bc31a243548a4b1bc25cb2b8fd6392e3e5cc6a268a06ae3f1e54444971eae4b0ebc1d9816b02da5c6ab1cd411148e2934290972513c258e45259679140e5cbe1b992d6ac735c944f09411148e29342909729129e092447388a9109658e45038373068a21eab1cc89f118258e23d5c0f10f5558e612a972513c250445238a4d0a4215bcb1c8377289e42a4524829505ca267ab92d725140e5cac015856f05be0a92b96c2f305fe50d44e2572b86d61d8c4485725949a5ca4b92894eae5309440b08204ae4b5044523852101f25c86b90856f068a0cfc52589c50d860bfc19b836504fa2912b90d411148e4794104820702c208ec12a8253129e281c494972113c25c94526852101f20d1419f8a4b138a5c9e17f9602ae4b253ca2e92930e2e2714186833f0e9a1e6491b8a48ae470eb41d884550c0e36dab90c20704aa281c3ca82532e3f) (q (ReplayFast.packedGroup 6 0xa2c67e802b0ade0ec41d9848d03e232ac1f2916f22ee379483e84491402460440384f310e2532485882a5054e0b4cb6193730e2e1e5c10d89c899570ebc1dc83ad084a3b3c905828b1d6a3a14677858d1aca2802246c425075a0ebc1dc8ecf24160a2c6558eb51d0a33bc2464cab875a00e41f2907d091b28048ff87f70ef510961d683af07723b3c905828b1d7a459c840858d1956467c15d8f5508960ebc1d891950bd20eb48b3803b0766465c8cd8d070936000c1df884f23fe48aca1484250aa6003c2464cab875e42041d99197075a459c1d89195089211348cd8f55093635fc42791ff245650a42a88cca877332ac5c883b1208a39a41dc4e8385fe0cdc19a876d2dc90ee6430802b0ade0ecc8249053077213cc153834d144139a6224844b20ae3bf415e90209c17122427c499590962652655c3ad22060ecc1d69177076245bc430802b0ade382c0a2809f132e0bac17482a5144e24948588295144213cc89a82b11955382e4308e69067e0d144e08e0b145939a61d68861129206ac0b0945f12e1382e2b0856f075a1b0c6f496a9145e1884513860d2309365e36196a899df00ec0238e76997712846334a198b0a229a50ac62b0c5228f4508c723135d2836705808a940f1db43b186f690c3281c1d783ad082e19a41f0802b0ade17841458861054a0ee450690b1055a0abc7a5844d230928361f08a0717220ee2500c5a52b810ee61d683b107664124818904520a639dc9538ff309e600ec1dc80ad0be25812430c3e1075a0ebc1d982bf1402218481d90311fbe39dc9539359007633bc1dc4861828a0afc1d783ad082e16ec1f083b11722459c881916f20fa3ad403293590072201c8ff88610f821fdcaa2808b08b20d143bd93d514c128061d683af233646048298a01210d281e1d783ad07c200ac2b7844b08924d8415282cf057e281c8c2908b233e280482b4a0787c20eb41d78a07207640c47ef8e770b0a28264538cef26b1281e1d682bb17223d2a500d35919de32324fec3ad076641ec8c38fcb094646ea4eac16103552656015856f054a2654b2849bf8eda1d2a4cac24b2cfe0dec4ca93ad136e26449e58960932b0eb41d78035057a0ac485b90c9217615fc47a49218496248408180d10c7125b66cc8a529243226c490494793a2366452a4921a3b2266244ad2d70f7f147429785212ea113ee1c4838b131911861f0846108fe1216175809e88c30ba404f43238c0e06fa04fc3231432027c07e8a0c813f05144ca87bf1402037c31984fb12da090c230809f07160ebc1d981b90a46151c44e887526ee1edc1e38169141211f426d8a110d8212123dfc473013d13ee04f87bf064628640a2889509f6275244ac145132a037c31983231432027c23e97651422181c3c88295101a0b2227dc02b0ade118e15293ca88c3027c23d89fc81fb14d4717409f828a0bc40a289951242035c1918a1907160ebc1d98799112a251c28e853b0a6a25b4506823f037226fc2388479140227f4482889d1146229443a87b70f9e118c2308169078e28242a084db0d621db43ba809f142a1e3445884fb018a0eb41d980fd07ca3d224dfc3231432007401589470a76033a4a3ca070646286430e8895028a265449080d707160ebc1d98e2f2e6628342388479049a147c50089fd128e25b42a381b9113a21d43db93c308c605a41e395c2928f02fc4908323143205144ca802b0ade0a949e59721052a275232ac24d02010c8e734958708fa251c32a87870645251e73493090cab19544b6851d0a425c72191c921049a152445087df11522274ba38875124209340a2899501ae1e1c32a896d19760e2c0128569003a0ebc1d988950a6e22bc506847108f25ce450089fd142a1184ab08a091b325bcc14389bf128e02746cb96e901060c8c27e8e82ae8f39a4ac3c60d14214c263038787028a2654b9980bf2b0e4c2449055878caa032c4b64e698caa25b4ac39411141a148444a8787197605144ca838b1cd25936a1788b09cd319544b69587282228342908e6914221e1c65d9739142a151444f88c10e661a24bb05587912a39a450887870caa25b465d8145132a0e2c28e964d2b0e1ccc50a86892e8e227445797618d62468aba3c51d0f0e39a45088549049a11f4490564d8a3a1e1c478942f914a1512984c0d71efb0934a1785489cd339a428e8145132a18ac0df4e698c9219544b69411141a148473487250caa25b42b0856f075a0ec4065964c9cd305144ca862b2ec2248265dc3b107661c1c7344655912a195450a87832e7205144ca838b07620ecc121852f0a92227445288b1291239a244ac145132a18ac3198a1108e228023dfc4731401195629782430f0e051401283ad0ad20ec41d98a07112a4dcc4ea81b706f21c1c2a49413113a227c41887e51ace19543df82f3128e050425284ad25d6440414389bf063a3df244aca070a5e090c0eb8725005e0eb400e83af0766283429e88951412366436096f3137e53ec4a3816702d613740a48fb71f5e27f41f29308912b14bc1218787197622542a45741ae825d1c4c4576789ce385c26d414585c20512bb2c3ad0762032cbb1c53b08a95d86126931c96d317845b4495592aa4dcc4a14a2187620ecc4ec937314415d7e35888aeaebb181c328575b8c1a5212bacc9191b3224aababc21d07415d563c68544aea7) (ReplayFast.packedGroup 6 0x292c3de8a5b0a3e12fcba7854490cf292c3de8a5b0a3e12fcba7854510ce228c4638607097e298450a974f0ca1219e52587bd14b6147c25f8a61075a0ec422a80bf01964fc449988a3049a1f3c08093df14211ef63de8ec913091ef607e8a6907660ec49b989f1097e2984ba7824306f2183443344bf94960ec41d984bf26e603f44f88a690f0e1ef429b898504864b0c1bc81b7113a219c9938831056a4e9a3dec4bf01fa29a4525852b0ae6158435783b307620ebc28987bd216525660e3972a897f11c451e896d028a26bc319838b14b6256453487050f0e12fc525851f0ae6158435790b3075e0ecc23c85452bd65d7c44e496d92b229a49ea847d1265256625f8a4b14b6147c2388a3d075a0ec430e845508fa02fcb9b8932897f292c52d851f08e228f41d783b3097e14ec4c282430372151c44e88a9145a051404f89af1a6e0e2c06f895912da1eda516c37b1496147c96b49cd8c3a1e641d783b30e961ef63b684792bd512fe5258a5b0a3e11c451e85730ac21abc534853d0e0a11f449989cd0f7a294c450889d090222344498505042612fc1e38479145927361d783b31b3227343828a4b0a3e24cc3de889d112638bc28281b1038227c47d389fd071e15bc1d783b308f213bcaf58251243a1db4a194fa7939a05040b0895929220bac4104e2f8f7a228c3e7889f11822284443889d07121c143c38a4b0a3e3e9c126878708e228f4525844908f238bc2509413233a1cca717c14114960eb425a94cf1c5d3e9e2388a3d14960eb41d783b1076627f47d384a5094645d48b6845908f222bc35895ea9f4f292c4fe8471147a0eb41d783b107663e9c23c95eb0d6222bc22c8fa909423ef27d3c3ad075e3ee42508fa6ae3b270404189188dbf1b7436f86b929f55c6604f882101f15b96a26809eab7b51cc45187cf049a0eb41d896e5132e4eb49e280bf2b7a289ab72d4731152212c3c681452cfe50ec91189d906f60d0438b89712a922702a11c89d10ea22844469423078e085c22f40e7875e0ec407356a98f1a225ab48c09d010958161c3838b1321570e4508823113a2444ae196050f6e59f606c80d712ea1c8c4b05605836207044b4929328ba0bcca1a8964ab870e141c5814512c157064d389cb147621dc51355bd8c3a1152ac3c23d048a24428cfc3af07661adc8cf556185d629941ca8145136e0ba449b93c5849a4f12a7dc9c10b8a272aa52c5730ac215bc2b483af07661adc35c88811b3224faa2fc77508d94f563c3967d2d054cee127878726760e6a984c3b1076622bca44870513224dcc4d150c58f0e18344728961132214bc8625239828a027c4db82eb2472299296fc6332ac14a9e1388dbe942324cc51e80d714214a761a2839892ab0ec41d98954a40b0de496f51e9875e0ecc4e18d991469473e1d783b32eb125b6b74816d12da27324a3c3af076605b40b589468ce71e341d783b30dba19cc8cfc6b9128d465e1d783b3131a36644d05195875e0ecc35b86b92e913a5e042802b1d2d45be1be92d6a22b59b404f50b7949e36644e4508bab7a227a844c2510402420e11381a881cf039c236508181a25c627e5c7930ca53eee4cc846f132d2da604d8b689eb71c8c4cf4f558c5628ea78cc9e526e6293a763c7050f121cda762c0c519e93afe75f82b705563c6275fcefd05623fca74bcd8326c12066116877e86430aec81040ab875a0c8440c900f2206163402380aa891b0eb41d9848d1d7e127c25491769af33d6c7a54d358d36235c3ff8d6090330c8440c90f7201e021401582b71e5e043cb4c481986420ecc1d680852d920a3c80783ad22060ebcad68c6681570eb41d883b32206445c88a911f23d202aa246c3ad07620ecc7d68fbb1f7e3f1c279849b091902ae6bc80aa86430c840428d351d2e0a2440c4e979a6a0c8404283af051e3a5c3fb88b51ac240eca5290549d2f0ebc1d991ff102e2804b4891969a6b021418e82891d2e0a3c844481987663f7c841858d2d2234d46984321810a0eb440c831d064120661d683b322ee0ebc8b380852d2220649028a0106413af636183369cd30c7473496909d2f0eb41d78fdf20fa36ac8404e85828a267a734c819240a280240ec03d10391ec63d883b69c5f461439691349a0f071c1b24cefae5a59c2655d13f07c6455a430c3ad075e0eccb6083e3236e12848e74427802621cc21345a587422082246ca471c5e5044b9f8a4c884b1e1cab343b98766445a190c28920f909863c39326810b0eb41d783b307723b3c145920b084a021475e910f22ce465c84080390b1a0c7486f88690ffa215c1df96c109460c347da4085884a0c6c1d683af07723b3c4308669051633f404281f106423a7c742831d04c23a5a190c31b075a0f94881907d063a4364130c02f0ade1124b61879725de0766354874c810b10941c4831b075a0ebc1dc8ecf10c219a49058261051633f436885bb0ae600bc1d183b10766161c246803907ca45bc8bb910320fa17a418e85a50642436418593730ef61fdc3fe87fb23fe22ac33387c110564d6433791870dca0c34a7d8fad2c4606340428125069607640a6448d875a0ebc1dc8ecf2416161c212826105160e8c1d883b31d6a3b1c7628e9f1d0a33bc2f4831d0b4a3a5c3bd87f70ffa22ac42b866f077e3b4c94e830d1ccd109621283af075a0ee476788610cd2))) (q (ReplayFast.packedGroup 6 0x2843c18707070e047c26a81eb146650bc4588633133e5cbc0a241eb8e4611cc238899f12522924b38862b24c5047e05084bf0d260ebc1d98d9906361e0c38380e5149e07041bb95c50e6e093c474814510624e6c8cb40e5814212fc1bb888b0d6e1a4c3c187072b8a1cdc126824f11d224b40a2948908e6268c3198a368143021c17784bf075e0ecc52689890142366452a888b1d92297a050c11f05de021c4c480e5097e467c52683870f1a07ac52f851f2eaa227445781ed147e1c8c05089b683db18cc4db836f0289047e08f81eb85de021c7648988823f0bbc52f81c113a2021c4c480e5097e293428f9755113a22a4418835b023e212c0a2812d868221ea08fc295136d03961d883b30dfe1c347108a5e810f15cc2b082ef0d5e0d3425f802f005615bc0db8087149a14b43c682430a92227444f88a90fca212c072811f028a0aa4096830b03da07ac0a0831483db0eb41d9835306a2423c84a84a1212504b604382ef023e05144db809f097e090c3c68a4d0a5a152444e88a91096039437f83b107661c3452f851b04520874927812d06a60e848f18ba1147d04b608f809f010e0bbc25f8a4d0a5a090c3c68549113e1f941d783b31b3206dc2b985610d5e07ac412814112ba27f464796f0823f12fc177808704861e34526852d0a922274454884b01ca1bfc1d883b30e1a297c28d8227043a227c3f283af06e24b9c43d92e1068225740a089d103524abc6cc8c8e81cb090c3c6919f070e22bc05089b7028a0dc48f640a18c6618ac51f847114c9021e0eb973f048602840438a3309aa12fc3c180e5133e051408f8629010e29240a28379097e1e0c0db82e71d8a24a208fc3790f061c1c0db83870ec254d43f4884b10721a440f69205073220746b340e58e0e0e1c319876110724ea2050c0e5010e13541bc84bf0f061c1c0db838707461c8c2398471133e24a4524823f01ae18ac90787612a6a1fa440a88390d2207b490292650596359c050803d023e0a5c13a947e81cb021c26a8379097e1e0c38381b7070e04b44cf8145253a3b144208929115e0394b9a82e7149104b6b92823d036e4ea441b87e71afa5a1c51984731251021e1bc84bf03ae15cc2b082ef0d5e00bc1d6801d07661a4c043816722a5021e2b9856105de1abc25f8087075a0de434983b322a5021e2b9856105de1abc0db8707097e1e0c1bc86932d161cdc47488311ace23c43f388ef110e05049b284b5096607bc11f812d010e06841569058810f0104050818904ca0e8c1d782ad1cfe410c1f2805f0f52021a4bac7a901150bbe07e82ee8e1f1e2c2e2902c89ab12fc1d783b314290bbe25f84d505de1e342388a370e1e11f4496470fa7922274454924f109659fc0a295e113451516b0f8fea85df135423882ef0a8a11e44bc8523143e539c23045458a763782177c61d069a00ac2b7851f05de14ec23c82a71cca42fc82982af23910bbe28f84bf11161e34238870d070e0ebc1d982ef232a25d44bd8d9912ca57d40a289610c665932177c2ef25c60512177c4bf111611c430e834d005615bc1548e97135e090c25f878d03821c341c3870f05de1512387c4bf2d5222a412181c10e1e26648cb80d92dd227c2387c4bf0f1a0e1c1d783b301ae559c0b48a1123d218cc38786b109b634dc2744a11ad5222a4121878d03820e1c35c96e90e1e18cc69b894a8a8b249c48a91cf1a6e037c319923f1219135625f83af07620eccba7854514922964445851f14a236644e58a110c4628b40a2809f134e18cc51d846d08de08bc26a8a359a6e13ba516c34106de38e2508c3af0766222c5288d9913961ae4386851f12670e1cb264545ae9e15145238933146e1c8c23989a3278a24b2499c933249e18a450895bf1152212c1279314942305144d180df268524ce314889d11864b0cb38897f125a5d74bb246d58902492a2a2d74f097e1b5450884730a8a18a43158a331332222c28f81452bea47a22a2d74f097e0ebc1d985451266285635b86b92e3524ce3868387115e1c3c44e89792b7e5cc22a2d74f0daa284438683870a3e151444e88af0d620ebc1d9847b126528463868387097e24a4445851f239e1ae442988af113a5d52429c6290c56249c39189148dab07043868387097e0934b38889d0daa1adc4298a108dab59c444e84bf075e0ecc36a8a431b32271435c8a11915e18a43158f5b14651b56b38889d0a3e284436a86b9115e18a43158a350e46268236ad671113a093451688af2a7a1b5491b93c5028a465a508d6711152227412683af0766284451688af0d62136c0b487ef01ae036450a4a2d8c5218ac50ad1e90e46465a508d671113a093435c88af0c4618a43158a11028a0d0491b4a11ace2228446e88a9049a0ebc1d8899908da3eec06894ef2dd2027c4f8cd37127926be971809e930b18a431989a692db0ebc1d986b70d7242da499d5eb10cf046404247bda44a370225fc4bf14c2219c4d787bd278a24ca3dec867135e25b445188c7113a493c3de8a5b097e298450a974f08e628f43288ba10c0e183415982b514d24ca4bb2898490cf25b425f974f14c2285445188c70ca212fc530896d1152212c0a2860d14d227c429d88668963093c28f95af17de4f7c06c8ca5111e54f4081859f083610742bd803507ce017c2e588f50b9222d40c680a9096127c66ba898492db) (q (ReplayFast.packedGroup 6 0x26444a192df13b2026c148437f852e04ac1a7852b01f10a5e0dd84bf02560d3c2959755113e230445088dd05de1e342b985610d5e0a5c1a99522852f15cc2b086af097e1e34177834f025614acbaa889f118206ec1a9809f05d60a5a1a9c3af0766366404384bf0d621d6c35b87370e6627941a982ff26de13a214bc3af076606ec6cc831b097e04ac1a7852b2eaa228446e82ef0f1a15cc2b086af075a1b6c2dd8297068e0624274918720b221845c84297897e1e34095834f0a565d5445088dd05de1b6c0f58457052e06ec18d889d10ea493c45285730ac21abc1d883b3104e20a48ff922b06fe4dcc1cc93091162037c9df93770e0a532450082cc87330ecc1c58e1f134612048cb437f810e12fc1d189032c0a27b445885c10b7a1c0c38088ac837712fc095834f0a565d5445188c71142237404381bb13761ae4a918341028a027c4c882eb11ca27b20ddc4bf02560d3c29597551146231c45088dd114a1e340f583b107664dcc0dd83890d72548c1a08145013e0dfc458870505d632a452c437f85d626120ddc3b307624dcc25f812b069e14acbaa889f11820bbc3c689c90e0a1cdc0dd837d028906ee2b985610d5e0bbc25f878d069e04ac2959755113e2304b4287050e6e0d4c44e88751142221c45288a903d600941d18569075e0ecc27d8287131a18cc06f93bf26ee22c420e841b0d621adc35986b52bd6271ca0e84db127e05a412487ef09fa06ec25784b3210a16140228d02869f0bbc25f812b07660ec404389f526e6297c28f975511422374339888d233e15cc2b086af075e0d3c4e88d9914aa0e6424091bf2376130429e841109d205a4adb434f8682558404f42ef897e04ac34983b30762021c4fa937314be147cbaa889d10ea228444688a9233e1a3434a878d03d60e8c1d782ef08f611e449b8a65049a0364652862926aa106c1a789d11b320bfc52a8481079251b4260895d02e24dbc3fa876d21ca552429e434f87121b544578a5509fe5074b74895c85df12fc095869307660ec404389f526e6297c28f97551146231c2b985610d5e0eb41d7834f08fa24dc1cc8d9913a20dfc36c865f1f1e4474177853c873328bc0f5812b0ae6158435783ad075e0ecc52a84e5078e5b021bfd19f11921e341a09238869f28bc25f812b07660ec404389f526e6297c28f97551146231c0f58a650c524c7a0f5c12b097e07ac3498399147d07ae0f5812b0ae615843578087097e0eb43c683990a560dfcbaa88a1113e2374460968508e211bc1a78cfd144221848c343998e4612fc4db847308e211bc49b8a65145e0e1e2e296da86ff12fc3c681eb0e4604ac04383b1076614acbaa88a111462374463837f08e211bc510838726e625b4b5a8a58870f021c25f89ed2c9e26421bfc4bf025614acbaa889f1182228446e878d03d615cc2b086af0e0a1cdc1a9846f025611c41a74353857241621a7c4bf075e0ec41d995eb09ca1ac43b287751b321b6ca91846d29f60d0411083a1013d07ae0958087097e0ec41d98a3f13ba1e0c9b9852b2eaa28dc450889d113e2294382888d11ba224c460968503d647a435b84810982084c98741eb8f060e2435c86db1162548c3258341090a28ea095c087097e0ec41d984d513c229349b98783148e1c141a8812b03d628ca095ca4d076215cc2b086af075a0d3c4bc8de106a604ac8ba913108921cb48b9412b86a612fc52683b30762021c4f09373148e1484baa889d10ea224c283821508be1c14280812b0f0613541a888af0c522924318862d1142237448383a306fe1a4434588ab0fe6213c44283b72846122a1bfc4bf149a1e0c26a86db08f20f8c50f4353869e25e425f8a4d07660ec404389e126e6291c29097550f06227438284d506a222bc319899f028a37843148a490c6218b444f88c1120e15cc2b086af07460ebc22c845d06fe0d4c1c38fb9234211e4a674387897e1e0c48383a30d221a2c455884f077e35fc01d936d05c224a21bfc3ad075e45b489784490e5a45aa1a9c35306fa3b1a1a9c6910d1638621a7c3b30762021c4f09373148e12fc52687830a425d5444e870509aa0d44457889f0fca224c2b985610d5e075c8f3853d069d0d461c2838b1d090d3e1d983b1010e27849b98a470836148448384bf07460eb41d7863108b218cc8b491a5133e1a44345814511560dfc427921485df0ebc1d98d9913a205844ae97550492251c1a1930a85cf0a9494042758d720d0436e420d838e5ca20f6c0f9068255cc4e4411f8e2e5522072c3af076627946cc89ba81431db43a6408781ca021c25f80a112f21a4cb9f87830e0e047c1bb95c50e6e04b610691ee823f021c25f80a112f207b40a2829512c1039607280872e46504425f80a10f061c1c2b9856105de1abc1a6802f005615bc349852b03da047c0a2830b055243bc863834f2545039628e84bf01421e0c38383870a6e047c096851d0a6e039425f80a1075e0ecc34982750d62136c0bd8d9b294909d628e82750f061c1c499427583da027c0a283af07620ecc3118275052e11b411784db0eca224214bc9851eaa266213ac48503db1c1c127971281cb028425f811f03da1a4c2b9856105de1abc2b783ad0ad20ecc07283771b3622040b0915283db12fc05087830e0e0e1c096c4d5138a07ac519942f109222c4319899f028a0dcc096411f897e) (ReplayFast.packedGroup 6 0x50748d6919922f242f447389e50be2228444e86b7111a224c26082130a0a1c2410784ad02c23f020f6c12b02e214ec015856f27960a940a283950e2e07b410695492e3107b609581710a76071c6f080870a3e5ca44aa4171825603f40b881bb148e148c4bc41bb8a3e14b44bf4171825603f425f817103761e3447392c3049a24420ddc4bf148e5aa44bc4171825603f425f889d249e05c410c81bb03da0d44523892912f24204aba89c5113258ac138827d05260b144cf41ed837612dc0b88219025603f404384bf0ae615a424089551a6e027c13286cf03d906ee0b88219114223741728087059a50740dd827514850b3625f878d025615cc0178561005615bc2b4801d075e0ecc1734275897e0b943c681710432227c3f288a111ba04aca0e892b12f606e417782cd028234dc04f809b255e517413a89c6859b093444f87e505990bbe12684a5059b03140f44219825603f4172808713c227a44a18481283a27920b8c89f0fca227444988a1111a04ac07e82e507c2021c25f817113c2240c4b489e912861e34293941d0eb61c2438589e5097a083c1a784ad1a6e0b34aee420f91ba221c25f83a3041d05c645088dd025612fc2b9802f0ac200ac2b78569003a0ebc1d981710f1a0864173c881294a059c6cc893f05de1b741a08821028a1e6c2d2821d05cd0bbe49f894f0d1204ac38b84bf00560eb41d98f8f068220840a2879b07421d2c10e943d2501086625f82e502e21e3444e889311420f840958087283a24ac52181bb12f60934293875b0e121c2c10c86891a6e027c04d808504ca271c1a09237139a2942132c02b0ade2264b15827d054908664848a4311ba221c0958087097e0e8c1d783b30db61b7425984af0afe051c02283bb1a6e213c04f881711560d0417e859f138e0bfc86e420f8db612cc257859f0afe011493a4171897e1e340b8808712aa04ac07e88a1111a12fc35b84c102e627244858a470432085c25e889d10ea221c1728725074611e42378a59146e18a49aa83c9115e17bc10784b30282026c957945c841f1a3434a855882e312fc3c688a1111a1adc2608213113a224c17283b30a0614142f7870904ca0bbc0b886d9041e103c8de8449089647047ae82bd229d083e1d98085082646da0b8c4bf0d2a228444686b7098205cc0b8820f097a12dc454884b11ba021c1d186e10b3e1fd41dc82e508f213a409583b31a6e433404f82ff2b5e272a1bfc03b14190d3e1d983ad22f21124225917d1e920aec81742ef913a224c450888d097e1adc26082130a0a1c2445187cf05ca0f841d683b312520bbc8bc846f089228cc899919d22f90bbe09587250b121ec2132c89d1126228444684bf0d6e130410985050e12140c2f7878d097a237417283e107461b6c2cf8265120e25e44a782ef0afe49b41db42ef82560eb41d98d3722660b361bd809e84cb12fc35b88a111ba1e3444684bd0db6167c44e88930982084c28287090eba140c2f78173042e493c443812b074612cc25780450afe0eec42788ab04c6099448082cd11fe09f444c42e585ca0bbc43383af076657ac095837f069e13bc69b83af076613946cc87650d6204ac30e84bf0f1a1c5c04f95bf114223741cc8689083b11243a643998dbe107436d437f85da12fc3c6812b069e1c5c1d783b310ce1394af584ef1b321ac43b283990a3a5d5445088dd1a6e027c3a586890dbe0dfc20ec34129f50e6609583538e2e1d3a1a7c473025603f404384bf12d227a44ec89dd2d52228444e888d11ba21d4230834f05da27b21a7c087097e1e3431494ef26720392177c2e50256021c25f83b1271211cc941976508fa27844f489d913da2774303974f0a3e4fc42e286290c990b96177812b097e0b94492853b2b790b960eb812b0a760b94095802b0ade11fc391846306a50bbe177834f12220e642248971097e51cc45187cf11422374126967d075e0ecc20e95eb2806021220ec7650256021c4b48717097e1e348ca802b0ade1d2c34486dd0db634dc2e2809f13060d044b282e3054a58aa1ccc971122212fca3988a3118e04ac01583ad003a0ec406784550c0e1874a408982869f04ac015856f069e13941cc861d2e2e3a5a1ccc39908371c8c23f439980560074067856f054a0e1e75f961c869f0bbc095802b0ade0ebc1d883b302f6136c3ba834f08fe1c8c236835304520b9a1a7c34f02561874225848506f60b8c015856f054a578a1bfc4bf0f1e1b6c47088a52ea90d3e095802b075a00741d8834f0c3a033c22a434f875e0ecc177817b09b61dd41d8847f0e4611b4114834f06a7021c25f89d913da24741c38990869f11fc391812b005615bc17342ef804a00742779690852f00bc00e81671cc507ae1d883b3125a4dcc48e41bb87620ecc78c412b8376051425f812b069e14acbaa889f11820bbc3c681eb06fa1cf20f5c34f03d606ec0a2812b0a561c9c96b41eb897e06ec0a2834f025614acbaa878d05de227c460837d0e6d06ee25f878d02560d3c29597551142237417785730ac21abc44f88c103760dfc1a986db052e0d141c2889d249e22940f58087005615bc1d883b3073209c420d937305fe107429e81c708b30a941b2441d875a0ebc1d883b3231a46948df91b121de15fc2cf845904ce155c2f788b0883736fc4c84399897e1e3436d85bb049e0c6c0438e8301ca)))) (q (q (ReplayFast.packedGroup 6 0xb9412482e9013e0cfc1a742e5870a0d240428189075e0ecc17243999aea25821c2c47b03d50d2608c81ea862742bc27386f883d70c4c14781eb01ca0d242b9802f0616104404386d1075a0ebc05590d9200643a46d590de86a35cf40434349805615bc1538289051e021c0958ebd044e087c119822f06921d9c9e782748693021c36184110df50c4e0728189010e15cc017801d06920c2c1c287970d520d44448816706250d461a480e506a2027a1c2c349070a03941cc809f05d6021c13a8891077227d44c489b714ca4dfc49b43b9ab0e1e1c2a6889d113e228c41888c1118e43144d389ed2752260a1ccc0e5067e091c4dd89d106e64cf21c2c34901ca05141a8c33f048e0d3e17e89ba8693021c0f585e107c20624368802f0ac200ac2b783ad003a0ebc18d86c3069e027c3cf82eb06a21884448834902ce033c416882b10ae1fec45c95f71c8e21a41dd902b206a37047384351810e07ac2f086c32ce6027a1a7c1eb010e17840728247069e021c177933d06fa27d20ddc62b03750d3e12382fd86de4cf2177c7972ba10b9e06c938083d707ac3918ccc85cb366427342cdabfe4c42163c76f0e990a5e1f490b883d70ebc1d981eb1b32009400e8189013a139c04242758f3e1e7417841eb805603942b782a9004a00740c4809d0ae600bc1d68569075e0c2c14381eb013e09d4163891d124a245414a8297059a0c7483483e520d50b361d683af21220f9484742c781ca07ac04f8275010e00942b48287005e15cc185801d0312027401582cd132e59e40418961019e0b1a166c0e503d6027c13a8087004a15a4143802f0ae60c2c015856f055200740c4809d059a020c4ec967912e2033c14a80c51e1a0c7478342cd810e1e7c015856f05520a5c448802b003a033c14a8969058f0314725831d1c9d0a5e743831d1d0109d6012802b0ade0aa400e8189013a26ecb8e8919131a09d44b280cf052a031472642758ac215bca2689d105d618844e582950c1a3a520f5c33f2e3a24644c6889b02e31f3c451947081cb0ec41d9937301ca0cfc0b881eb139209d448c8297131a1e54163971d279247ec44d42c787660ec49b989c9048e0e1404389c51a5e147c450889d11464b5c446924f0f9e0b1c26e89c702da12043db84c103621d7c164829325020df44e842c7810a01ec44d42978e46270c14b82e313950a5e48c8901010e1b443c986292792228444e88a31152221c43a87cf118e212c25889c484eb039419f81eb05c2263413a82ed139509d623989c3048e1e4c3199321280a2274454924f10962e84159934683d7021c17f8ebd04fa5c9c113802b0ade11620ddc271059505c6072833f010e05c439181eb01b206ec4e141eb81ca0cfc0b881eb05c2246210cc253019649fa0f5c0e5067e05c404381bb85fe09f475e4171810e05c436181eb2ae606ea0f5c0d1010e00ac2b783af0762035c06c89992e4e0bfc10c41bb82e203440f581bb0c720bb448a80df124d0866113846d0ede4d720f5c087005626dc49b80df2e4e0bfc51f822704323af20ddc171010e00ac0f581bb134e5c9c17f80df044e3af451d821981ce1dbc16d836c83d7021c36180d1075e0ec448a80df124e5c7cab841bb82e208541d983b126e606ec4d191970a424c3444e8893261e12044cf41bb81be18ac1d983b126e6021cb9382ff044e3af41388473146e1484986889d249e0d9414982c682e3263406b80df123211cc4e140e587660ec49b9834d010e051404f879f041e224407283a12e8208ec12d8979037605c410c893703d64eac175889f126223041c0944e8433035c4db82eb1aee269a0ddc0870f3e0e8410f972682e3051404f820f010e1e7c44880e512f213ec4e2816b010e1e7c1d0825b07660ec49b9834d02e206ec52f956705d61e4453241bb884a0bac6bb8a5882e324dc21281ea82571b0c19d40fd81ae1fb4b4340e5841e021c1d983b126e60624368802f075a00741d78167037614f424680e502923f047d78fb709424afc3778fcd1b563dda072c02f031200740b3820f07660ec49b9809f0a7a1234043879f0742096c11d8145131225844bf82971222518426e88a1113a25ec446924f090205b4260875f0d76234c4b282711d05021e25f8171010e03941a2821881cb0ecc1d8808726e609d40b88249097e1e340c4812b005e0eb400e83af01ca059c4bc919512fe06ec47388a111ba1b7483d84ef09d236644b2816b08f6570a072c2750256039429d972281cb021c095943905e61c5c1d983b126e605c412484bf01ca552407e89c91092147c45288e681fb04ac0b884bf289a4452072c2490f1a1ae40b587e0810f09d40b88249097e1e340c4812b010e0ebc1d989e112d20b3407e853b13d2147c47388a10fbe237417281930282123427484b70c76039426d86b90eca1db4b7186dc85cb05c409584bf068a5b9213ac4bf0f1a05c4095808704ea278496180fd114227a444682cd207e0d0cb6a80e4859b05c4043816b02da039213ac3b307624dcc25f878d02e208641a2827506f6558a13ac4bf02e20d14523852301f109963a684490e950866095820f813e1e6c0a28717005615bc1d0821d054a0daa0f6c25b074105c6172847b025603f417283e1010e12fc015856f075a0ebc1d883b302e214ec6f081ed120627a448e894304320a9c3c6851f049a) (q (ReplayFast.packedGroup 6 0xd2404f40ad815600bc0438171015a26dc53289d10f3a11c48578a3f10ee2952056c3af010e00bc055841b02e20ec43cb95d3215e109452895c108da039c11083a105e102ae015802f010e039436883b3015a446c05596f722560b0491940ab810e1aa405542c181ca235c3ff8d31202502b6056802b08360f8c1718a26815b00ac017808701ca1b441d783b3222244342bf80ab0d52444c337869911a222dc2e383af01ca0ecc88684a10c224032055c2e314c900ae01580ab05c62994015933b028902ae07283af075a021c87e802f220e167c1d991010da21c94354910b0cde15f43e48698805700ac2b782a501ca0eb401283af21fa00bc88380ab0836007484c845d015a050416083e71d360b960d09494858303941d68171004a15a4143906f075e43f42cf83b322020ec487f8db10836021c36889c10b9a265c45a82c124521ed417582ed02e6027c492829505ca092c510894909fa1faa056c08701ca0eb484c845d076243fc05683af21fa05c40128569050e41bc0328263005e441c2cf83b32202106c36883a3003a3e34092845f0b9a22d43d2803705d60bb474d809f05ca027222fc3ad01ca0ecc8808f8d024a426422e8025075e43f40179107083600741f38e9b08be5254332900b031257dca55445f81ca0eb47c683b32202127c88286650896367222ec0e5010e0ec41d690ff0be202b40b880250ad20a1c83783af21fa00bc883859f07664404055841b0746007451383e71d360464a4a950d20165bcc7c696cb0086294452481250906340a017c0870bbe29241d6808701ca0ecc0179101075e43f405586ef221605c42ef89cb0712106c5138025005615bc2b483b11f1e447424e845d2de605845289623130605cc1e39373048628ec4f685470e4606dc44e89a7050e0aa43db906f0582426222ec45d12ad00be04380ab0dde00bc188445d82e2272c0729490805f021c2ef8a49010e177c05586e90dde03941d683af076644748ef802f2de6136c4ab816928dd00be1d983b102e200bc2b9830b26e60bcc4e580e514a2588c35d817312a102ae0b880e5010e15cc01783b107665cec055830b26e6117488b85df2c4502ae04386d101560394867441b810e178420d845d81ca021c36883ad075e11668079103221e36ac890441b810e138c1a8841b084b0d24242441b82e203941d889cb14a229244ab81730732027c3ca80f9207e14ac28f898314ca4e2452c439992ae292404380e5005e00ac00e82e92cf224c4067898302ce05240628ee08693039441941eb81ca0eb41d78e9b1d3a0f8c3348ea082e307ac0b882ed0692039407c851d2ea50d26072824b2bb105c60f5817112ae091c07295d8841b03941d783e507d244420f5c145013e0ba410681ea841f087c1d0420d82e20ebc1d98d9901ca021c2ef85e112ae29444d38931144e05b412280d7284e020c9c541eb813e021c1748145005615bc152879f02e21b0c1d783b31b320ec4175895714a2269c498816d071609140f59373041e224452c8a65130614a40dc80fc83d70074043879f01ca1584015856f13da2244b398295019e1884776909c82e30d3c0b880870d86468c9758e2b02f20d3c072802b075a00741d8828905da1994186929b019e59dc22a417182e207ac04d8a2683d705c40438e2b075e0ecc6cc80e5075a07ac106828d2b5908360728087075a0ebc1d981a11492588c7c7910d22021bbc1f1911a83d7021c1d883b326e627b499f837306e229947bf898282e305e40728a492b6e05c4abd898282e305e404397272b6e58b2072c34902e207ac072837d267e0d22072c34901ca257412782fd04ae4cf44fa837b1312071c0b080cb040107ae0f581710692083449b824f1bce4cf44fa837b1312071c12881612e520b9e2258200841b0d241be889527aa0d220f5c1710692039499d895c82e305c41738087069207ac07283b3041a243449896f308e2093c3ca892b124e4b7c1718914841b0b9c072820d05da255a106c2ed010e0eccb79847305ce0d240f58a3b05c22944127879525be269a0b8c34904960b9c072817112ae379c99e89ed06f6260c29d820c82e3021c2ef82e30c3a0d24043872501ca1b440b889210f2a51c44ca88a882e305c41a442e787320b9a1e4c46d08fd0e6607a864906920e540f583e108360bc2173c6490692093c99e82fd06f60b9c17083490f2656fc454884b049e021c3cb802b0ade0a941e493cb0e2e0e6431586a92b920f2a1e4c349049e07ac07280870766250c4c896f30132279407392df13b90b9e015856f05ce247423189108773214c3df860d037d0e166ae808686930d241a7c0871aba027a1a4c48501ca255c04f82e9121a051449e834912864dfc6c58939289a25721a4c48501ca255c04f808705d224340a2893d01ae18ac3cf820f11222574a03893885cf1c8c0f580e5010e0ecc486892712625bccb3a9405125624649f4937083d707ac23d81eb05d2027c1278a1f25ca25c417e933d13b20df49418a2e83d703940f58949124a0b940a2809f132e0bac9e28a2685cb287c492824d267a0b9403d92e506fa25c451781610a764aaa172c92504961e542a682e7114628743e787231136265a0f5c08703d6138c5b441eb81ca2434126847912ae1e44b3888a30f9e231c9e2893d0e4605144a5974d233a4cf2072c1eb01ca) (ReplayFast.packedGroup 6 0x9ac31090ad0c1a0eba053c5630ae2029c135848505fa04b414a802f072e12d415f95e3215a02fc065872905e211e42388669088e557c855909f21420f8c4fc8d85124504b60158397005e14ac4ef402f8056121425a802f25ae274a017c02f090a0bf41358295215204b422490ac825b09ac24282fd052a3fa4136908d03ae0e5c2ba802d1dda183c0ff8f830246114466d909f0bca4292017c02b090a0e5c25a82fd005209ac00d802f12d6259c14a8707101e260409683b31dd904b638387892e1204b49d0402f805612141cb84b505fa0c944e98295036e00ba192c48525ad00be9d48837106a20c43f3881111d25a1c1c2891f141e11dc5d089fe805709b41358365038e00bc1cb802b01fb14bc07e402b84da09ac1b281c7098202fc192802b072e0d9c37f802f090a1354176848c89ab093c9d044c18a060c96136826b06ca071c2428563005215c400d80cf014e578a07ec4fb12f900ae136826b06ca06c40e384d5005e12141cb84b505fa0e2c01482690036282c4de896b0a52130448f80cf0056031407e8f09064a3c92260c4b504da09ac1b281c712d60e5c0178a0b0a5213544de83670dfe12141348503089a13042428397096a09ac27f90ad0c1a0bb450744ff896a0bf42428397071609b416182ed141e1e14306873921aa13fc4744503890a158c2b8826b0aaa578a242c397096a09b4135837d07021214683896a872f12d4136826b142e0e5c1b7837b13e6341c4c34193832621121cbc26d04d60bf4281829513e60d940e38397126a00b4134801b061e0c44b698167012e1f6437782908a0712d450b826d04d209ac833908d212e0c744e784fd2592299c1a2895a872f09b41cb89cf09fa5b421cbc2fd096a09ac50b839713e60dbc14a826d211a09a4833831d212d0e5e25a8a1704960bf406b80f5071609b4014826904d6006c1b284d5038e06c44e780cf130e0dec0628f091e4a0c741928d1b072d14063c496511aae243a27fc327115d13f613682691d7913ee292897689ab09b4134826b06ce0d943b6945a8983419c7eb82af20f112f617e826904d60a541bb9066896b09b418884812d5d12ce12a93d286a3259c062891a85fb0d4417082fc890359e41368d5d2d460c3a231c17b265911763c8862926264f7a17ec4b306a21174240824f08c60bf448d4481849e5014451879106a24cf42318481118e1f3c134862923b2194c03d85bb05211176259835108ba0b7c48f89ff096a18a4126879104d6501499088a30c0e1f3c9b080bf27bd12d61a8845d05c611fc16f84b3123e27fc25a84bd1426178413484bf88220a4225ec629049a1e44135925d111e4c8445184190c0e18343e78a1727be02fc062936112d6100cbb144b586a20b7c4a2809b08ba27fc13482910b76103c42f81ab140a0584296896a89670d44171892f06a20b8c16f8463141e093423e933c8963147c502448188ba1202257c7892d050ebe507879514c627ac2b185710c4209ac4c095e30a5e0eba246c48d1302298c5a08a56891b1e4c306898714ba06e467a448b86de0dec4b34485942e0ddc4e9448186de276a23eca0f06de27aa231c26d04d60d941b382290ede5962230c22f05b9117e125964488bb03c4322965886db048c66c435188ba0d441b6933d132511761b6824f13251166314824f1cb5109633282f08837045406743b385da033a1a8c36d13260dbc1be898f06a226ca1d7c0bf2aa90e8e2f0829086db0e644c5836d12760e8c4d58343075e0eb613685630ae209ac18782eb2012425c1d682af0c4243ea1d1c39913160ebc136802904d2006c3cf82e9122622444af80cf018a3c24794831d1e490e661368269066e0cd43b2820e86db0ebc1d1836d131e34dc1d889b312be1c1c0db82e912260ecc3f388f107320ee63c2860d0e690ece0628d9e876309b40b0830e875f0db44c7826d06220c3c1d689b306f2257cb3c96ae875b513469b96a287471a24136831087330bac4d243858f0a5d6a1b6c26d04d60d9410e83670ec60e82017c1d3005d0d46136826b259d0d3e31f82dc86931cf43aa873a85f71db43b2975706d10bde3c68e1c83271ae40b587df104623740c994350dba0b060a0946a84f709ec2a982f6841b0f942c4803b063a37d450041eb898a4d4a0b8c36906ca05163008a4482231b9c376877e81cf154417d40e5aa1e044490f806900ce216a056d35301575c2c9af4087808a021a04fc6bf0b71021e93583bc805f09b4135872106d900ae120823f123d00960128ea507ce44e2012c3e507c63ab200ec02f010e0094271802b010e00941a88349013e02ac00e80e5015a24ac49487912cf205b481f8910815b021c01283510692027c0a2801d01ca1e449e289a1133e59e40b6903f12c100961a48145015600740568025124a4f144cb40ad86920d3c015c349005500960438349013e1e7c055801d01ca1e44124940511461f3c463802510a60ee41e58653126e181c2dd86a9137e59ca055c2e901cd021636182ee805f021407280870da20eb41d7828f08b100ae04f801d028a24f49e282e9121900961268083281e4e4200ec01d004a4cec04f83850731009600e80e51c7e121200ec02b005e021c20d8171004a00741d980ab015a1aa44db8a2f14ca27441068471147e21dc23e8a552de602740f540ad883602b42128a2681cf))) (q (ReplayFast.packedGroup 6 0x89411682070ee21da4aa747298282018a07bc05d00be03da393c66f0ce2378caa98da28d77125c33d87110e99130e35d940d0e46130c33a880526b119063ba87670c8218f438486f68e471aec925420f85f655c419c8763041d198e3cf820f2c05196633186588c373da415690ca8c2b185430d84768e17185c30f85708e131aac35184768e071ef4a5746ff831a4bda36fc58d008e128497e46dba9a60c2a36ac2c90eba4e6a362c09b13a91af606288fa8d6f0ad483246b58fca5a1a359c29524a11a9e2c786208d2b01d465f45d78bae174423b46918a524c122eec4e30bb91a3606293408ce71304101465f8aea080a329c251255e0802328c0ef006119361bd92d68c7314fc29a9203257a1dfa318c24d2b8918be12692888c5b5134178461980f200c2308d245140116be2d796608c1f22f49ac45ef85160b7200ec01d0d4d041600e81048bcb007467345cd803a5ada2e3c01d2d4d169600e86c483a300740e84577803a38ea2bac01d27ad15ce00e86188ae3007435e456f803a510a2b4c01d2cb5158600e93788ab300746bd4557803a56ea2aac01d2b8d154600e95508a8b00749dd4023803a008a299c01d2b3d149e00e955c8a4b0074abb4507803a32b2281c01d19d5140600e947689ff0074a3444fb803a4e7227bc01d2441135600e9278898300749f744bd803a4b2a25ac01d11f112c600e9260891b0074929448b803a490a242c01d23ed120600e91f488fb00748fc4031803a00c223bc01d0aed109e2e29482884b09b413492c887670abc15d8f068763161447543af9dd60ad47ea43ada0da0ab4785439980823bfa1cbc22b103109861218260870b0ddc1c2438b8c563f2a1b2c24f246d03b6076951a86b71644b1b43518f2a56fa19ec6832db10c9e38a94c4864b16246ca42c38b1a3f6a12fc581172d06f60be95f883271e54b07412d803a0afc17e92ec825309349b540fd872a2b82016c78f29dd00ae1f38862803709ac17e802b052a00b400d86690cca42acaf180bf022a11e423884472abe427c85083e312465c8450d401b84d600b417e802b052a3fa4134906701fa03d400d80cb2bc611cc23d84450232557c84f8e8b2142163402e91fc80570bf415f8129025a0bc4015944d003504b6175802b0cca04a4135826d259e00b4af180bf12360bf44e987951b0904a6136826b00564b3c09489eb0f220bf4315801b019600b47768651119a212c19241298036032c094802d837a0bf414a819301ea006c134826b01963bb42a2812d08e611ec21c84452abe3c4c01682b70b1a3c5408c961b07ca5632016c01b005614ec44481c903ae1c942ba826d005a09ac7f28fef1fea14cc24b8ff0837b0bf40de862b0326006c136826b00564b3c1c58269019614ec4448eed0a8a0724239847b0f22279c4ed89d70ca2037c46588c3107e493c9df93251742278c15582b1067a3bbc77f89b909ee0c9c9e641bd832609b4135802b259e06f4174847c837b0bb40c9c19306de0b0c01580fd0f32006c0de8a0b0c3a48f20dec2c301fa006c015826b0c3a14ec2588752832709b4135802b259e064c12f89ee832709b4135802b259e064c0de894085870bac07e419381fa09b4135802b259e064c3c782eb13a5064e1a8826d04d600ac967891b01fa064c16189b886a3006c136826b00564b3c1a2944d13a50b0e136826b00564b3c134833d13c609143cc801b1122274c4a989de832709b4135802b259e246c12280fd06860bac4e98193073903f6015801b289a03f2139c3451065097e015826d0d520c420dec3b10035029e07a80a6805f18ac72d401b805e09b4135802b259e0bf4014826900360a544b381bd04be0ab41578273019e246caf18f0901ae0b0c33289eb0f224e62139c2ed04da09ac01592cf12ce09b4135802b259e09cc17e826d04d600ac967938d13d5097e0de82fd052a00a4134801b1fae0b0c20d825e864b50ec139c2e913a5097e136826b00564b3c4b38eed2bc63bcc1a8861d13d60ba49b489d2837b09b4135802b259e0bf414a8967048600a400d837b05560ac415989d3090227bc3c682e9019e246c78193af0c3a27aa07ec2fd014f0afc178402f84da09ac01592cf05fa029c07e89d3091600bca1d8841249e2e8423989da81fb09b4135802b259e0bf4014801b05d2033c48d8eed01fa0bac4f540a7814e0ba40de80a7022a09ac17682fd1dda097c507862b0f2211cc4ff880d1741097e13583751dda090c0db943b108220c41ad875d08e60bf4a1d8841249e2e841768e5b147106f6053802b037a0dbcb0a896a837b09ac136908d04d2419c016801b212e0c744b1830f2592059a053c26b00560bf4014801b019e3bb401780a7121e03f44c081290c3a04b613596291ff104a6015826b0c3a578a07ec62b0f22203493240a784da09a4135837520ce423478880c5123e0e6448b831d075900be00d8029019e09b4135802b259e0bf415f839509161094af1402b85fa09b4014825f04d6006c25a8397090a00ac01780a7025a033c77680fd064a0d9427887890a020a5425e87071082210c8468fe91e22493c41888c1007e2e849d4835b0e6a23f44b98215025206f46a38429059209cc851862f084d04b6053802f00560e5c17e8365052a0bb409643658a5e259a192c52f12d504b6053802b090a0e5c25a85630ae2) (q (ReplayFast.packedGroup 6 0x34a42c4869f008a12b439284f52605054e11b86d102de036c3b4877703ba018437d81530afe06840528045287d077637781dc846f036c3b487770fae526a119cce5008247aa112cc6702dd07760018a31046608943bb853f1bd214f40b081a882df1efc6a887e9090d036e06d8cd501b608dc66481dd172205ba11bc23701b6000c518854108a213949528cb308121ca4956423783ba036c0b7823707de1bbc0a085ed198a0ae466e4237846e1b440ee80db0ed21ddc67086f50812332421195092aa632d439d92408847036c67081dd19a6122433786fc846f150427386d103ba036c0b792ad2a12334c21186ef1006338466484890cde08da211c6d103ba036c0b787690eee018437a81530f624ed40238cc883bb036c2a083e108461f840ee84e5255a1bbc0a080630fd232ca211c0db19aa0f843b485410eee173c3e684232bd6139c37a88032559173e06d8ce107c205bc2a08cc90b9e5424669848909ca19bc36887528b9f0f841198541044a069427340db8dbe0f843f080db02de00e40018a310ed215043bb84e509ce1b4437a92ad0e92542440187b50b1621a43fd88b30e4e1a6434d85cf1b921cb462845cf87ca173a393c7270cde0f946fb46df82de10565c887ea82a319bc36f40db82de1efc06d87611722379206dc0031462112c06d81510f7e050439a87a500c633da0a8c003146208cc11281a503ba110c0a843ef844a08cc0d2816f082a4a9403080a50da2054c3aa41dd8a820f84273876082a305bc5c8816f01b637946908415031a05420b7cd5f1972036c119822507de05bc0a0818d034a361c3688d510fc601843a486ef1aaa35c41f281dd248105be1f786d1197234440b787ed00c21d2437788031aaa35c46a881dd09420f94b0543ef8eee1fbc030874907de3444a84840f2bd51fbe1198541044a1fb40d284e88fdb32e406d81530b76000c518814100c633a42288d510b921e9436c8d708fd71fa43f58003089228c23f5c00314621fac2218cf68fd7000c51882bb088637c23f4c003089628c23f1cd510afe0fa494c8d5b2a2e554c6b887c91a891f866af80031462112c2248d01057638b23b0ccd5000628c43b0806107d2110c6f247618f7e1d8237eccb9199208de02387e0845b150429f87e282df356ca848d1081ef00e49da40db846e08cc112822d0dfa05040d280db07c203da06dc22504661bf40a081a5046e08b406d80f78fae36f206dc22504661bf40a081a5046e1504116853f1b7a100c6da80db082a371495286d101ed036e0a0806101b605ba37ecd49198600e411b82330a8208941168d191b7a1fa427284e907c206243f68db50fd637140a887491b72540c2bc87f91ac1054603081510dfa53b23f6cd19000628c4401845100c633c23f5d5091b760f8465d47e99a3254246dd80390da21fa43778749100637146dc8db50cde0f94b0847e98072000c518806100c6054c67893b508a20fa46da47c98b124bea3b8c5d508ed12266708cd30942332207bd2410cda19bc2488dba81b7089411981a501b6054ca8b8541008a15fc07b8cd319aa128c27384e907c21f2207bc045044a08cc0d281530a8203dc1f4848909d21b4493d88bb0f82215c04588df031a128c6dd4489846e08cc112822d1b7a384424495788ec30f843b087711bf11f8666491eb19c11f362a0854310020fc42ad8ca68f7f000c2218a308dfb1bf43df47c98da24fcc1de47bf80721f323dec57f1b8d1ede01382a68f6b33846f983e51c091ea6915887f18f91dc666a83e51bc91d862a085432d711d262a0854307fa5ae239ec58b2c0d077633786711ab6554c6a2400380061cf43d4815104e20774a1b873d03ba000c3b08541255a026c35484e483bb1cf400187610a821aa427440038e7a1dc43d487bf046601843a482370a82089411685431bca36f400187b7011e026c1ec8d5f1bf20f8c63340038f7a07743a480030ed2089429f87b48f7f08dc1198225045a37946de87a519a91ef63d487690eee1bea3d4c7710e921ea46f294d51abd07763a4800303b91ede3a480032a851ed61a283a12c111dc63b0851d0ee21da4222874e8f6352642cc82330a82089490484e700a606923d4c7350e791d263b887610ed214743a4874e8f4b018470581508e931cf4a8b87490f521d8439e95170e92373c001851d0ed2089411684a91a520e84b1c853f0a3e14b45bf836f16e11d26222849b1b92354415b844d19ed1cf63b487710a3a1d8439e87488ec3000c3d2876116911e9628f853f0a5a14ac5d2473d8f4a1edc3d895090f6a12ac39e47b59a7212a43da47b7893a126c3dac4451be51ec671184a70f5311146f147a5800614743b887690ec21d345a44761800614fc29794d68e7b1cf4695475580864ed220ac233044a1bbc95292cd082a06923a9c5891a691cf60528d39093a129c6948d210812108a39dc66d0cde19c49508da68e6b1bbc20792cc800708b428e8225040e1cd405f88890a7e150c001852b0a3e321c39c824d01b24f1c3c68795193e59e462f4003845a14741128207040a1cd400188890e7614845698543190a03641168225040e02fc3b4889118b20d4445187cf0ca91cee3b4853f192a0df44488c528007542429f8dcf088e10ec2268dc91b96376c24d84f300063254671872b1b420c346ee4739959a14ac56b47358a3a) (ReplayFast.packedGroup 6 0x6aa370c78b0dc125962c4858d2a0a41924b1c1630a4d25863ba87670ded257e366853292bb1c6c38f85e48de715c4379495b906a380a4abd3852399255633f862092a74bd437a86c3050d254636c8ffa8d3f1e7c34f494f8c3e185c3634759975a1d645e3494b8ab612ea393c79f0e4d252600183dc928f094c1014943aa3a0884a588565097525062c0920c927f1b1c0a9493d8e121bd249ac9351cae0fa47ab493b8ace4a2a49cced1230a0fa48e649378f2e086a41bc58d106d24d67a38f4f07ce3952499c4a90e7524c639d84ad257d24be55d8a79067e2aa2496d3c10d9211da348c7830d2124ae27790af09cd22e645c8c6487a30f442dc4631849a18c43ad8dc292532aec56883411551249ead98e588e731ce428f852115a524961248a72924714ac96047038afa1b6438148af915e3b42490c4e70f2e42ba48fcf530db23d3a48ec4152515246e62a8b3d067e303248ccc9b0a5e2e7248bc52b1755245625684ab23011b1e36586c708ed244e0e8851892230a9c2b6830a8bff17fc0a941918322496a487d05520620f8c81d490d9cee41541f49030921717e423b4909a0623dd42549052920f0e0459547b1844208bc3d881a4920718fc26a88db054d240604c954a91ff19fc3108099116123f605b80f291f710bc27648f997020dd460f48f1a1ee455c36c915a91df2ed419f8afe91d31b6489e48e187d23a4246bced91c7a3ae41f18ec0852f3a3446b82971d1d235e1f183e51d2515e62bc90fa91a315c437a48cd818a2de2464c199033e0372433c02510ce44ba461cf612ade3d2a45fcaaf06ee2b0244ac8950eda0bba45ec0b302e20a8245dc0b1019d22e65ff8343165522c64318620915f06347e448ad84e232f422883310cfe11da2bcc57922c5226e0c68ae6912b1aa43cb874a911708a41108204910f1db43b186f490a7221c4298b78910f0df41bd8b8e83fb07f40fb80dc910b22141be837b173d221662c838116f922067ec8fe109363f7243dd2951df5061e0c380dc90cf450c1f48ea690c715c4119486180925384a1584810cb521763a184c090b72a241c08ac690a70e0462348458afe37f2421d02507d239ba41cd55b0a0520de2548d2c906b066c0d180dc905b2f0457a834517a520a674195ec904f52fc37c85950ae1209678086d91e0920866268bf506862c8240ec57501b920660998030820f044c08380dc90231204917480f954e2b141a08ab6901b11f426d4809813208ca402c0bd006120062e3851284232fec58682108ff3313419f8c088feb162c5cb47eb8fd61fd47ac82ad21751fd615782bb1e29144628883968f53171c28c415586c60aa201ec12503c200f43d487d502a91fbe15c87ed856e3d8a218c1d1086202f23f5cef720820ad47f647e98a5e14845c447e3839e072c01847e19d520f9489f47d7a83650923e6c36f267d1f26110937a8f7f0e440bc80dc81c303ac070847e8f7b534c28647b5872605ec128853f243a069404985748f63056c0b1812c841f0bfc10741eb87e207aa3d7c58d27b51e9609682dc8eff0b3c05d477780e601bc06e45799f46451475787770af21fe412f90268eef017c1f3818d006e022a3b4c35d01b91d869648753885e12523a4c1f301b91cee39d87491f8a129c7d54749893612747d9473babbe3f3a39ac7170e991ca605c80dc8e4f1b0c37a46fd8e0e0de49fc46df84aa515234fc6c109ba1bea26cc3fb0822136234ad5fd1ced122635786810cee19e42444681ac8e1aba001c0030d2916be00185ae8ce7000c339465980061962072c00301c9044600181108cff000cb81467180065bb232dc0032e2917b600188088b9f000cabe456980065a4a2a1c0032d750436001810c8a83000cb2f453f800615a227bc0032b0913d6001867e8983000cb4444bb8006397a10dc003043512e600192188963000c68b44898006196a243c0031c4d114600186808867000ca294423800613da20ac00328ad0fbe00184c0874b000c9de42f98006495a146c00310b508e600188be846f000c94f4233800612c2116c00324050896001907083bb000c90f416f80062172004c0030011054e001877e81bb000c11c40db84a2594a052cd73086a4d2a032c5710ded018e801831d1fbd018600182690e7e1d0c30b929f08ed000e03180650fc2150c2a080db00060f84a79816f0ed21ddc0528061008a0f8c27392cd03121bd4a8b8df70946049464e87bc80cb1f8400183e101b615040d084e680c7000c1f080db0a8619a425c400382de036c03281dd082603747088003094608946af4003800628c4031844b1a01037603280db03ba104c03083fb1bf205bc03d95172a12554c7188d2b1b5212b406e81530ce2213c920881728b237b20eec0650822036a032c0650a82139420a8d5e82a705bca8b95531c621f246d44065846e0624368816f01b6000c51887690eee054c37b81a100ca077494c85850b12112472241dd82de34e4250866f0fd208ca032c0db046e1ddc3b481530dee068437a81890da2150c2a094f302de0e9429f81dd2aa6124c248811d004e19b42b6828d08660be469c8d191a4608b46898d250fd2099c18e806519ca12ec02083ee85f3150c2a080db29e605bc1d28045248238146e28daf1b1a38343f48267063a019468682f907df028c3d741dd82de000c518853f1c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf49834cad81060934942925a966b311c59a833f180d23ce3c488f295db0df45764ca7966a0df458f49b3938226ca652c0bb08a925ee4bd8c50993b1e1c45c4c8f87ca443a59bc6b9166d183e3079544990f2b141a28a7498fb031407ec0fd16c22b8c1a18b82965f31bc5978345187931d6334829098d30e041bd88b8917f22fc1be8ac106de2ad2422c37706fa306a073c3bb01ce21125a0c24d048629aa4e3d105172240424d0c9a11682271a62fd009172243d258ecb1d16560ddc58848e1a18223848584c518622544418c47e18fc244d230cc0bd0aaa1862614d2b3074a49f2611c59f01ed2e9685a8ba4983b0f7c20b47a184b21e841d04c0984b2155a5a4c26b16910a36135804f01663624240828c980b088497f4bff8f2e58fa5fdc5ab12912fd661487cd18890a7e14f82dc97df19143d580f12cad2f1e06b92848a23144406e4bb5896211da5d6c6c706752e9621783d719f216cc19d4b9fa87a0e1a5c4c2bb1e952dfe3228b7e955f1b041ee49af955e26bc15c82af214d2abe5579056970f47346ea8ed096ff03c416e4a59853a296258ec37d06de2c725bbd28d043a4a025b9c1530b5e1b3a5b8c01f03aa1dda5b5c0152d3d2da636383369693299c38446b79e0a1adc7fd4b4185660ae47f34b338c1a2d3a533c5fd0c0208b24d5c7531ae504be1078286820f542cab68131025e041c9fd49a1935640524cfc99f14ce268480a4b2d9de22c3e1588fe6961b04dc1854b0580a6599a4cfca67133e5b3a57ac847118e2aa2570cca501b24c5a56bc2d32afd2abe7f982b320412aa6306864e94d318ac1e54a679e52402415d90fa84b7096c3cf83a0939314b429589c894cb0204ae74a639f5a3efc24d8fc694c30adc7b34a5fabca458a51dc56d1475295e07c8c3c8fdf147c2958c748fdb1fb452b87ee94bb012414487a494b73dccb004a59825a0d3a52bc2bd064119d682486752005285e2c591d693733bb44dc4a15826e12d21c8c7430e7e0e42499c227142924c60e8851a826f04dc50b48f996e623e231bc6370b711cee498873b095624ca338c5950cfe1cfc31045118a2219c23e9c7d328cd17fe3cb86f48bf717ec2ff4a55803608ca523c047148d294e3cb88d0927f1e5c3a64391872224fa402c5751009077e7af81df1f8d29461ae95290615293e3008110949b1b0c27f4a4b8e122582524c52d0a562e3a523c03f00863b92521c6a9000d28fe24d91ba8de71e5c3794a3d8c5656a251dc55f0c4127fe63189ff183d285610f8200928700e443440618c3e0182346c37b0d1900de252803681cb1044072410d815e04322bbc01b0aed14fe128853e92030b644a1483985da240238dc65710711b6e33e86da8bdf19142f744278f16109a2a2c6cd0a890c2638d8a1482fb05f41844a3982f256da39ac79b0e691a163c692c28c2b006c30a40ed82ee03b21b0c68506c128de2039588946702540488a31803600c211bc271046d28be1289662821b007c0864a2d86f63b1227fd54109fd1d562d08754944f15d4a154a21a302461c2558fac943f0ce4aa084849267127c499917e943b1e346324561aa82158250dc34506822c3a50bc13b01b9285618383668a03006c2804a138f3a1bd2508c35f061d283e0ad81a8941711f426b42a981720aa2498d2bf12624b7439d4671882a19c2502c78721161522500c11702120372496c92d02a527fe1bc974493fb1e643a746f38ae21bcc39f815293f30a4caf849818e2e26024fac76f0e9d15ce2b9889493e705740b2803093e3058c0ad80308ae715cc35f82ee8c6b18d431b870928c908de65e823693df30741ba8b7c93db006c1038209009615d24f5c1d10a2927a677f82b11fe9279e15b82ab1e3500f624f803c93cb43dc80782b71e5d278e1af93a493a752d44e9436186c204ec18549e19e524024156909693bf42a479f82ad204527762ca86ae93b73cdc7a28f3b02a23bca4ecc3ff013d275e78b888493a7352c67982ad1b1d27462978b86939f00240b3418785f2061a4e6c2ff26dd0f4636483d09397426479582ad201526f64de82b9137a0abc85549b3936639f23f4c7e92b2e2e3a4e4c51f17490f7e03a817b07bd26ce4d98e94938f425c80482af21f50eb61d68fe2938b0abc15d8f1c93871bd4a4c86fa9383270473582b31cdd270615782b91d1526f6b1e8ff693770024a8549b9abc63c7c15882b71ff126de15d82bd20351fbe77e87ef1e790ec602f83b092cf156c2b386ae8dff259c2ab4037806e1bfa4d9c2ab1d5d26beac790c29357427415590fa934f216490a49a5890200c400481a8930b18041514983930626145b583771709268e30081528fdb45643f6905693430adc799499f85720aec7944999984a1f3461e49979e020ad47fb499598561f346234993a2763abc1f49162932324d414b82b511ad263e49a88d7131b0af4433476987221da24c5ce77057639623b4c1850ed248c24c4d62513120ad4b1a49899de20abc78749878b521b3a4b1c25712c64b424c2c36f06fa2dda4c1c37b07020dd4611497f92fe311c1bb8c1893031e643a5497f86fa0dbc615497d92f22ccc5828341163d25ee342831092f354ac19f8345180925de6348b2c92e72f145d08c4892e3014cb2e44cf899e054a4b6c60508ed088e1118231034925ae05c82a692d3163c4aa4967809e) (ReplayFast.packedGroup 6 0xa0423b830913b61b7422f8b750a5a2e4a402c6250c4e22aa1b0d63f14761e8c17883930522367c16a82d70d9e054c18c831106c2232229fd2ab23ca14fa18fcad71b4d07ee2c7877083cb113422481e500360c7c16f8319062204cc0fd8a3b100a55b45cf4805912209549dc8765123e314218fc2f1089a1114237844903ca0f8400d831906220c7c2c785d508260fe414588052ada246430b8477060e0f341c3491988b60e1a402c43d06320c440998607003659948f091e50f4a01e42fc845b1b722eb4a7c8725047628fc4f08b0f02a20d141a08b08863f0c44178844d088a10e4237844903ca0f84303801b063e576c04a82911b3e09c414082cf0f7a28fc48c86170c3e11dc18486dd08bd0c7e18c831102660bc42268445087211bc22481e507c2181c00d966523c220141488091146636e405e823b05360c7c39293892d9a28fc0a889cb161d0c7e18c8607003628ec22d8c511b1e279c51f89e1161e58c41e08345063d2a164ed86dd0a4107ee30b861f03f527a69a5871528160f324f3cd5b0abe4a524f0cc492e863152290cc9f175614845d149df87f201e24e5c9df2db9247eb328533030203246dc48ef868a2baa412c8ef17951b764128b91123e272a0fdd28d043e1e6c1c68735058e02844f041e583ca0c641888133071a07ec1f084490806103c2268db10dba185c30f87350f364a3416380a1043e27862a885688dbb0b7cb1f812f0dba317c4e58b9116591b764ed86dd104a277e5c8891e93b7279c4f489de825f17e440d88d9003e04ba4ebc42f09d10d9eb1d83671305271e113822f1a1520061b78b6e83cb11340f2443d858e552a0f2c439081e100c224846f03f60f84303801b06320c446d8956d04e2206c6d182f10f7a0a0448c87250c2e187c4008477060e276c21e8c5f138e35d40f28833150910f607e8b0b0a4610f248cc3110f7a28ec628934b1232275c62f491993c203f436e8ae70a5a24624f0c0fd155a0844634933493b72dd44f08b9313b603145564b0f95a2325c6928c8292b32f846188c9b1b16325a35dd6131cdd07ee0fd84e90036513451d831905be059435d80c9288225644af8c508d7713a40fd831911221d940ae86ba923f23a415b891e904b20945968c5e8d7711241fb84b323ca1aec26d41fb889a07ec104815d23c2599400d82f1087220146d8443d961e271a0fdc53b1476114c21e84e900360c64188951905e207ec0ae8d8f0ade0c2c68c829b1a891aee9548a3b0f361aea6dcc575040d36d614082dc950b2a145714db1882257ca402c2cf04fe201264fc52f0a46327a6d7c5f70d4d368e2088da29b13477c8854b0f93ce20924a8c9e1056e2c3a474c8e922712096412895105623624814495192a23fda6d5c7ab05e136a62fc95592749369e3db815288bf315c64b8ad119062dd422f4da3881e367a6d0c8ed042a3df25a0c2491681367e1488d9584fa0bc24f3c9e713bd363e13e842e99d71d946754d8d87f211b2543c24d150d362636c902496cb2d945ce834116f933a66748ed69b0f0a2c6bed2f3050d054680791252206054488b4d7b850e0a426bacef11e6a3cac0a88f2c8d8f05e436385509ae30a2c2174c1d983a06b26b3c5550359357e142833a96c3495497882dc817b071405e4a85a82e2d9c5b0836515092e4e5488b83174e117c5c944a59f8e472c25291b49ab754540e48d2e995732ac89a4d2d895634b200cc019270d144626484c70a21355e8b3935920f935560e8851a9aa301b41fd8cce982b55b460a8a0a9a93129ca6a4d478b4a50522a0c73f0e8615026a2c16508fa07d269cc22908d9302e3ae931c9233505c60549178486153236ec9190a5a245a27ac78d0db9133e27a84ce8553081c93f82a898d731ac6384317892a344c18b4d3581de0a1a698c1f516d534be94a95150ace1ea2696c4a71f2d0806114822104012b3663f8acd18a6117c6484d2b8f1a1e1c3c88ca08ca303ac3284d298cfe58840a94d25849a5d0a163c767058d348e09b85689a433a94b13912e81431d940504d1ba092128482c41f583f607d406e44cfa552142c2678d129a3307d40b280dd1a1702f423e4cfb99f612846854d1789161d32688cc591932321422f8ad29a0f524c28a4cf59a0e33d46884d1389ea4a52686d1c31a1928fe51f91709a235a3c81c4d0da2f612748c84d07a0be5a348194d03a3a6462425091bc99d3585c759849d1d75302e6058521182128fe51f84a719d128fe51f918698d714846354cf78eca33da680c1c90a2933f621c83c899ef1db43ba892c99eb129c24d905099e34074a748fe899d71db43ba8779125933a624e91768f7b1ef46b94ce7a0463dbc0f08ef298570dd41c08c2a99cb0dcc99f4ccd80363332671d26f235245b41f391908f6f18041af87b70ad1146e2e3851a99c332ec94d4a0d807601745064cdd854602ec150856d004e52a266dcb6306822e3235ec24d0d7933668fd9472891f0eac24784768e4335cc390850c99ab122c3a54cd38d8e4d7a666ccbb2b6d33260b08652998b120494d4729816e1ca2661c7b105b932fe00c8e3299770334064848099730664576c4f727f5241e4838aed15c5241e1bd890697d70d0c5f5446188c204aa607cc0f067e315a647ce9f191e440a65ac8d7052e0abc3ab4aaf8d7e2aba173c2e7040923364668ab69967)) (q (ReplayFast.packedGroup 6 0x3d041588ff68d77586c35d82ad056e3a2a4c6d27d08a92596277955709d1258e14989b892970c7cb7e494781124a1c6e04935854a0a843008e0891f3180415248eba3ca49fc2e748ad8b8a23e20efc8ad1dce077a456cf9d1e7a07848aa47a9972239ba2dacb0f18ca0e045c144c9804e0c141e643679266173c49984328463025c277402b8fd6265c01582cc84570c9cb1f87a881c7132448e40978b6a025c071822b04624a6a115c0e3019608aa12bc4fb035108ae071816106ce095c04b82e101c60bb4b2487c9035605ec20784e50de21bbca2a847304550d9e04b811501c605841b345018a0207d21b3c0e3255e251c22184372baa095c17080e32402515414894d906cd16d60b080e28aab346c818415182ea283a071c15101c633fa0a8c119022a038c0d585b5115a095c92387d902a20fe45b7415181c6095c17081ad03560bb40a8816318be23aa0a8c47b0b6a038c174825705c206b40bc924703560bb40b1801b06221254475858f089210e451f855508b6278c392893f02a2482cada8d6d29aa349c8bb45b5822a038c0d58257035a05e492387d905c211ec49a8c310b6924d612b894b2d4916d623d80e305d2095c17081ad02f2491c3ec8c0505da0a4425d85670b6a247447584492c7e1c946f48061147e3b3c0a8c61902a123ae07187ec91c316bc1ee46e191c2230a1cbd2c50dc1055605c83970c020552071c09701c5206eb6b923081c7045407147bf8e7e1d0c5b947a7841a0c423b9cc5918220d0464d4619987a30041a08c6e876331ec6238341180d06be4b281ae862b1aa430f86c880ef09a403b8030845748040d2831502ea348caad830a841b1664b5240e38762103c071826b021608342fc94b508e618643d3858f05da0b842e9871b116108361d8840f01c6042c30c87a71aba1bbc08580e30762103c30c87a709c211ccb5c880304ae0b843df822b071e1dcc6a782a319ba15b4a8a9513041a33ec47584a1103523ae6b782bb1c85206e70d82bb1ab108366a78cbd071e2664a6a8d6f23e6350c65b820d1aa51efe0cc88c90b9e02e41b18ad70bd91e9e17696c705c20a8c152838f0172232230cc3b1081e095caf486ef0631169699f8c4287b74cfc62343b181c60a44a8e82e10216095c176847b0762206c00f80b90f7e487425d84e50ace58fc0308bfe87630bb414884731c0e0f6c23d951d04ae03d42d283b1022226141b1835f11920c3a1d8d51d01760624af484e50332290446485cf2bee11541ae876906c6074c6ef853d0aca0a1c02b86190f4e57dc1d8808d17223924455c2bd1cdd0ec61d882bd05723bd21d8c3b11a4240623d3c8ab17221e9c75c48ab9cfa23ac81b461991ae263449a45a58522095ca8e8319033223242e7835d062115a61388cbd24024abc25d43679906069211bc42f1c561392111cbcf184a31b46c58c7081c711ec07182e105d2042c12b82ed1372165400d82231072056c0b1830d046e58fc66886ed0dce22ac1b389d2846f006c2ca86a90d4a1d1c3a1873f259e13949188237052259ecb6385a50b560e5c21c8618846f09c411b8cbd2d420a1c288851316e1088e176859504ae088caf486ed0dce1aa44aa40e388f60bb418c89b901c615a42c785d30dd21bc400d83111156544c51d84490d93006c245893e8ad30c64071888709c226e4148935302c65974224829705da24fc4ed8a3b0fd210e4a1640e393720c640cc82ed288e13942b4828b2cf64d6c36485ab2c7e57ac071844925521c54a0589628ad3042c12b8319052209c465e8009033203744dc84e5088a0bb4a23816306220f6c14b8569050636640e896cc8ad31ef426d87650eea15a4a69844901421fa44ed4c9fa67e2de25ffc95317fe12ea641c0550aa926363a2874102a6132c4c64911817204dc1ae891098d333ac26d4c5f8036165418684390aaa36a422d4c2b98562e3c1bb8b6c986311cc67c45b7859a36741f287ea852f1d5c14b82ad12690f6e03b85b708f611cc1ed48e191c20ab44864bada6a60b745bf95948763219c8b191391d5a0ec48a146718eda1d8c3384bab8eae24d415b88669297252c1484ba3932e0b341f387ea9727159c2af85e31af52dbe5fd8b2da6a60a42587c37d06f62eaa4e2c2bd1e01265eac98997138a564a50bc8690ef6285a492c24f12492c1e1578f2095d71e1c2a64ae7855e427a1dbc57f076d1a4662b8c591576314c3488b7c924b09344924a85815e03ca528ccbf2a151b2e365854293cf2c1c59049e1803a15c42a149cb846e0a1a399c7830e650b6616c88fc93933434681494399460c62413c661104d24f68aa914b1e7a451c01e8f9c923f178437c48ef8cda124236ec4fd0db9173613585cc8ff323bc3fc491981722942485c58b1285240e064944892031e24b40429f81d20a7a47fc229120117be07885ee915b1014582481984da2062261c26b121505ce0b984c291570bb447f48618036218231cc7970c711b76361893c8b9b240cabf457384da22b2244c591091114fe2ca85cc88bf006c2b940ed889a03b2097c9c929bd03b6222844901da079412c928d14760e843b1809b09be0f842078439285a149409743618e72537c29180c518fe50c464a412fac7e0b7c148812f150903b622481e50136137c1f0846f07ee103c17880ed0c0e0d8430b861f00360bc429f8291059e) (q (ReplayFast.packedGroup 6 0x12fc65e82710efa1de40278cff052206840878bad0036027403685b909ce13bc92c86ab091e52325d6c04f02ce043c00c49ed82320684025840b013a019c034801902ce380c19e94970ac6157ca5688031c2e13bc27389ed110e20348d18433175a125a4f6ce1713d92eb66a08d808ed7078c309c4a9008a1daa2a0c5950c2615024b4c58f2c7e0e3c2f146578efa1d9c3ba865712d12dbe14781aa82b309440b081590352295ca2a4673ab5a5b243394a57803632ea32dc2cf05210e3e37886e912d10d86582829082b3071c1c7801b06c2056412881c705cd0d860b0825106c2112ca2a436189c6025c23f81c704a2006c10180c91976196c3e482e301e505660ac815f06c127665f18c99278a2b4a4dfc2d32c3125b64b682bb05723c220e8c1d1092d25b683c82b71e151bceb0686f28f5f11dc26a829e8d071dbc4ec92728b1b179444344f9959a041a269ccf709a5124e110822f03510a6e013801705361e92234c5912a4d0fde0d58ae487eb0fdc85a433d80da0fd404e416fa00e36b45b787fd10ae16348798bad21b61ebc64683e112da3a6427c83e521e243b48708669067a05bc873849b21de112c341416f8b5604d4a5084c50926157c38c96b908d205ba19ecb6f0ffa215c8038bad21b632344b68e9907ca438487684f921e20f843d78dad1f123e1c25484c521de5ae419e84690bda13924b6c9bf21c62dbc3fe8857200e2eb486d8c8d07c21ebc2c690f30fee48ac08c828f21e20f8c87690e100da54344b68f870952131487794f30896115c7078f26937f401c2c690f308761a0e15d8f268b1b111452b90db0b1a425415690068b1b2dbc3fe88570d0643c487689bf200e16346bf84f9191a12a474c83e312da01b487046838bf2199480396c3087211243d78c8d21de27a424d84a907c2439c7c492a90d0624fc9ad4b6fa00e2dbc79382bb21e611145da4b6f96de435a5dacd6121b52dbe80382b916dd2eb680384471e4e0aec22290f2959b067c5664b6f889a43ca566c0971971295e2268f26937f1124877496d9f120464a8648c3925a2382441c5910dde165cb56448b891625b23dac01b0f2e174c2ec8cd48dc318ac9a446918eca26fa2cbc7450e8213045da458b975a1eaa13fc27f05e10f06178838d85aa0a421b0c651119104c62c594c110d103be33283610dc211fc2ca858f01de11342cb8131071a1b84332836108fe10e409882f10f5616542af855b196e0a24a658b7f085e0f0420bc09d00960c621e0c09318a20c44182835f09690e3617886f90ac60a4413f827d059e0e343ec81ab269e27c21c6c3c112fa03f455680c5118504c62ca80ef089a0b7c09883192ada2e7a0e7d4d5230104c616f86650dc2528c2c7855b04b204c4148921b071904c616f86650dc2528c1b084390c3e11fc22485950b1e11342cb85630126023c098825902a219442368767074104c612c847f0df2158c2af855b299611ac0bd921d134a06a409881d1039e02e420b855f092e28fc1e096dd16de53541568f4a882f125c51f895886c3187c332846f087211243da85950b1e1be407786e10b2e157c303841703ca026c0bd86f9249206b40d58d8f047631449a592a9147e221456686911a220d849cf441788de165c2c78a570136220c20b4a578cca16542c786f90dc2079243cc6290c562f623dac6650dc20bc42ca858f0df2156c2cb81e50136486c6c382908dc311ec37046e386620a1a370c61f0b1e046414882e10b2a1be4174809701de19943038473216a5684370885307821694534882c8dc3163c2cb8ece84474a2c51f40ef8cca165c2ca858f01de1b8c22487b510f211ec23982530abe157410c83c119fe1be404b810b02320b8414882a3216a1b844be8d1d0446247451f48798f6a112410484490b2a158c2af8879038a071c05089ed82ca14cc62848798f6a112443c80ee8f6b045407746e385d203ba339cc6b14ad0e363ec84ba81df165433287b5089a112421c80ef05be4ee42ae82a30ac60a24371846f12060e3466c80da871b4ee412a838d0ac600643398227045227b4b86945f067527b62af8c508dc7095423f809113d9146612691f081df19943da944d089a11249dc843904aa0e342ca858f0df2165c2ae855b05220b7c46c80ef08fe30740f240ef8ac6157c237890319ba0a5c07786e30392146468082030ec61dbc68946e3892228fc11140ef8ac6156c68e8287002a03bca2f86e299bb4d4c23583d5091a301e0b280548f6b19942ca85630ab6113421c82f1180e337465b847f0f5603c4a6587b5013a059418c4cdd8cca16542c786f901360792603c4390b2a163c37c85970ac6156c14882cf05ae09fc16a8c0724ee1ed40f24c07852209f413f8563180e1ed41e086e112f932de0488cb699b3023c27d4cb780da1eac23f46138f32164439f86130cae21745da4ca390ea4cca641ce832ae21c7c142876318bf257436e4c319146085c9984937926e1c4438985e501090d8e66c865482ab173c1b181550bfa377a5cfcb9f0fd90e2eae5838a984b0e2c991943a93ff27fc5c0480d8d822032340c5910d0130468818b91201d27d63b389f4980f11fc2368c01a93a2cb25ffd1fb01fd218e2c788632cf52dc61358481054e0a94096865a96df42c4a6a8ff28ea71d4c3de4a0f8a760822079c06701e522b64568b7493c7) (ReplayFast.packedGroup 6 0x59e449a81fd061a19cc2a9875711b70ae40f84553966a0df4653885d1879044e11a82870976044c4a640f785221b44641959929ba40842a9915701ee3aa2422c845185a0dbc627486781b2307242eca632d920634948481d84d60a9414087088fd31b740598cdf0cb60a9236ec23504d61b7453386eb0bca13041698a448dbb5ab42c88cdf0b9a08d4649952d11b6087411489bb128517f61a08b62887f14f421f89308b9b025c05993510b9904be09785230a5a14bc64a45cd8b9a250c04b80b30bfa50ac2e68cdf054a164432d45fd8b9a337c64980b3019a2dc4182830e8b9b08d4059826b0d5617f41288cbb02b205842e681a9149e0a9a2fec051012e02cc958942b03561bb437382350dba17f44d146dd846a1aac35180b304d60a9426a8da7061d129e25484a68bf752cc65245dd992626322bcc22f2b7115ce0628b8a86032a6c0628b5683ab09149cb40519aba20746cb8e2b050a08d497584e1092a1b0c40e85dd1c564d4c42e83190dde1e7400d94750d5612f410d86a9060227340bc81890da21b742b985c70bf618044cc898b002e00cc51789830a7a075441a8579137a2704776857b00a223d443387e9228128be0bc8a2784a251124c5d35302f2006c904898b147201ac3094999844251124c5c2350a7a260c04b8455117620d443389990fd2340a42ec6c3103a4bac18691a2903b38ac04b8d948f7f20442408411253508f611e94008cff262c76846618d4a1ab423b4613846a094440e45e38246184a2bbc2510aed007611a858f0dd61b942e9867f003a25521f2cf6f07ca3e5c3308fa3088e21721f2ccf907ca39842f1828f1f41178e7b786611f46178c1578f828bc708d41f18f991f3a0f94730806d07c21efc3308fa30036178c23582bb1dc6012405994e1144e20d22f1c23507ca398403687bf0cc23e8c00d8dff29e6159415d8ee325f202cca708a2f28550f967b783e529e23e821f2cf9d076a19a42078cff1f3e34242c886ef0bc616ac7cc83e5172133fe3308fa30896217615d8ee2894f129c5da47bf822a3b8c3308fa305763dba330cf6f0cc20f846828cff146e3982330ccff1cc256243328f971ede2e447cb8cff1cc23dbc3308fa107c63e747cc84491aa23e7c68494d5046a19c408885950036126c6688f9b0c2e217426287be9a133e5c7b78bb51a5a5352682cb911f2d33fe7b784450cc23e84a788f968cc311141478f971cc23dbc67c83e107ca19847cc8f9d0b5659ec3778bb529aa11242538f9e99f32e447b74c8380361b0c6414cbd88e6343a607cc0f197a40a415d9164997b0adc15e9064981f3c147b482b91e892ff611a8cf8834b023c0d24bf18a06519259fc32122b1277e04780930fc5104e20989de96132cfc6828b0906822c8a59fcc0f167d08d65fe823517e232f41388291078652b42af951897e3342467f86ef17e1342618c8bfd160a08d24f3c7f913ce2ce2679c5870bd52ff611a840319fd2b9e35c84f493c7023c0498030897f15fca1f4235846a52d411a8607097e2b9a4e9c119052112fe05f89d313c508d611a80bf097e274c6b544bf857a0aec6a54235846a2ff425f8cf3057234220b3c01902cd2fc6207823129712b9e11a8ae71a1a2fc2688c1230299343657382bb13a70adc4e98dd895cf02fc25f8bfc916f1314a9848558db23702428c85105720aac7c248519ef20acc7b5469b95ce57ea2a9d13f0b3e455a1dec3bd10a222dc42a88b30d36154c93d4d0b9d523b4c3968ed09a031e447be4947894a12ac24f91ba922b288448a84a9239523561f3805f128d1a762c1869d11aa34f21b3c20106cd2b9e90882b915cd084e109889f0fca4f8a67dc249269122ae72488ab1cf92b36601820f184d0c5618a8a42919f233c69d4431805210c227ec4fd1a011ebe01487ae937f17f44df46c7897e2b32212c4250d8d162e078858a8f6f1d8c3db428d812e0a32072c4bf01c9043625f810c884712fc2114a8791f24d9a0eec4bf03b924662958cfa867b013419e42d980de0b6209dc13b123118fe2fc92f8853f18fc14f42a985da0aa250ac04f019e1d260fc84bf0e910cae12795a1012e2a1a0b9c17306550e4e1c98a1481cf15ec0734c15ad463052218c01f086118e638a863893d314d44f44aed897e2bb23dbc76f0f6d041e25f8106872316541c84d039f3e45342518447226d34063618532825302fc09446358bbe18d267dc249275533e639482a499ef30c49c74cdd803609446dc47718bb61dc2264c02709924a4c1e64cb9a69a1fa2154c2e10bf20a941548cb9012e55b418c4cd999d615c427642a985c2094c2fc944108920aa265cc11919713356a5a885d0cfa0b4c6d44cb98b2a17e41358cb92d8652d439f8743096211dc33e82e11b5132e665c859508b652d442e8061052132e62ca883893c726e44e98235056234fa323c9e31e0117ce2f9864688170134205809c996f1e343ca8c44991b14ac61e4c1da91619523dfc3910f7d2f664f894208c0b49ccb068604976b2ed47bd4a0987ca28225dacbb51fa60ae47d24bb5889a3ba47bd82b71f492eb602f94e3295d2cde00b80b51aa9254e1a18b368efb177c37885d31a2e25a23bcc79d12a512862508d89224d12863bc9119094244123bcd1df093a4402304c1ff000d12fe05f84bf088e182225fc311022a52e467f8cbd04e2)))) (q (q (ReplayFast.packedGroup 6 0x16543a186170b5e11da2c4c6ad0a0d13d6aa5811119a1134e2ca87430c2e1cfc46144af89a65af466f445f8bea08b2213c06900ce1d22172c04b05c90ef62c483bc84f70c7413d43ed8c0217b21dcc70b05dd0cfe35480a105dd0ca6913903884af222c04241d9810a4aba0d9c56918e906561478caa83170ae4155937482e71814384416d8036057c0cb861281d7094400d822f00ce03ac12b40858036024c047861280ff006c235806d0c2500b63c98a9d06522be4122802d05fa01fc0b68bc5067e2ec4361817317be02142dd85d30bb2062c5f182330c464d220c5c0850b7605cc5ef8793153a05b45e28af5095d02160b68bc500fe0ca457c833f17620214016417382da2f14016832915f201fc19f8bb10bbe0216042933b17c505b6175807f02da51345ac8793153a0ca457c8245005a2f7c3548791018a374c5e785e10bfe0284b38851d113e1b5c68087e5031a08540f4416d805a0bacb3c8b5917c62f7c3c98d77153901fe1dc8bc50f262a741948af900fe2f3c0a196710315050e04182451142228c3ef87cf032a085c0ea407f805a0ee45e28793153a0ca457c824500fe13745ed816d0366151ca3788a1113e223441187e508be2d640a180c526562eec0b9820f176106ce01681b32cf22d620d9c51d005a1e7c297852317c62f7438a81d880ff0f8401683ed09ea2d64237847917ae2f7c03f852f084e2f8a03fc6290f262a7406c83b9178a0ca457c8245005a1b444cd899d0a92217c317931d1a2a227445188a90b76167c2bd807f00fa21d43e78f650b964ccc9ef8bb1116a028c0d996e889eb0ee422f8bc487db1e441f6445facf200b2213c6a9123d0fb623c8bde87734cfc016837d06de2f8c5dd86a90e2e59dc49f432987721e4c1788d3706510fae02486fe87730ca401683a38bbe117a194cbe3005a1e4c54e832917be35dc5ac815917760e8cb3c8bc487471e4c6f38a9c870b1794939432985d64cec5e2416981360e8a016ca55005a1e4c178402d97be05a457c8793153a59c445188c70f9e227c46087e517c200b41a18bb1041e2eec1028b59289a2f8c55483770e0e1b641dc4205848a03140db837501fe06340f3402d97be1e4c54e967111461f3c016820516b203149ef846f17ad08165ef81690f262a74b3888a3118e228446e802d17c2266c4ce944d17c618345548ca90b821d7c27a86890d1607944029123109e100c208910911be3a8a0b4cbdf0f262a741268259005a2f8404d95ef17b659c4450889f1146223441188c1118e34dc5f18aa9195235dc30685bd0b821d743128b5902c228e4adb92af040a2ec40b4851d0e4628141c2954d0db20ca20c5c2eb17bd00b65e78be114aa2f7c0168be1179e17143c98a9d0f1a4f2445188c711422374432824d16c62be4277808307d60fb41e2818b0e1e2f6c68e8bb083171e4c54e85c50f1a062c213866f1552374c34e864e96c717143c98a9d0f1a4f2445188c71a6e2aa45f1402d97be17143c98a9d0f1a4f24454884b1146231c45088dd178a59b499f966f0c9e00b457c86890c0e1cb45d88be30d222734b3f8bba94ab0bac5e2933f0f262a745f0878d279222a44258bc514aa20cc1a087cd06f62ec45dd811f16b129561cd8be28f270b843c948098c020442400c37b10011e4e3c9933f14a91e4e52a837d17c60dec5ac88090f2629541b78bbb112a1c5c15494509013025c57c8a5504e62f823c9ca55012e2be412382ed17be16ec3c98be315ea24023c9c80914aa0bb45ef8793012e2be412395d696932124586c8a506a1202604b8af914aa0bf41a2833f17c22ec42e985d90d862022533c60d2639295617482e11789293e00d8540945f2e1c15d9590942f31f45564a0184de285a4a3c2f10c87190c6da44a5928e12945da849d1f7d08d611a8b0c871f08d41c749cf846a273a4adc23512b51bce11a86f292d308d44b44541846a15023bec2350ef913e611a84f882ab08d40aa4729846a1ca22cbc2350b2d230e11a88c2938308d45004883846a220a269c23509a523ae11a88ea86cf08d41b34863846a218a4a5c2351295238611a88e08a0308d42804911846a2442071c23501c50c7e11a831e937708d46d34511846a14424d2c2351a610c5e11a8316899f08d426741f5846a07d24d1c2351a5107f611a81fc8f6f08d43db4999846a2dca4c6c23517f5262e11a8b4892ab08d45334137846a04da4a4c23512a919c611a8670923b08d448e4809846a2022496c23514a923d611a892c830f08d40c348c9846a2692458c235129120d611a88c88fd308d441a4777846a22c236ec2350eed122611a848880c308d40304639846a18e2001c235000516be11a85ae8cb308d432c4111846a04422f6c2350bd9173e11a85ce89ef08d427b44c1846a130225dc2350975173611a921c897308d425c44b1846a12c2243c235090d114611a8450882b08d420a43ef846a0fba17cc23505f108e611a8238846708d4119448d846a1232116c2350459002611a800882a708d40a940dd846a03722a9c2d12b01142e21487aa8277142c22a40f7846a07cc4f981f9000501ce36e85cd01661fa432d82910542320c0398a450aca041c089813b061d01ce11a85cd0dba1fa432d80b305422b5c0a28111148a15941488c8329ba111c14380f70176008403996692a624dcc6c388ff287a) (q (ReplayFast.packedGroup 6 0x5f60be82a90cca0bc42fc82a32882061c310859501de11249dc943d0172005c15482f10c7e07ec3cf839f01da1a742e684e483f70e8412c95da830f50f405c82a90cca0bc42fc82a30f3608ac949417d8cca17e4154826b059e0e0c077862102fa0a4413785e103f633540f286650bf20e0c077862104d60b3c0be829104de07ec66a83f908de17841f0843913d2112416f84450552181c6f78cd31a8e1f6414885bb1a5e28fcb948c1112522d9496980c5263611742918c7e82fb0e0c07784390cca17e431082cf05a60b7c31f826b051e1bcc0c3829b02fa023c04989df099200c20bec17d0cca17e41c180ef0c420b4c21c826b05522d0c3d5806d09a6105a0bec2cf05a6199431f82df070603bc21c85f90c4209ac14786f3030e0a6c1548a330136025404881cb02fa079438b863f0552196466a929304ba0e4a0c3c5f901de1884154826b079a25ac01383a50136079433887430cb20e4447a825d030d0e961e6801f0bf225ac154826b1c0612e45a187ab09a60c621c1c2cf0cca0e0c21c85f90c4216546d8826f0cb60aa423f87ab00da5a6c18c4383859e36c4137865b0c3e09bc33282d30c7e10e42fc82a904d62d0c3d5806d09a6294c15485f904d61a742de89df12d509be16982a90bf209acb6186ff08721eac5a1422b8e2e199415485f904d60d7411582f1059e0b4c14d8153074a11243a6859513c20e4421c88f5133213243d589870cb628cc5a1422b8e2e10741d0821f06ba1c5c1a686650bf209ac3a385950cfa10e4261822b0b5e12c42868c69061a19f403084390e8e113469b8395088a1c9416f943d002e007c1488699292a0f840ef893d070620f441d88570ff60edc5238b9104de460a1dbc90920620edc82a43ed8342019c03489a4844b10d4236421b87da17920d9c5a705da11cc08a82e10be626fc4dc419585c606ca0b9cbff28e503ce10d89cb0521039690580432a3d008628882eb09ee1004223844b08e211e433480e50cba008404f86650876006c079817308f2172a079c4470cca1004225847108f219a4072865d0042027c21d82ed1c0650ac243801b02e500863ce84c10d52199417680bf052602cc32182e32e2e03cc2fd8145150e218411281590222086c01086c1100a12643398605251e38d415c81952c611816492802d125e035c32a87cb0f9e493c42389731742240464240e581ca144627b8c7481cb19a437c80e5063101be0378a8489ef19a4335847905da006c14485110df21a344958015003e253427b8cc48a230a2433286690876006c35480730a2252fc30286bf0e111446332844b08761aa4144807305da006c28884e109ee4abc67082ed197e54c428a884c8a231974332866b0802112c238843b08f21b9c354828900e60bac17182ed09ce121c4a6825d150a1444683884d825e3ada2e5c2ed18ea17040cd82ed285611c417682e301e60212243c65d0192033423882ed003613bc2738e17090e100440685cb18ea1584402885c8b970bb400d880d08fa0a242e58a15109a2176390830e909b008c52645cb85da01bc16a8a84880311e423890b505da31d420085cb29e61384a5f970518e920e672e8e490572394a410c06708d92016701870f2842019c50a47f584a257a2294c0430a51199e24e849f176914a63fa87fd0cce1fdc43f8d272d7e14a4909457989b611ac2bc43338666037227bc199033e13dc00d86c7142a01bc27d4723849a2f1ca3946cb933e2684321c0b3285518ee2f7927d0f5516e65bf8cbc8aa31b2c3d7406b8d5a01aa245c65d02a501ae035853b091501e604295b680d719f403c87990d5214ec9e189fd06a60c3431d85511ae64bbc0358027063e4f0c4b289ae8aa314ec03c830d0c764f0c11c855080f314eca26807909170c341044079888e0c34178843b09160b3c16893c313ea0334064867d04da18ec2dc829d08ee0c1403c45b98876122c06680c9017e324c2b2863b05e20b449c489f527861aa433e826d0d121494299850d0616259408e802114162134236847f07c216e403d828f0e462ab4108918b01fd16e632d8c110b762ab41088b0908ba59bc42e8b3889170bc44fa867d04da0c344458643091501e6018807900da16ac32d40798b720a3c03c477981ae307232cc6590e7e1d0c10385951072054a32cc73f0e86081c32c877911220bc23bcc73f0e86081c0a985950d4a135233bc0970c59081e21c8747089a478400d86770e7e16bc3ba846d0412253c18694390d521de42ca861719d613a410386650c0e513449289e504225d0c3fcc7f910421f3458942078e8e11348f086770eea006c2ca86a9012e094c1548207038a185c030847b19d60b742768b9e8ef31d1c29244bd803612f226ac2bf05fa13523b5c2d32ac901ae0b08251278618ec445964b255613dc11a804909fe01ac19d4257a55618ec12b4723a1ee3e448819123223e57343b545898d4a1622101c819143d0766128820319da08a40ec470f80d2508237fc6170c3a16ac431469d83ca13ba34cc4e709d2103c19f44a7944224542538fc68d1b0b8c3bc468baa421a62317c7890c471a3410a8a2c8c2729244e88c708bff3ad476684a91ccd17d62c884c108ed177e2c885ab0dde33022e5c3fb00da5382281c5910b56331a22fc5030b2259ec22f84768b8302bc058895a8b7b10443f484ee8b5f) (ReplayFast.packedGroup 6 0x61c0fc81f30196032417c84fb1009061e08c804d030e023c2218cdc830f0134b2e809d035a061c7a141ad835a0c8479e41ad809a0064387833d2412157ca56840d1c2e139c2778a1309b6221c24b8d4108fd061e02692090aba59740c384352291061e05f801f083204644dc8ad707d65c5c23f40e18342104402583ed2929029612c80a5030e0b9c070415f94be04145309060820b0ae44e240eb9f620ae47b840a58f42025c23f825907421d9c0ee8105035a012c0af83eb01c203ac052415f84b204140d6804b0f42025c23f801b08ce10b404788c8820b1e8404b847f0036057c240842d0209057e0ee815f01c104160bd822f0f42025c23f825907421d9c2368227131a065c0ee8105003608920eec7a1012e11fc12c83a10ece006c21d81dd197603820eec25903ba025c0d6810d07d60f2465f803087d701b441043c9819213ea0eec01707d5057e0af9088820b04140b0908881c309641d083c90126023c3b387a11aba34dc04b801b01c2232425c8511117607742e688b10ab6250a288c7ed092705f41c340e18f42025c1e4808f0036124c0708bd88973025c0ba88c88793041412c83a10ece1e8404b801b035630140d6924902ee0894a4e89f102eb05d423f422584b249243b38b2d180a06ac04b8ecf00a611fc2ab8175885a11b20a8c651044904160a8825907421d8c3d08d5d1a6e025c16f8105035630143ec81ad243605dc5c9902102ea0dac11a8b910f4e44d20bad2b102ea0a4425586a70fd905d62e184ba820b0414264815104b20e843b187650f4234dc1ca809703120a3c144808f204214448ab90730972061c0d483e502ea097c3aa87fb11e220ac1a3831d21a219f418583c906d60f7432185c3ac7e1fb225cc0970036065c57683870e522f62082c25907421d9400d927102f6491c0d4808f020a1ca4086838682a309641d087630f4234dc04b801b05be30ac0a8807b13be4f942e185cb0972216a2e5cc7907022e2a25cc24d0971170e5ab838117a912e631580d723e24df4164415185be09641d087631a6e30ac0a884b9044e0dac05d817b012e06ac95886132d6214f482982b71ebd0f263d08097045e09641d0876705be1d8c11383c8897309641d08763003606a40d689df09720fbc05b836a87930dac05d83c88b6306ac00d9089009220422d3c6d927b915d62be86d90d1621521fec5ab07f9150630f801b0e8610e42a086a50a0e11b411083a08a8310e46d545298a8214a469b879b00360b7c2f085d50e36079430b85f48a8314a494682211a6e1e6c00d85e10baa07942c48d8d0bee17d2294d28d0442006c2248529003a1502294c01b058e1bfc67e43a585d20b7c1d285b10be50e9630f8b4305161e6c69b82690a52185c38583a511a114a60f284c100c10e9639f83a48a23486c144935e8a17087c11791e5139d13fe19889ca89ef13bc26444d38ba60c52264c4c9224648d480744c9889a2792261c8870e3a1c642eb44b18a1611fa1fec3fd24bd12ae2b296ea893733b494d4499969631dc0418ad8890f12dc9e844698bda330209ec13d29b5117633391c509563f0a20fc80113dd10763388743098216ba20bc09b0fb10cee178828b069d0ce619d8338880354b49d8877087f325742f643b3997e3be43d2439380ba25d20b6c3b3075902960b685768087100402184471de1010e221844700860e4c2008f311e5a127c29494c307f1010e1c98401080e0a242068a37295a0fe420b80430ff622cc2238f3109561cac39e8f230a1a125421780a48087010c5004417946e111c7994401946e02fc4cf43f9a02e111c79a8445057644b21e6c35f054d0ede1f196f487270edc7708f6d05760e4c7c943b7889a3e4c7b682b91f150e963a1815287270ab40be8f80872319a4234438384aa592a020c0410076011c724435387fa11a219dcb03068a2faa19ccb1b18410c8e3ca8c9c840f0df41b78345187107263ca8787143906060c081c90c2e1aa430f801b14a614ec2e986c8839314ec5218181839214eca26801b2cca081c0c0857509fe222406491e5041253dc19c833b1abe0c346ca86152dc1081e9e1820701410a8e3a0874502a50726a26835304222c2429d82a305520bc431582531112086406588eb039211ec277839326c2147c19142a3a89a2c241a982110f220b8455683830a3e0e4415196e100d650e41c9939527121fe420c841e87272c2c1d24391a89a2c241c1851f06a60b841088925280a228c4638aad0f2225f41c896e10d1201aca1c8393076e4d24b378629074a4e543fc43b7a89a0d4c10887910c9617141d2939527121fe420c888e874b31743e68c3287275134584853b2cca0d4c108879105c22ab449294051146231c1c1851f12fa0e44b7086ad241201aca1c86a509de075cba1864f21d646143fc85c30bc6126c9ca8fc9255246e21c8c6070c9e17145a1939518ba2d1c9f58c12870751341a982e1161214ecb3283830cb21a74151965d168628fc25393952d990e0ea26835305c22ab4492853b04225b840359439070613bc8e491550572414a1c1d40511461f3c3c8846f0ff218a444793df083202fc22a9743233a100c8aa435385c61e6429d861d13fa0d4c4c2847909de26ba154c82515de52f2151c65903c90a6e0db82950da909be3ae8e5a845723146d241fb92c62e820c3c21d2105))) (q (ReplayFast.packedGroup 6 0x14421a5c67b0696541ca5d87ed0a720f3e08786428697132436886a90d820d2ca5f839508b60bc408787ec86b707443ff8d61008a1f6c0a6800d0f860d6c1e7808b1ced0f3e1da890c86b707443ff8d61008a1f6c0a6811d001a00142518d110f860ed41ad83cf0eae22dc73a83e920990f3e022808b1cf639d42bf9531116e12dc1948e7286b7128c2568045028205bc1ad8fd1103e3b2a1adc045076a125425b84c519c6022c76d8ec30afe0ca62cf83cf2452213cb7c41d18ffe358402287db029a04740068005094612b42068d110f8619a41da828b051e11740e890492006416473b95312dfe022c21786db241616ac4c5850283a30ed41ad816f20a239fc34381d10652022a1adc5df07220d6c2b285670ad6220c81e95251cf1117614783e10bb617840458e7f1cf239d4a5d85352dfd10362548004803b007433485d50bc2006c66886170cc10076334801d003610342e98966881b347c351845e803b19a4527801b0039102e21d846c87db14c4062947a87d714bc2f942418482148c97443bb9612025c49483eb00f6023c04983bb07da1e546e88b6502c215da1f6cb09012e24a41f5807b00b24b4c62b872305c600b21ddcb09012e24a41f5807b017e0eec0b98c5687d72c2404b892900b24b4c171802d07d6315c3c6824d07da2d9406293ad0f9e228c48b43ed80b24b4c584816104a211e4af443eb87762c2404b8929049a0fac3b989011092229405f80c516ca05840ec851d26190fae584809712520eec05f80c516ca058450741298a3a04a21ddc05925a61e54584809712520934171802d275a36143e7837b11462d942a4851d0a49016658480590b962d9499f837d0a4a14ec3b940599612025c49483bb16ca35dc3b980591612025ca7a43bb8c922c241dd802d0cee18ac1f5877287772c2404b89290776016602c846f189233bc0628b7d015314ec29240599612025c494824d0776315c3c58619280a4fb42e2966f113a227c451875d0c4e1894314868911261f943e788c71892193c30396e116ca031460e8173042a034c02c800107da139405485350e2a10a428984c50f5502a63058a032c12314c99a88f70a0a02a446743ed98ae03140b9807b07da08746a681ab2c12050447b43ed98ae075c0628c1d02e6085403d95e90fb205046a6960911d90eee3b983bb07d7183458480972e9624a21ddc7730c1a315c5848097125218a462496711146231c32785c508de18621c2cc4705be4f145ea425f87da5a6a0f0c01b0336068c049808f0b9e1f8c47e87e883a31314b4a949e824f1fb464989ae822f1c6438e838482131adc15d8b06813b1e7c8574067813a0fac23f4047817655fc1f5403da0ca011c206803d021e4744023803d0daa475c033804d00365a6c2e094e1176a00c40c4811d1b22250201ec047086a011c8e8844323aa3da436a80672366049c8e2803d2d36042408b403d807a2ed208bd1b3008e01348e8844323aa049c8e284f31ed2019c08b86d5292e158c4f581d105ca197a0e8d1d109a22ed422e81e11731049e8e88067008e045c02694970aba157c2b1812703a1045e0d181170815049e7b482ad25f2432a023d1d10daa06bc8c9825f031206840d18bb5172e049c3fe91c510ae011c14791d707c646aca6684c50ace53cc235891c808f464c02381af0775097e8c991d100ce1b5408c969b176a011c0d7828f23ae097c3fe88570de646ac1f183ba8de7474436a8dc7298e4712033c319181e019c034801f021e285236ac41123a11af626e86f887b3006c68b43d787ae0f642b396948d6b16ac68f40a18142112434842859d060bfcaa4828523b61c7c62f423d868608f2356c44908791a9e5998b4a8d330b7c016468d8ae21bea345cccd040119ce100825782c207de128825703ee0b9a333c16103b108060b08933040201e206dc16101b504a606881290401196e06480f68103168404084be8cb31e7c277464b97221a6a323c46508a9185659f8f3c86470aa455683230ef1129651f8971094913460d089ce820b0414af241a582ee0692014c0290c2910c600b8430827304e42684027802e009a1a9c5ab06a518fe32c806a8c0b08a430240e3845e038a234c40f08d118762c7877c82ab08740aa43a7874e2eb230ac01f166d165e2c885968c0b087448840e3843e038a1fcc3f912f617b219ac2ff066917ee08886ae89a3134449d966a8be71af4a1282150d6a227a109c52d2ad2084c2a345e38f0e4f222ebc381048614bc3068a670eba5c1a2e5c37b267d170ea1c82ed00d626022b0c4ef0ab70964af444fb80a6273a26dc0b32b0512e641c88ab05760adc7574027804e02cc3d244278092190c213818688cf1134225874e8377035cb6d96710b76227492781bb052110ae6e6830d252501060208d6d1ce200d477a4399885611b201fc3991e9a00fc8194399808e0e62216c7970e16054a20ac1970e1d0f36147946483a3105407181d101b9054600d815108fd0a6e927883105350f2637386ed12910cf60a9927313161bda190c6c30ac10be64a88f0f1de20aac794414382864f22112c6010799077635487b5112906b67a0864705560adc78e418780364ac405981f303f2206401888bd05a200220b3c407295a0c64026965d295a006c0c38447035a059c0ce8197011e2f6439489b8835b025caed41878036) (q (ReplayFast.packedGroup 6 0xa4132822300620a3c92493d1082e175416f801d02c2025c00d8591256202ec28d845502c234dc29e402984ca088c01885e1051e105c2ea801d0b220ac49248c0527a2058400d835302c6302475b853d005210c2158cd3700630ac4352826502c6056c111828f180a025c00d8771051652dc14f8481082600c2158c59104ca1784111841702c20ac41a9c51d0d5e52ec33c8517025d0ac613285e105620a2c147801d07c206241a9822304ca178420b85d502c21644a5d801b0a7a10dc28d43539d5641d48af8cf320450ac6111841702c21644357952d130509961118dee848b26bc52287ec848326bca5987ec8447103c111423990a20f92118d00929aa43d2111c3910b52088c334835319ad088e3778591297619a41a98231081e54bc11c850d044508e6207847f085234e46a64231881e1bbc1184223a91a0c3a0f3d3c3047107761118a3f026a129a0abcb23162a0dc457240a980a2055cb3c8a8d03ba02a456941dd8d52006c0ee816f0c3e1ab421641b18fa647620abc2df278a00b2054c5d700a301440548c99029b1e5c00d86a902de0992028c051015302a45cd835707d62b3a028cc9701522e6c1ab8acf018a08fc00d8c9900a234dc62a837b0f1e594442488a50fce1f440a693df1922320438a81570a3a3534a0581b1039a278c0f38141255d055e1ab8acf01522e6c11f854880a3326459e8c9701522e6c0288c5506f638da028c78d01522e6c1ab8acf00a24a3416f8c0d043a00b41c4816b01ae559c6488535064e35346c984191902055c61741d98bb25c3a0a6c8a5015209045cd40a9829a2cf41ab8acf01523154125824507ae32620a6c245193202a462a878906ae2b3c12582b124b502a61228c990f0e02a46368357159e4f2444e889f114620c446087cf03b2053459e41d9848a32640b081d90a3a14dc1f98c910dbe1c146178377213651ac39b424583a20914a268c54848b0e544198051077502a61228b3d073a02a464c439d86ae2b3c1228b3d049a076428e81610f0e152444e889f114620c446087cf081a315429b83f319221b7c6178377290a4d8c15a93df073910361ab8acf048a2cf412683d783b214743c38549056322a44258900848b0f5c2378c8106ae2b3c12282df005a59e464b925d113a228c92787cf174257849ef829305620ad461793cb29a632646db8c9087af0d5c62a8acf03120f5c41943f3815232643c381d90a3a0d5c56781fd803602fc65d81fd01a23df20ecc0a919321e1c0b081d9081a0fcc6364191849a496c6188190881b0324066801b0f7d0fce06480cd017e0d5c567801b1ba62cf4662807b07c72ffc9e4435785d231543c9809706ae0f8c1f9818125064e549118c2f0d6632021f9c3e306ae1e4c04b8b3d18aa091c64c89011082493c1f98c2f2bc211cc64043f3909220fc29b8793269a4d2ca3e8c8087c731542e58b9a86af3154648835717360dec29192d686af324462a835707c6086461743e3a66e1e4a1abcc550a3a14ec8b78c9886ab1c5493342f38bc21a7a028c05105e60afc3c98acf167a09141aa8c5507c62e6c0c08357244637ec64b43e385e60d5462a837b167a50ec42487d1057e1e4c56780c517da4f7c636839d88de32021aac2df05e700b41798c55289a083c9469615173630bc10e8acf052a0dd4062972127fe32046a68c9085e70e541788097167a006c04c8937192e0d143c78247005a0e74420924f099213bc2748475085e4a9c64040519a6e31540288c970f1e025c567817905e2365471292c90ec20cd43ba82f3185e0dbcb3f88411062426c6488d3317360f8c1aa8a2d052614747ff944a87c706c40db945d185d0f5e12580f5072a246c59e8345192e0bc41abc6c3003609f4a728e291d7a08bc17982ff185e0dbc17b893728963264149835712010bde72084d48377320c4bf40598cd216ec62a80591576025c3c98b230c5633ea02cc66918aa16ec126805908de4cbc624405987ae2c8c33480f508fe31542dd828f00b22df4128816103564abcaf484e1131a0564b6d863b00590166145828f0cd203d423f8c550b76075c0dd802d0bde05f41f58c5907c6152c99a88a113de237474181dd17ee016417b8c5687c711fc322851d2c1212c49a6863904da12ac2ee43d78cd230f462a879107ae374c0628b7c87af06243348c550b761e440a1818118b22aa446588a50bc50ed626283d686b71f8c1b543298b4212fa161c06d11c109b62c983f31b650746354801b0a7624fc0b7c7130e2216320a6c1d501ae1a6208ec5f50dd648b2071c2591acd01163cf868c801f0e7c0a94005808a1f6c0a6800d000a12b468887ff02820ed46b081d1001e038c0b78a5b095a125425b84c50586418c136904281c71ffc6b080e30fb60014251840d20961124827844b1df60af480f40e3801e07443ff8d61008a1f6c0a6811d001a3444a9888b7096e038c80290010afe09b61f1832881c7003c3ed8045029a0474a9884c70cf6038c1ad826d051210bc4d587530e424ecc4e0834b08ba1364277445d84da137408886ab0a0e12f423f434b83461ca44f1400f86b60a243ed8005076a011468884ad0946053408e87ff1ac20d6c82c87b9105e103400681d120925bfc27890530a124114a9890550afe400c0078fdf085e32c436d82bf0696165482b95472456213cb7c890f2d2e) (ReplayFast.packedGroup 6 0xbe04b80f503020bb40178b4d0a560142017c09704a603d40c082e9022a0ac40178af31656362c10c8b10805f025c127802f08b211cc57b411b800a269a07ac0f5022a0be207ac2e109920454135825306ce23ac0ae81650a0200ae23d802a8133143c09d405380a6274c04c86e90ba61764496405380a61aa4134809902de17b2029c7970d52025c23d892a8057059404b84e709de045401581b3003a17b40c2850b12f610dc11689c68057025c70b84ef05de139c0c284cd0da2059408a81190a1610dc22489c70522005cafb82270236045408c82cf097616745d58119022a005c02082e901ea12e40af899f11aa1724015916a802f046404b847b08e6111c2218389002e200c02996a509de139c085811b09f6142c2b1855f01ba071409e839110190e765e6860d17910e66625933b191100ae04b82ed25aa183459a40178712111c222847308f6046404b80f51c8e0c6411184e7096e005c0158391a16a0a4200bc319071211ec04b84ef2746005c56b81110c022844153438ba67e2caa1c4c447088a1fb21b8ca2f124d0da6306899486a72bcc5958d8b16210d3e534974317850d1e04b82ed2e22318c6db8c5a868b2c1400e8318867b4104a318fe28673562c6bc82bb0aa905b61d6816d075d06460418190866f05840c040a985d202a2157c10f084d096e2c985ad198108ee93485fa845b0d7c18841f192ce0a1a0efc31b068d055e11181aa822f0bb45d4837b18c50396338859509e9029e1f883b48117006c2c4841d0a8102262fc882708b5019633587a280c74f4424a831080b3007418c801d00b2103c48f40598cd2096c23f801d1aba59e4188879f0742088410f8b6b2ada006c14585d90256016437484e707f20c7c31e8ccf0f7a31a202cc9610dee0194557839880630b4c4dd40298c060d3a00ec0e5080a00741f0828f006219a4281828b044613240148059014e569c04490312076415c2c280630d2a0dfa031cfdf061a400c0318e690c22121c824408981ca0f84111828f003a1014014866900620a2c2818059014e00e4ad381570ffa1f0404480f5022e52dc1478223003a00a402c808b014f3b4415c8e768117088c14580e507c210140458fdf172241f2045c0310cd20a2c28182232b4e0afc14784c901ca0f8400e8405014e022c8ff827926b2153c81d95011f69022e3dd87f702ae1a54818803b0115029e01886690516140c11195a7057e132407283e1003a101418680a7100e47fc42b87f702ae40c450c905682af00e46b0877b2309029e13b9359063a437a02cc44b0c2900a611180e5080a00741f08117051e00c43348503051600a4754907322b244d489f95a70b0a38540538a088053088c26480e507c2045c01480310cd2140c14585bb03e2060402c95a11d06084407e83bb0a5a4f849a4919b210e18ac307405981ca00740f893c3044613240148181080a0f8408b828f006219a4281828b00b2055c186833706720dd407e415789920c3c4d581de80b3016494b834502ad07c6111801d0fda088c00e828f00e626ba072c22d044613240188669003a1644a9784ab0036045c014828f0a060a2c2448597061e03944be8b2f085e12540f181df9c6a5c042ff8a630b0e569ca8040e5806219a42c8952f003612ac2448597044613240148181045a0074660859d022e0a3c281828b03be0c6c07281e3888e1fb2072c0e52a3e482c0f8877b0fee47fcace88371d6a50a483e41df81fa0eec0ef84472a3e1f842ff81e32b364602116c223099200c4334801d0b2212ac00d811700520a3c281828b041a0c345b4897d0fc2236c9054117845a045c16f80310b221abc119c56d0cf219f46ef41178f36088c1168717022d08b600e82df0446090208bc4670a21032e38a96aa806319a42e986eb0466006c11d87090062032c448815d02ca52dc096833a819700740148a51137100c60658223051e00742f08031115e1a54354823b0466006c145847f0c8216e41169679022e14f409782af217d08ee00d89550446174c37586e514960cf2119c5d30466007408e42338dca1bac11181b30679047608a89b8819700a42dd823305d20b8411d80cb0d5256844838265184a0da408e42659656175c57140cb805208cc17485bb05c208ec35480cb165625145798d8b162225740d9822c81971aa412780cb0dc22c02065d16f049e094c28e847301960994158d27f163908ee59386a926762d32119c01b0ba6178437280290b2211fc119835304762d3453e8cbd07d659e4574423b8bc211fc375802905620dc411d83a112490dc62dd802906a61b8453642b18bc211fc1a982b086d3175c56f43538ba61b9437582230bde191419e42b18b221b942e9801b046600a4a5b93c51602175cb3c8ade8467156411942658f1247b442388c70716481c3148af6823b2d341c58b008063088c26440298cd2164401480310b56088c660828f180a1f6404b801b04ca5bcc4c68259023a1c22132c2230b2200c401485ab19820a3c0d58c05012e006c33d93d10bca492408ec955067500c61118b6f061a0474147866904461f640148097014a00c208ec28f044630143ec8029012e19a4145868104ca04743b785d3061a006c1b494b70ed60d3c384411d84460a3c33486810ba6301404b801b023a262c19d826584460292018d29308fe18ec65e4029880a))))) (q (q (q (ReplayFast.packedGroup 6 0xbac04c8179025603fc0558237121e062c655406b822e0bb4332806b285617044d7406b8032094408b82ed021a0c3c18c867d00d61db4a28823504520b9a035c02105da043418c830f022e0064176866500d60944024801b12ce1ef44d7819b0b82139492c85790919045e02482ed1df202cc23881168133006404c82ed021a19940fb86ca81330264171847100320bb40f084c8822f00640b082ed0036204417181e0813319944c4401980320264067c4ef0a21026617682eb00320264701828905c6006c33280bf00924934067806903020c8c4af833509da090204cc4f700330084176879d05c6380c28880192c5e045c47c80338cca26e200cc4e705da19a43ce82e305120064701801b0d8242bc217817501322034bb38033044e252c33482890cca05b44cb40998cca5bfc04c865d022105b633286491b3a1fac1db816c840b0d742e7410d821a20120f4c01b12264d5c4a6410d82c21054086942a83670abc14841758f3a270a0b7c2cf29b1054e0a985cb1715054e0ac81d1184e339463c4129802e2ada08fc0ff2b49040e00b80ad01fe0bc2056c2bf01270bf408180011b1e09f407f82e1012624940568181023e0f6c7418129267616941b49743187504a64928cb717de0f142a6933f17ea228458f9419187d047e741897e815b000413e882900020b8413e8e83196e24942a6933f193e227c4518ab7163e30643f287cf0409024e000827d02f2389419a87750126330c05682a709560a42056c0011c4a1dd404987b101fe0b846c7801f02de05d2049c00104fa06f407f8e250eea0b846c78093015a278c0968174820732dc000882d17824cfc04b8a9b02f2040c0b095b7010a149403d812882072f041bd8b5681ff00040a981b3023e085c1718bc1049a05e41768351267e228c0f487cf00f6040c07f80d100f20c0210bc11f000206cc0bc82ed01ae085c125821900f647c43e788a306a1086608f80d705da054c0d9800102f2085c0f4933e842f32dc126854d11461f3c081810100f656dc46641e982f256dca53885328ba57b208fc2ed00022adc99f87cd06fa0dec5588ac7023e2a220d9c665036602fc0a984ed0fd906ce17681b3156e32dc4338471187506ce1768c87196e1de4171882c82a711c40a981b30002363c416842f04e225dc6df8b0d102506ce00081531b1e20b417681b31889054e0008d8f05da054c6228bc1036711c455b842f04e230ec6df8813114a51ca0a9c00103661b34335865d02a611c45d2881b0e2a0716429933e836710bc0c28161144d05be9a983dd0b664d7a000c16f000225f404b81b319b6058418c863f061d06ce0d9897d012e203c0008cb70c4506ce000897d0a3a06942928cda82df00041d8813d19b605bc29883ba82df0ec44be8097101e000409e862f19b504f64be820112fa006c09e8cbb00f104f64be825102c200043c4801b01a202bc3e4816f13c614740e1411d8bae2de2000c97d0ce62de44be8097101e04740d98bc1188a2fcc4fb89fb12f223341718c43027a085c61d947302e6071444f88a30fca1f3c080821501a600041c983bb028e14b40f44217988625f404b8cef101d07165bc811d0d7227dc4fd947302e6228444f88a310461f943e78101042a085c06980d500020cb44ba82f5024630640f4934d188104f64be8097188a203c09e851d16f2152c44f88a30fca1f3c47b897d012e203c36b89f713f625e41dd8d010296051c06980d512e906ce4be867312fa025c40780d7188a2de409e8cb71efa069629683ba82df25f41288161034a025c407824d003602fc06680c90a4e01ec9b5413d919a03142fe413b82c2126a08ec23f04962de208cc1610fe9045e1ff815309960b0a08ac6b50521042e27484c881eb394474482ad1cd90286188820d061d014e225934a805f10bc24a941f251500ae6058a04802f005c23d809709de047200bc01700a61aa40508de8802f0ba407a802b012e568400b802f08e64cec99f837b2e862e52017c0972b4211cc01785d72e86313a017d74316f5005e176819301ea00ac00b8119022a042c017925b267627fc44e8b81249e21d41c0834708e6312c1708bc90fae2e849bb841905260f149a58449089616da08ac2ed022d03d601582e101ea045208bc117267611ec63c411785da11ec621411585da064c085802f2676496c5c0839d113a227c1c0852f08e6493c3f28c4b17420ad4a3d835682170bb408b933f18c503d6176819305c2181c0158097002e046407a860d021609941ce925b08e618ac44e8c4f19f6493c43a8ba126ee16ec14983c5022a2642085c60d05da064c170802b012e042c483838a8217496c99f889d05660dec9278b5f08e62e845ca40f58c1a11ec0158853188e184c96b402f812e0bb44838ae9256a2c9a015c253022a025c07a818105d200ac1768473089249fc170802f032604ec124854d113a228c454924f118e212c08587cd073630da085cbc90216318a09dc253022a00ac04b80f50302112493f84730c0e0ba401782492e860d3c422933e805f094c08a802b012e03d40c0844924fe181c017813a823b0454288410b91ca307c47295e1073100ae09e82e104a600ac11385cf023900ae00d810b022a094c06e8e010056144209ec1150a220454129801b021610cc015945482770ba404b82ed163a4b5c1708353164d) (q (ReplayFast.packedGroup 6 0x2b720f5c0171549079e00b8a8e83c3005c53541db802e2a420e5c01715b1071600b8aaa836f005c56d41b5802e2a7a0d6c01714e506a600b8abc8347005c55f4195802e2a2a0c5c0171525059e00b8ac082a7005c53d414f802e2b5209ec04f2bb504d68ed8890824b10bc09584ec8247076c090cc570c9a2e72012c025097205f435d411f8c1a00da012ce6f023e006c22584471d563a9441b87a907ca0094acc865b09f1047e7378121023e3a92090ce6f003a3ac40908e531ac21ff442b83251d56112425c4121803a3ac4737844b1a923aaa01bc033006d009675384470049047e22384451ca60aec75741098d6e042430d411b889611e43348471088e046c85a80190521046e33289fd05c619a40a293c303ce001c019801b02360a2431b8660823719a43328cb481ff19a4332837081f733dc92e409782f202acadb40338066025c1ca80ff1065025e23882ed012e0bac55b8c3b01b209340198c45188e03fc61e87831b861a4c318852b0eb6281404cc2bd1ef9025e17582e317820bb455b80d700663114332824d08e230eca39889d1146493c3e795e1020230642e188cc8067025c1d182eb038a19a400d80fb0d561e7431a84c100420e8c1718099052200cc0ac816104a2199c0d585690a6e08ea019c01b012e0e8c175803300264cfc07c837d12fe0a1459a40338cd21e7400d8099052203ec355863500420eac2b8820b11b200ca07dc6690f3a1bd435f86f912560e8c04b80fb01560584128819481f70bac0e2409787460bac6238c8d05da0bac55b824d012e19a42388c3b0c66035c62393ab113a228c92787cf059654cc8ec409785c603ec32482eb05c62f041be92d7006e0b8c04b80fb87462f5204bc03705c614ac016403781f6025c6ae8036812f025c01b84c91c2e03ec08d8c7900b20bba08dc097166203ec08f8b8b00a21e1c980903f06f205ac56640fb8236025e02880fb02422e2c04b80fb006e1e7c0918c790d5201641894123806e1e7c598805102422e2c48c889f0fca07b4561838107d9048601b967900a2060463c852b006e006c62192d525ae0dcc1428c26823f59e401b40fb806e357401b8153188500de02880fb171600dc04bd2e5188500de08f80fb171631dc0288037166205241a18c03041e309c0db837525b500de0288c7701f62e2c34288a30f9e227c46087e5113a493c121852d1446289404b8ac31a6e31e434986fd184e083c60186b9258e0b7c2b98bd1070200dc06b95c5069207bc09081b511c61d742f387010af6052c9fe88d2823f047c63c8a350991047e63b80510d2603ec5c582431b86132437e91dd0d6213bc61389cd180503ee63b8051023e025c561824d01f6046ca26812318f2477460140fb81f631e4a268125000103ee028811f012e2b0c126946111461f3c0b082512bd201ec092813d014a066c1008085017e03ea092c11f024709440b081790352511411b411f98ee0144598812318f21a4c27b811f0686300c1078d9b184d048e0c084f6823720cc621410fa87218fc003403798f22e2c1c08036818f199467e40a7803a0a42043c2b9056e3d4203ec92109dd00de5c5826118f1004e3f78c6a8023043c2e0942a801b408400684471de500360068039017e059c7378017088a10d42018443204e4074811857b0bd2004c3e38a410abe40a4003872b002231c401b849d203e04d424b84b307b500461f3901b2942407c665849d0cde21bc00888b30b7e1a5a01bc72b171e03145634013888a409c21a901d0bd2028c1d484432046100c0b38e6f006a02fc1f2820919ce029c043901f0f8a1f540928ccb093e031c0a78873010601f44b78012801b200c05f81671cde00dc227800c806f10d41119029204e160c40183e50b2610240b38e6f006a02fc80e80a70752028c2f4901f006e330412d826d0b3a3f5c7ca82632a7d00de11190290da200dc80440a7a04e4074779811b1c1e029c22b80390812005c334847e8237062c779901d0146050401a886b10da485c08d81231ffa125425b84c5203652bc01c82230631062e02e805f1fae07ac80d411ba03a0ea43d6826304ce3f5c7fe81eb092a406c25b94af051600e2053c5e901460ea42bd80351c1e551c22b84f1014e143480d8ffd00be167c13381230f660e9c3f984b711dd021e2f480a3075200d49158ccb1c1e551c80f845709e2029c286901b1ffa017c13395a2801b339c10483e5204601ec804818d010e111480c800d07ed021e1f284a9088a4062006c3e5201206340068223023640a2006d009031a01ec01c88430afe00340434105a6962a1c4c29408807300e408281ac8073112c8ae803907ca062c0d19138835b458c01c83e5031644e4224915d034712a40d1418b831611148b1418b888e579201cc18b089a00e44de9162801b00341bf41a3a9aa40920c5c15f02fa06b201cd025055e3ab401c801702fa4ac40c3916303f207cc02b86dd20ee40942c390f910d2062c3fb90d323fe205c18e827704f60afc1a694b28317041400b80b3009e206495881f903e61b740d94187809e061a0bac01b00923be41ad416d8822132208bcb4f27aa29fa055c4790031026600c8021082219943f6406b8e524d8200cc06b0cca26e400c801b05c602640cd81a306961ca42e781cb060a5bf204cc6650fda01ae223806b022e0a2400c86650cd2) (ReplayFast.packedGroup 6 0x18400d86650892111451f8051008a199436281e4808b1be409783ed173a326c6bb822c807f018433280132c7e006c24880e9003a165435796791eca14f4097804507f61994b1f8f65008a0a2405486d107c21114226803f04522e44440832920b5011614882df088a35f2009c01b092203a4030866500fa004c00e85950d5e0734b0680451eca15941489353018e0bb20e6c06101c9004e0748485088a09f403081e90036073423f801308921292009c0e900fa018400d8b3b002611240e7401380260e64486808329aa3ad20e6c53d025e073213ec0e900c2006c3329679015214f425241e98b1e1994b1f8cc081d3199407482ee839b28fc0e740e981d2199421c82ed02fa162a074c0e90da2018400d866507c228ecb1f82f70bc212440e6828905aa0b3c13f81e908de2d841e680e5089210e4222844d008209f409780bd07ed09f61148b9120b633d41de905e845340cc8c493dd22d107a633280e9039a09fc14480610bc258fc1e680e50631073607481cd1b62247a0e6c0610cca28ec07482f70ce2044403086650b2a116c226838681d3018433287a3039a03a451d963f003a165433884d508b62524367827d037a512c2a88a330719073633281cd26a60b5416b8430839b0184332963f08f503a603086650f4628ecb1f817d03d208a43ba86cf05ba06f407481cc845319944a48db101dd07a603086652c7e0a24145827f01da0f320e6c66514660a4432b8cc303c904560668c0680c301842378061058619940e6808b08920b1c03e843126a604520e6c2c30c3e185c2248665082e0ec436482c70b56174421840618cca07a40e686a500c20bb404d80a6839b187c30b81e9084a34dc22481cd00361994114844505da37bca8a8a3f07761322114c66501da13920f4c4490c2e187c0e684e90139073635484d30761032e0dc85230da5006e224801b0196073421c86652c7e28eca1687630ede117c0f280ed062e026c1b841cd8892006c06586652c7e28ec338832d2859032e30b80cb0cca10e419389e9043a08a40e6928d03d228cc236831503ca03b43ec401b8692163c145801d0892199421e844f00b2174c1e0835b068e1b2400d85f727ee0cea227c58f0cca12ac310845908b90d262248665089e121c51d963f091a11243cf83a1043a0d2424286f8891b112422784870cca28ec2248cd1087250b43b1876f07420c5c10e8514890f199438a879b0e9a022c1d5444f8cca0bbc03e829126a6113a0e7c1cf20a512162738d5d09c90dc63ec80ef06e1120613a80f288ff0584128807d2bd111f633287430f2e03b223dc07d1a3e0a421f8c4490e690f3622292768793199417642c38cca0884078928d05dd01f603e809d889a124a03ec28f07e201f444383cd0cca0f2404e879f05860e84110843087930a2422e407d87e201f4332859507910fc61f884ee88bb1994176817d0b710fc603e80e507e10e76214839c87e3068418c423b97aa08ec6bb8b5680fb0a2433282ed02fa16e469b817d0cca0bb414485b90f362dfc30b861f051e0fc403e873f13461172172c2e503422daa23bc65303010fb688f956b238d039633280e4817302e41f640c78cca031c69a8430882f1994350873f082e1172160c2f501b9031e32280f1018d00360069018820b02ec082416ba4ba228446e88230f1a0d0c0b5943515ce0b04a3c410f8cf21c7c1564017802e043a063c017018d061e00b818682eb005c0ba4117802e045a0f4c017128d022600b81e88037006c044408b802e022a1a5c01b069511d600b969c84bf005c12f404580360112239c0171681038e00d80e288db006c33043f980360fe2033c01700cd11ae00b885a88cf005c26d4151802e054222fc01b09850ece00b83b28803006c200433b802e0cea22ec0170a81116600b8528889f005c258443f802e1262086c017021901be00b806e886f005c31f421b8036086a218c01719f9105600b8414885b005c50b4427803612ba20ec0170b81105e00d85ae8773006c1dc4413802e1a72207c0170aa5103600d8cc48813006c21f43ff80362fc21fbc01b13e503de00d80f687e7006c3b843f1803633621f7c01714290fb600b895a87bb005ca1043d7802e27621e0c01b0c390ede00b83c0876b006c4f843b18036294a1d7c01b18d109fe00b827e875b005c31643ab802e2d0a1d4c017124903b600b80ec874f006c4e343a3803624c21cec01b13d50b6600b82d883cb005c0f24399802e1ce21c9c01b0ca10e4600d8cea8717005c65f4379802e2bb21b9c01b091d0dc600d851a86d3005c4a6435b80361dda1abc01711750d4e00b88be869f006c3844275802e09d21a4c01b0a7d0d1e00d85c6866b005cb4c432d80365a82192c01b0add0c8e00d8556863b005c5564313803614ca180c017290d0bf600d83ee85f3005c77c42f580361212178c01b08f90bbe00b82f085db005c23f425d802e0972174c01714f10b9e00b8a7c85c3005c54b42cb802e2aca15ac01715690ac600b8a70855b006c23b4285802e2a0a13dc017152909ae00b8aa284d3005c54c4267802e2b2a132c0171591098e00b8a7684c3005c55c425b802e2a02129c017158d093e00b8a748497005c553423b802e2a6a11ac01715a508b600b8ad08433005c5624217802e29b2105c017154107de00b8a6e83df005c53f41ed802e))) (q (ReplayFast.packedGroup 6 0x110c08280db01b20444044801f054a1574b52831881b3036436c8c0f09822fe206cc1172b6e2c3c2909140815705144c2835f01422eaa04ec09d08e211e485a8c74813b0fec00c4097804211c41718097113a22a4927884b073650ec911837b013a02ac63a827101b2099c6df826a81b3046c104409d8cca062c0ca8285023607ea04bc351004311e41758021012e06b41d482e304d2027400c866918ea09c46df8813114a497457585470346059c28e833e812f0bac01082e304d2027423c80190066036419595b7012e05ec0f5887703510366332866908f200cc00c809d05c60bac010826904c2227406c937710fa205413e8dbe81b30f141e381a90a9a118c3c681a28043027406c8479003200cc17182eb00aa199412680fb020208a45759473279204ec0e48b2b0042020c25c413b81b2199408d814d1652020c0ea82cd13f21f2a080caf3195a1e343c38bcb029a2f3207dc09d01b211e400c803305c60bac07d810116aa0fac0628bcd06c605345e54101ab6e025c0bd875881f7093404e80d908f2006401982eb00aa19a4332813b045251cc2a3851d01f609843e58101018a2e140a68b8284c3493c43a8ba126ee0a4c1e28231996a111c5d14229913a228c43a87cf26ee0f9c28c413b813a18cc12680d908f2006401982eb00aa0fac3c3813b1a2a0f9c645413b8a3a14ac5be80fbab6e295c09d409d88e20bac07d8c4f013a14ac62440fb88e20bac23c803305c62f0c13080d704622dec1808019045205340c08b21189a020c07d409d85d611c41718bc308f200cc00c826101ae08c45bd809d18360a541808c4f2756227492782c504fb09c463a409d8602098404e8c4f2756228c3e781d5164205840ac87f4846309841f580c5189e0d8c0a68c4c8453046c6644221810e3bd2109c79507c5082619b847680a710ec029420585b21b7419989ca80ab11e423882050c9200dc02a8669003231d485a8f01088e1d5a102c0bf0cd219940af40558cd219940af86650cd2082401c82050cca19a4104803905d6015408d898308ce0f3c3ee830f05fe463c63a82e329ba235c5c84055817e19a4332820922520bac05580c9019a0b8c02a803905564324a59893508e2008417f831d13ce5c8415442098cd20ae401c4205855643220f4c4f903cb03241fb41dd85be2f52038d0b500e20b720e6c013135d05f619589d5075104e61d1853c808703d402189ed099103d609c8ea3089a05f407a41399cda0ae40124001877600040e68ecf116204e44b38a3e839b4d6c24481dc838754eca02875f072d055617684350f55032e06280ca826303143c88da0825f089c0aa4115844e0812079c19b0695011e00f804681df05842d840ed83a21392074c3f11b99039600996e081c7004c30440db8cca27f2063c1610d8d00f601e8edc802f004c00b40bd80da11d2054c18908e5027633285c28117004c3cd923c811317b4079407d8486084a03bc375053501862e8868280ab058420640458cd6122a020c809069d004e3328041013a004c0308968802701dc332806105da01f4020817d089a111421c8449013a015400980e50c2604bc14b84c507aa144c1ce8763008a24aa03bc17d089a11244ed40618082199404e801309ba039407640558cca015417788910ec61d94b3c8255008228ec00989dd00c2110422980cd019202240e1852505e2125c20984d680c301043328a3b00aa0bbcb3c89dd11221d9412a80130402104c22481c323ca12cc9c94055889201540098665089a01dc03085950b1e03bc35e841280c3004c02a844d00c201de26f80da80c301540be808b00821994226801300c201dc1c3408b80821994b1f801306e628ec22692a9041101de26e841280c3113422284390cca28ec07286af084e5bec1fd8115074d01560be86650026015416b82d5087211341768431017a0f541fb820880ab2dfc1e440418cca010400980550e2e185c30f854507220bbc030897a8083185c009861f0722199402a82ef00c2022c3cb804108fa079493892bb01d10106054807d01161e5c30b80130c3e0e4407193d90d6a0a4422687670cca015417782d50026185c30f83910f2e0a040e68431055a19b416783090516018418881332d4a01f42a284490e4a01040638077120607a467489c9094233d400083e9115a44f4474813083d30eec20f8230818f185c30f866500aa0bbc14082ad059e0c24b52807d0f2e004c1c880610a8a11240b2804509de129406341cda16a57aca7e40e38c2e004c30f83910cca0154177806101c60a04074d4f90621038e02a845c818f0eec20f90f68153185c009861f0722199402a82ef00c20c62045c66500aa0bbc30b861f002611241c8874d00c31d0c39f854308d9015694682210cca11641dc8d370f36187c224801300aa0f6416381e508620f4c1764055a51a087c33280130c2e187c1c8808b07560e9426c80a6807f2d341bb8b188037462c32a401380c2199451d80e900c2006c3328491007e01542749679015214f400980e5088a1cea009c01300c200fc072805509d219941c7888701d259e41ff8b6b08221994030838f01d20b7c240405580c2004c01f80e50cca138c076404582c6015201fc0610cca03a4022858f1b5e116c147844d007e06ac0b180e2807f004c332803f008a17840f24045807e004c00d84910df2) (q (ReplayFast.packedGroup 6 0x23c678400b80de002400e8289036a0b3c223844d011626cc0c495f70d3602341bf800b114e213c915880b00b6017c06a803b057e02fc5c8802100f21c9404c8d69208e3fe42f894c929d20a6422b81c107ea05f43f84099937a1d440738deb15c219cc1954079836a0b3c0048447051211344d9801d2bee1a6c045818906fe017c5c8802100de0e3400588a7109e48ac40582bf050201e43a88deb011f115c1fa81cc80f3411c7fc85f129d20a6422b834d07be01e44c1408b836a0b3c004828903ce111c4d9869b0076268404589af08960074afb869b03d208d411c83bf10b22c8c99f837b0009022e0c689af03d208e2004c31900c206d41678289051607ac0f3800909f20732004c31903f2002406680c9146101ce04781a501f901be21c877f087626e2031c429035101860278061083602d4057801305f20d5c1b4810704b234dc2e683a100c61d8c20483a310990186027800304aa59e4448816103e605743b2801305be018411780af07260bf418980f700de029c62883110ada157c34383af09d2049a030c01303e6058402780dd01920bc402ac4e90481006632280f10815004620880108007015416f81c711221d8c1b58a450aba15943b396790032095410784bb0006018423481b2800701540e388910ec60dac05980ef05be29142b6856501761d943c08013026a59e400c8255017e12ec03981ff030e06cc157830d26ae000c22384ab2d9a11bc0bf8a3f0216084c0e78b3b00a200b468583990c1a18ac06b818f247501ce02a82df038e22443b1836b148a59e400c806199be0c6202ac0552d8a1f74058836b0ec60e8412c810680ab01546ae814d06320da4355806100e6534c29e808a80c30a240ba924d00c2043a02ac319003a0b7c00980550ec61c7c1d082590142026414896ef0822091204cc2df063201543b183a1043a0262050c31900aa1d8c1d0821d05be00746c182910133006418c820f12ce044a04bc27d02a5015616f8369003a05d404b805505221d9427f82fa812f0da40ba801d00320dac10e829107421d94ab881f08117004c11c8eb71342226c4d9405586d2291414885652ae20a1a00cc79b0e2e004c933874b003210dca1c40198e2e03a41b4801d02ea0b7c946821d02e24a04a9c8a4505460a442b286e2802f005c02a8019022a0fac0a940198116005c02a801922de025a00cd67904aa005c02a878702a6093404580510276239c349889d113e493c46080a100320e8416f8763028a514406b829305921d7404c87328143014409d869302a60934ae287050e0e02840c585372d660e0c18691608117005c02a852b00a1005e02881950a3a14b428f81150142005c045818b0f9a025a0cac153049a053409d88e711461f3c0ca81ad022906560a9824d018a19349d68195012d06b60c080f9289a025a0cac2df0289054e0a981ad01ca078497282e882a706543c880e503c2098c0a98897113a20c40dc81dd05621c341ba939b037d07760ca80e503c2175c12d879104c6054c44b8523048605340f7889d249e004c6e6820f0d1207dc35c92c716ee171416f8293049e085c23781dc84c7098c174801301ca078429a835525ca06b2131c0e503c206542eb825a83bb2e8413141bf85be085a072c1bf035a039412d837d260e0ba2072c1bf035a03940c086a905d207bc13880f8837f513412d819503ba0b7c10b862b05d214ac0df42718a3e09c213ed3c515bd09c6a268181106606b404b8b2528e64e249ca889d0832328c5904269872a06d2133d273003a281a130c411051223ea129c97b0e95005600a83b4846b08e434d84a91d6d08c645c8a1b182d08a604480c5020100f6398872f0079084e0288c8519de08d2108c2db101220720eec25b0c1a065208fc11f02b1023e0db80fd266a0c7200ac015003e023c19141bb857e06d20acc15917aa094c9e2803682b30b7c623883302b2084459a81bb07b5056601b879104a605645c7861303ba188c62341dd9aba08420acc253049a00dca02879102b24edc0ee4159842205644ca421184a600dc63d94731152212c1089223070908461298037278a2f5416f8092807f1d941894019803200fa000c0190001055600c815480a30064028420980321a9a033c01900cd054600c8150840b006421f41fb80320f5a0f5c019076d079e00c827e83ab00641d641cb80324d6a0e4c01912b1071600c8d2a836f006410841938032064a0dac01905dd06a600c82ec832b0064173418b80322c620b3c0191869051600c8afc827700645a5411b8032079a08bc01918c1045600c8ae8820b00645f241018032072a07fc019038903ee00c81b681b700640da40d980322d6a055c01916cd028600c8b44813b00645d9409780322c9a044c019174d015600c8b4c808b00645f3403380323282010d01b1fda0acc820401988f2027433486650066006411880211d9e111c07f4021803211c401082d918e9008600c8033013a0b8c3348021043a089c08a85cf08660c3c05084f91755008601088330cd20b8c04e8033003202ac02280550112062470b40558cca0154019801907ce12e4019805507ce025c01080bf0425022600c8033013a008433486650112111c46b875705724cfa044c2e30cd202740198019015611c433582e3008a006463a8205043e00cc04e80210cba015433486651756) (ReplayFast.packedGroup 6 0x240128205007a017c00581b5057e004c002907900ba01bc01c801d204e459487d890b0fee47fc13b82790636168c18e80832caa2ca2037c013000a00240128205007a017c83c800f001606d415f85bb07ce384c4c9915900de45144038435088e110c22b887122923d0c8af80a309da108426284f322a100f6012800f0016002401e84ef00ee01cc95b808303460dbc1654077807a13bc03b8079802600e48e682b920a901de00984ab024d01ce00985bb03c6566201ec4f700120094005803d0302001444c8072807b06040028899063a03f40418078804b003c0058009000a009401e807701ea060444c842d063a06dc07e87911ba601e61bd8b2880ef00f4005800f004a2dd40c080f4807b002c00781b50352191407880250b6a03d401e8005041201dc1be82071d0608c203bc1170c1a319203ac1f90e9201d4211403d81ea00940da8013000a12e40538027063207fc3a4804f1daa0bd401e823080df01bc0d18153048e2d249a3406f81062ca46578b3880bf1834104808303d9016e002801e80af06a432280f10816295c03f4033821a0c3c18c867d009200146c1838b06d20eccb7787750ede4d7c25a400f801e004c0198257079e00444d74033801606d4007924d00da006600c81a8801f002c0da801313720b443f6800509de08dc2de81a10c0a0c3a006c013001a3cdc15d913a80170b7c004800b001e00cc10581db0bae07b402b821501be099494685d703da090c3c8821d04b235340a9814f24b6148c44f8a690fca4b640a4822c80af175c0f6862b0f22015c10e825902a6496c44e924f00ee0b249f382ca80af175c94681ec806700240078033278a002a019c00b16ba1e442eb80c51ba62fa469b8afe801f0024005944d001e00cc02d805717d22bfc3c28dd280b7002ca26803302c2016c02f8bbd17d20ddc9a281c880bf035c00d4033841607b40198d8b02c20b2c02dc0030dbd003e05f944d03ae0024005800f0066030c060805717d226a44d68aff0f0a183412685e3032232b444e83cb0282085406a88310eba1b7c5de837706b24d141b64057a78a00ce10581ed01ca183451e400b8202041406b800b289a07146568017183a003e05f82008017040406b824d002608a4044865507d61f2c3e7803300ee228c0b389052dcd002600780090016007418c81d12cf206d415f8159023e004c002816100b60c9482b84e7096e0cf41fe81f500ad016e2ec8165241259e40da805f000a59e40da8165003a0c4402d85d30bb213f418187ae80bf004c169864a80b717640b29209003a074408f801307f22e448c2400b801e00240e89679036a0afc0ac811f00260014148800b082a043419281f502be015c4b6858114c9015e009902720ba0df4646400b801e0024b3c81d1000a0a440da82bf023e004c18c86ab078657dc0058fe320c2020481b400b802657dc15f8005001629945c8907e8017004c5c8918e8013003c02d86a902b2047c344805700f600dc037800b05be08ec00481a8801700dc195805e8013056401b800b11ca0024115406f82b200dc429838108d60b7c5ab824d2631017e02f826f11e5017e08e803680b7015c147800f06320b9437c4057801e00d402c8035001e176400e8013029a0c6408f88532d4a409c5c8913a806b0014148401f96fe06a2007cc6f003e003c10c824d006e1e442a593b717a60b7c10c824d006e1e442a593b7188a024c07c401f843209345158a29006e047c0ac852b2636299c01586270c4a15f434793f4801f147c2968c73171a1c546a081a8801700dc6c585d716d9002628e8cb8800b0024005816f059e06d4009800f061e5acc188813505f608cc002879b025e10aa002c00500de004c145853d08aa166452086af04ea1bea007c00b11fe0b3c0b78013000a0a2c0da8605060e003c186842b181e1fb441a801f07c21964495401f800a0b3c009899f0516057c36c800b29ba0a2425c801f006a015c7798c231e71015e4db82bb0b3e172400640359e86451481380350b4d007e0098005059e267c145815f0db2002ca6e8289097206d400f8057056e41042cf87030b9212dc81b84030909015e7818f59234e4f7200fc2bd05721cb477b857503f61c0c24184b710f5003e00587b7059e004c0028319001e1d944e58057003e0a942ae805b04221fb202dc00500261fb416781b50eca0e8412c800b02de004c002828b051212e44cf856112860f849e18443036a1b7c00995f700b6017c0c6801702a6031404b405f87ca03ac5c882bd1ef1016e01d8b9106fe063476f403b84423cda007c00b059e06d418c8605001e0e7c3cf879b12ce12ea007c7b7059e272c00f831e80170b3c0da800b061e0cbc198820f1bae173c4c2800e80170b3c14581b500161c9c18686628017004c00287ed00160b3c14181b509de13a4918803b04aa55b4150830d2c8500ee36681850e52173c101876908de103a005c2cf050606d40bc82590e520ed2004c013137200160058003034e00240058061061e19f4144801d088e004cafb8003072a1a6c4d08239136600840c688a710b220bc00281d70716077c185400b888e002400e81b505120b3c226800b004326cc34d83e9137a00e486482ab2571002e0048447051206d4167844d011606244d9801d2bee1a6c037837f114e017c427885924561ffc0058d612036)))) (q (q (ReplayFast.packedGroup 6 0x4c016801b16be005c02d8b01112205ac3b28763176e55c4120405b8d8a029200dc05500ba00c4022967111461f3c44f87e5136226d4062852d11ee006c0b9814b0292051c06980d500f62c040058974806301540098d37289a01bc56f805b018a2bec065817306ea01ec0188af080df513402a801300de0d0c002802d00ea083c038824080eb2d4404e8073829214b409840719a6e275a037d28d043e34dc3c68055028613240028033024a05ac5d740658066132202ac20b00ba09ac00981d5050a06d469b8153000a00b4342814911421f7c11e827b041e10bc02a405d8026017406d860d036a019400b915906ee0b84034c0030fd9019606d85d70509017602e8105049a00243068105079611bc43c405d80ba06d202fc16104a205e4042920080bb017c032805c80cf03443e4807b235d01963c38525040214740fe405d80be01740098145000a005c2648343013a3a0c120405f87d62d7406c805d849a00b4349852b0c1a00aa02dc53506a9014e126824902a501362028344809700040da400b87c209641d08d37014a1d8c025816100c2058c272804d00de13141f080130352119400583d5027101361f080a5009613940b1815b03320184009825907421d9c3b282df2bd605444c782231ae212ac1888bfd0f79012e1f0855a80830c64b20830e801f1e4429692c3266a003c44f82b50292523a01dd4d301765ac2018c013000a00c2019c0051b6100c60538dcc801f14b40074029822a4f140a9401fa9fe0bda00bc017002600144dc8db12cf2005c12a801f299e0d9a00bc0cd000a224400b8767089610ec6d8852500cd005e0308005014e0c62007c017266a054a000c01f0a22111c00f8001001e14440248033292a01b40148031195500ce007801f0a2200cc02480568063003c000801f00520124019805700265254036890f0572255a007c001003e00a40079599002600c449c4027836e0604011c60d0461003e00f83888003007c00987ed001200a400f82df051e0734168801d06321b4405987dd030e003c19a83ef03f207cc07181830046111c000401f80121b44013801f003a0c6427c80c7064a13ac3a4818303d1009e00f801313720b4401383fd003a0c4418c80131372002436884ab000a00ec17f842f024a25ac0cf898c804f007c00e801313720b44188803b05fe009a01dc01d06320c4400486d10c0a20d42774027803e18ec0d4401f800a009c00f403185722432014c2df00121b4405684c90352002436880ad005220cc00485bb006e04a412681c2805300145bf8027806a00a4013810d03420b7c00486d1002600144cf815f0206171474181b6804f0b44014830f06ba1fa4013402980720b4400486d1000a49f4153855d0ada00c418780290fd253ac47d830a8063004c08696a504be1152014c21d05a200243688005061e181409b842f01e613aa013d4d1001100860099185171240c2005c647035100260058013001200844dc802700722b5c018804b005100c61878319044a0442014c009002600844dc802700720014005828f006200a4190803b05ca0c3a01dc01313722b5c14780050f6e181408883190b36068405e80e102660bf404f845504ba1e7c6144039816e02e2014c009004e004c01089b9051e002c0029679036a0804169949500da01a404f8041001600140098021137200240139679036a0b4c147809f05a2080401883190b360c440708455005253e4bb34031809a526418c9465062202f40998150804f004c01087ec804b004c013402180120a3c0058049087600840128d5d2c1a019a012c43b00920a3c0da80332c1a015c033402180120124086800b000a004420e844b061e0c64b3c83210cfa1bb437381b50a4a00c4a7582f714b900260058009000a009401d8021036a0a4401c801e8043111c009805900c2000c0108c930ed6202418c403b8026002c01289b9006a00e600e80590de206d418882d308a2086a012c013004a1fb2013c08700760af481b40258712009400580050072014c0da80a712c20c4418c80270266013c09680f7081606a2029c00b004a0e24b3c8039800a00e402c82908073053422580051306221402980a70622143451f40258026078c0058009000a56643f0801d00b216ac4b08319036a14440078b7f00e1003e16880750fb9002e0098005001606d400780250072016c16880a70d220c4418c935f0c0a0a3441a80050016003c14881cb004a06ac01e81b50072017c4ea87d9002606a46a6812325520ce201ec005014d00e601c805d007a009400581b500ca00742558013063213e40cf89b905a21ca406e82a703a658cc1884065800a003c1484039801e0014148800b036a003c004805f00721f8400e800b036a003c01281ab00be0194602803d002600140d484650c8a2dfc14684550a3a133c19c812080bf0014148826d02a90176012800f0016002402e805f035605ec0bb8179043e089c600806f00030004647406f800a0d8202fc025001e01740bd81770072002460084430fc10176012800f0332579a01ec025001e046201cc025001e002c01c803d16ea002c0da800f004a00f400288990f62004c00280a7063254dc188816319860ecc30288350fd900f64ea95b702f603b201cc68b0b6900960058009004a00f401c805d0106068c1be81ec80bb2ca41be8b4e8073) (q (ReplayFast.packedGroup 5 0x401983e1002631446b9856d001a07fc6498a3f07762682017c013005701543f64025803200041f0803306320014181802f0f5e003409e804f03f207cc19282c0801b004c006833918cd006600c8039005606d2006c025001900e600a828b00320c3400181b500c2016400981af0072062400584b90bd625b201ccdb109dd006e94686912b61006618c80030079005601a8003800600640d08013032e06740b0837900d6005200cc019080e0064048800300360794083401b80320f845c884110041006600183dd00da0434147807b00260064021820d03520554023806e8033000c086851100260f74036810d082a097c22a80632d9a5d9a001c019080e000a00cc0030036000c1fd828907c22e441478411002657dc0da82bf2b5635946ab40038006006401c80a5002e004201cc019000606d41448049035216e402b82f88033000c0098075009634dc16f831919be02944dc80390549000ea7596ef007601246c1924d00da00640018891007e010200cc019036900ee03a80ce805b001c002829103ae00ec01680330026007402ac3190fba26ba003c007005a006e16f801a800f01ec00380c5047e064c9c1404588962c5a003c045005a00cc009800708961fb2029c3f3052101160eb803b003a00b4019800500260a441e789ae8077004c01680330fd900c616f800e805b0314000800f01ae0d8c004402b80c2144200dc01b002600cc034401b802600cc120400f801e00c40da801b00ba014c3929679005614bc01682f3007614f41c0803322a900b603a805c8057017436880d90c1a0024019891f005a1a24295802a8063006c02e8d5d0369006e0da801b008a0534b3c8d5d0f2209ac5af8b01018a00b429681491b41006e033801a801f003c0da401b806201c2007c00f00be006c69b944d0026054c0a28adf00aa0dd499a851d1485006e007805f0036005c02d8153028a2c04126860d005a1c1c1bb89228037003c00d8153028a2c046bb8ade8037001400d800902d201c200dc6d1003501be08489970db20022007c0730312017c02a8045001e59e4037837516bd011636880450d520024019891e801f0624007805480eb1b44004405580360154038400f829a01cc0c49679005a003c5af407380be017436880090066247c3448d9b0059017e039805f177901ce0a68bbf05c201cc1f58b5280e759e45dc8cb3005901c602e8be880df0534033c1b51a6e0156134805500ce017c57f8bcb289a2d7401680c500f9019e0c08055005a017c0828aff00e62d7202fc01b036900c600d805500ba2f34022827316020d9499f8341176e0dec5af816100ce017a00dc03100ba) (ReplayFast.packedGroup 4 0x604015400d804a17542ed80230082016418c87ed00aa07e40f9804f00860b02000c00500020a42003c04b0002178401a40018002012c009816d07c20a2403d81bb0752003418e81b7000e1e4401781b10c1e0fec013400d809610441448013037606f47418a3300a6049a000c1bb05120a3c0258095082205b4009891f00be1a8c0ec801f0da202441f0800d080e57dc00086c1182a0f4402c83f680030c349e8800100f200646b18038801b0ea435196df04ce004c03d81bb061e005401f813f060a0d4c4d7927d001a21148ec87cf1146018c02881e30091018eb38835280bf5b7c00f84fd1d7a04ac02f8e8301660c3449989830029003e0ab8318801b0034007405f88c2003a00fc01f001d017615f824080b70afc5fe40598f5e003a02bccc3001d014e14f800e8003000433a404980025c02023c2bf0b9d010e192800e80835394007403f896a003a01ec29d001d00ee000901480730004801402f80023f8a013c0012081001e18e8007004e03f2011c023036d00960009056803300047ef401580024082006c3fb0f55000600a8001003a0c42001c03300950006000804d0029000600a801d0032000401985110026000c18c85e100aa01842ea85db13aa00640008033063204cc0028003004a00bc0b2800d060e2964029400d8032))) (q (ReplayFast.packedGroup 3 0x32b401b4003800200c4009800304b2005c01a80110336001402389b8800b00040d0801700220c3c4dc830501e5000e00080310026000c0028033002e0a44004801104c2267c0068343000e03fc01680aa801b054c0168028800f18ac00480a927da00241a193c50495000e36880330011000600980010312001c1458003051e06ac026801d035e012c1f0816313aa003417c867f0042283400c400d8002000c003828f00260a2c00e800d0376015c0228386801b001c147804b0376000400189d50fb2001c00a8983080200f4a9683f2800f0004025809b0069000602580650026001c02581bb000a000c000801d001a) (q (ReplayFast.packedGroup 2 0x54c0008259001e01840cc805b1371001e000803300121b4400b85bb006206242768d71000e03ec08d80ff0a5e254a003c2490012004c31593ed000e047c01d4005800200243688031000a0034b6d800b006d0056000879b0036373412940038002000c008c03100260004034805c800b035c00493c50f1a) (ReplayFast.packedGroup 1 0x1002200040098003003a0a2c00a828f0b7600c400b803300121b442558005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7218 u82 82),(R u1 Z3 1)⟩,⟨(R Z718 u94 94),Z4524,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1854,(R Z5610 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2744 113),Z6596,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z154,Z3701,(R Z7365 u44 44),Z154⟩,⟨(R u84 Z950 84),Z4750,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2084,(R Z5820 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6764,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3922,(R Z7646 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1264 90),Z4965,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2316 u47 47),(R Z6084 u44 44),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3125 63),(R Z6914 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4178,(R Z7759 u44 44),(R u79 Z555 79)⟩,⟨(R u22 Z1520 22),Z5145,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2545 49),Z6272,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,(R Z7070 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R (R (R Z7243 u44 44) u82 82) u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z4572,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z5661,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2801 u86 86),Z6670,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R Z7435 u94 94),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),Z4811,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2144,Z5872,Z2144,Z2144⟩,⟨Z2992,(R Z6826 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z411 1),Z4008,(R (R Z7679 u44 44) u92 92),(R u1 Z411 1)⟩,⟨Z1349,Z5004,Z1349,Z1349⟩,⟨(R u48 Z2351 48),Z6132,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3166 127),Z6945,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z606,Z4348,(R Z7790 u44 44),Z606⟩,⟨(R (R Z1655 u92 92) u94 94),Z5178,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2598 49),(R Z6408 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R Z7125 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7263 u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z761 15),(R Z4651 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1960 102),Z5712,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),Z6708,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z250 22),Z3823,(R Z7480 u44 44),(R u22 Z250 22)⟩,⟨Z1141,Z4858,Z1141,Z1141⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5982 u92 92),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3050 127),Z6854,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4074,(R Z7701 u94 94),Z459⟩,⟨Z1401,(R Z5041 u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,(R Z6989 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4432,Z7840,(R u15 Z634 15)⟩,⟨(R u102 Z1750 102),Z5454,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2658,(R Z6482 u92 92),Z2658,Z2658⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z7290 u82 82),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4724,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5750,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u88 Z2898 88),(R Z6737 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,Z7604,(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4908,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2278,Z6028,Z2278,Z2278⟩,⟨(R Z3096 u44 44),(R Z6889 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z497 90),Z4132,(R Z7729 u94 94),(R u90 Z497 90)⟩,⟨Z1492,Z5116,Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R Z6218 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7028 u44 44),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z689,(R Z4488 u106 106),Z689,Z689⟩,⟨Z1818,(R Z5492 u106 106),Z1818,Z1818⟩,⟨(R u84 Z2693 84),Z6540,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3437,(R Z7184 u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R (R (R Z7227 u82 82) u92 92) u94 94),(R u1 Z7 1)⟩,⟨(R Z722 u94 94),Z4532,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1858,Z5630,Z1858,Z1858⟩,⟨Z2755,(R Z6612 u44 44),Z2755,Z2755⟩⟩,⟨⟨(R Z164 u20 20),Z3716,(R Z7389 u44 44),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4758,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2102,Z5836,Z2102,Z2102⟩,⟨Z2965,(R Z6781 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z386 104),Z3950,(R Z7650 u92 92),(R u104 Z386 104)⟩,⟨Z1273,(R Z4984 u106 106),Z1273,Z1273⟩,⟨Z2326,Z6094,Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R Z6921 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z565,Z4188,Z7763,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5152,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6286,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z7106,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R (R Z7247 u82 82) u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z4581,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),Z5670,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),(R Z6680 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3764,(R Z7440 u94 94),(R u1 Z211 1)⟩,⟨Z1075,(R Z4831 u106 106),Z1075,Z1075⟩,⟨Z2154,Z5922,Z2154,Z2154⟩,⟨(R u90 Z3004 90),(R (R Z6834 u44 44) u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4024 u106 106),(R Z7685 u92 92),(R u1 Z423 1)⟩,⟨Z1364,Z5010,Z1364,Z1364⟩,⟨Z2358,Z6148,Z2358,Z2358⟩,⟨Z3191,(R (R Z6971 u92 92) u94 94),Z3191,Z3191⟩⟩,⟨⟨(R Z614 u92 92),Z4361,Z7795,(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5191,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6432 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R (R Z7278 u44 44) u82 82),(R u65 Z62 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4664 u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5725 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2859,(R Z6714 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),Z3830,Z7486,(R u102 Z282 102)⟩,⟨(R Z1153 u24 24),Z4881,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2219,Z5992,Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6870,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z472,Z4084,(R Z7710 u94 94),Z472⟩,⟨(R (R Z1416 u20 20) u26 26),Z5050,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6188 u82 82) u92 92),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3224,Z6995,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R Z7844 u44 44),(R u79 Z648 79)⟩,⟨Z1782,Z5461,Z1782,Z1782⟩,⟨(R Z2670 u20 20),(R Z6496 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3380,(R Z7165 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,Z7297,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4732,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2009 104),Z5766,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6744,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3873,(R Z7624 u44 44),(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4918,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6036 u82 82),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3105,Z6900,Z3105,Z3105⟩⟩,⟨⟨Z512,Z4144,Z7737,Z512⟩,⟨(R Z1496 u94 94),Z5125,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6225 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),Z7036,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4496,Z693,Z693⟩,⟨Z1834,Z5508,Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6556,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,(R (R Z7191 u82 82) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R (R Z7234 u82 82) u92 92),(R u1 Z15 1)⟩,⟨(R u15 Z728 15),Z4544,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1862 104),(R Z5637 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2774 u38 38),(R Z6656 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u84 Z177 84),Z3722,Z7414,(R u84 Z177 84)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4766,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z2130 u106 106),(R Z5844 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2976,(R Z6788 u44 44),Z2976,Z2976⟩⟩,⟨⟨(R u104 Z392 104),Z3980,(R Z7657 u92 92),(R u104 Z392 104)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),Z4991,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94)⟩,⟨Z2340,(R Z6104 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z6935 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4324,Z7767,(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6310,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7113 u44 44) u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7252 u44 44) u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z752 79),(R Z4621 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),(R Z5691 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2823 63),(R Z6688 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R Z7448 u44 44),(R u65 Z225 65)⟩,⟨(R u22 Z1084 22),Z4839,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2158 u44 44),Z5954,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3018,(R Z6838 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4040,(R Z7689 u94 94),(R u65 Z437 65)⟩,⟨Z1382,Z5018,Z1382,Z1382⟩,⟨Z2367,Z6158,Z2367,Z2367⟩,⟨Z3197,(R Z6978 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z618,Z4365,Z7814,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6453 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z7135,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7282 u82 82),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4684,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1968 102),(R Z5732 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6719 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3843,(R (R Z7583 u44 44) u94 94),Z300⟩,⟨(R u88 Z1158 88),(R Z4887 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨Z3071,(R Z6876 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z482 u26 26),Z4098,(R Z7721 u94 94),(R Z482 u26 26)⟩,⟨Z1454,Z5089,Z1454,Z1454⟩,⟨(R u49 Z2514 49),(R Z6196 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3228 u94 94),Z6999,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4468,(R Z7848 u44 44),(R u79 Z659 79)⟩,⟨Z1799,Z5470,Z1799,Z1799⟩,⟨Z2681,(R (R Z6514 u44 44) u94 94),Z2681,Z2681⟩,⟨Z3397,Z7171,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R (R Z7338 u44 44) u92 92),(R u65 Z127 65)⟩,⟨Z917,Z4739,Z917,Z917⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5773 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6754 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,Z7631,(R u79 Z346 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4954,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2295,(R Z6056 u92 92),Z2295,Z2295⟩,⟨Z3114,(R (R Z6905 u82 82) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z525 15),Z4152,Z7744,(R u15 Z525 15)⟩,⟨Z1503,Z5133,Z1503,Z1503⟩,⟨(R u113 Z2536 113),(R Z6232 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),(R Z7043 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,Z4508,Z697,Z697⟩,⟨Z1846,Z5597,Z1846,Z1846⟩,⟨(R u49 Z2719 49),Z6564,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R Z7196 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R (R Z7238 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z736 15),Z4552,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨Z2790,Z6664,Z2790,Z2790⟩⟩,⟨⟨(R u84 Z186 84),Z3746,(R Z7424 u92 92),(R u84 Z186 84)⟩,⟨Z1049,Z4802,Z1049,Z1049⟩,⟨Z2135,(R Z5851 u106 106),Z2135,Z2135⟩,⟨(R Z2987 u26 26),Z6817,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4000,(R Z7674 u92 92),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),Z4999,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94)⟩,⟨Z2345,(R Z6124 u92 92),Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z6941 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z595,Z4340,Z7783,Z595⟩,⟨Z1629,(R Z5173 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6338,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3292 127),(R Z7119 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R Z7256 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z757 79),Z4638,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5707,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2840 127),Z6700,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3797,Z7458,(R u65 Z237 65)⟩,⟨(R u22 Z1094 22),Z4851,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2203,(R Z5964 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3025 63),Z6846,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4052,(R Z7694 u94 94),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),Z5034,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2384,Z6168,Z2384,Z2384⟩,⟨Z3201,(R Z6983 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),Z4422,(R Z7835 u44 44),(R u15 Z622 15)⟩,⟨(R Z1734 u38 38),Z5443,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2645,(R Z6460 u92 92),Z2645,Z2645⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R (R Z7286 u44 44) u82 82),(R u1 Z89 1)⟩,⟨(R u79 Z790 79),Z4700,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1989,(R Z5737 u106 106),Z1989,Z1989⟩,⟨(R u88 Z2889 88),(R Z6726 u44 44),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R Z7592 u44 44),(R u15 Z309 15)⟩,⟨Z1167,Z4901,Z1167,Z1167⟩,⟨Z2240,Z6018,Z2240,Z2240⟩,⟨Z3086,Z6881,Z3086,Z3086⟩⟩,⟨⟨Z486,Z4116,(R (R Z7725 u44 44) u94 94),Z486⟩,⟨Z1470,(R Z5095 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R Z6210 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),Z7007,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z679,Z4476,Z679,Z679⟩,⟨Z1813,Z5486,Z1813,Z1813⟩,⟨(R u84 Z2688 84),(R Z6526 u94 94),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3418,(R Z7178 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z7351 u94 94),Z139⟩,⟨(R Z940 u20 20),(R Z4744 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5787,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6760 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z364,Z3885,(R (R Z7640 u92 92) u94 94),Z364⟩,⟨(R Z1259 u26 26),(R Z4959 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2304,Z6068,Z2304,Z2304⟩,⟨(R Z3121 u92 92),(R Z6909 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4164 u106 106),Z7755,(R u79 Z544 79)⟩,⟨Z1510,Z5138,Z1510,Z1510⟩,⟨Z2541,(R Z6250 u94 94),Z2541,Z2541⟩,⟨(R u127 Z3259 127),(R Z7051 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,Z4514,Z708,Z708⟩,⟨(R u104 Z1850 104),Z5603,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2733 113),(R Z6584 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3489,(R Z7200 u82 82),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7222 u44 44) u82 82),(R u1 Z4 1)⟩,⟨Z719,(R Z4525 u106 106),Z719,Z719⟩,⟨(R u104 Z1855 104),Z5614,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2745 113),Z6598,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z159,Z3703,(R Z7383 u44 44),Z159⟩,⟨(R u84 Z951 84),Z4753,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2086,(R Z5821 u106 106),Z2086,Z2086⟩,⟨(R u113 Z2955 113),Z6773,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3926,(R (R Z7647 u44 44) u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),Z4979,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2317 u47 47),Z6088,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3126 63),(R Z6915 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4180,(R Z7760 u44 44),(R u79 Z556 79)⟩,⟨(R Z1523 u26 26),Z5146,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2546 49),(R Z6276 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z7071 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7244 u82 82) u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),Z4577,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z5662,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6672,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R Z7436 u94 94),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),Z4812,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2145,Z5882,Z2145,Z2145⟩,⟨(R u90 Z2995 90),(R Z6827 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4010,(R (R Z7680 u44 44) u92 92),(R u1 Z414 1)⟩,⟨Z1350,(R Z5005 u106 106),Z1350,Z1350⟩,⟨(R u48 Z2352 48),Z6136,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3175,(R Z6959 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z609,Z4352,Z7791,Z609⟩,⟨Z1659,Z5185,Z1659,Z1659⟩,⟨(R u49 Z2607 49),Z6412,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R Z3316 u112 112),(R Z7126 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7264 u82 82),(R u1 Z43 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4652 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5714,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2850 127),Z6710,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3826,(R Z7481 u44 44),(R u22 Z259 22)⟩,⟨Z1142,Z4865,Z1142,Z1142⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5984 u92 92),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3051 127),Z6855,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,Z4076,(R Z7702 u94 94),Z460⟩,⟨Z1404,Z5042,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,(R Z6990 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),Z4440,Z7841,(R u79 Z645 79)⟩,⟨(R Z1762 u106 106),Z5456,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,(R Z6484 u92 92),Z2659,Z2659⟩,⟨Z3359,Z7161,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7291 u82 82),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4726,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5751,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u88 Z2900 88),Z6738,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,Z7611,(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4910,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2288,Z6030,Z2288,Z2288⟩,⟨(R Z3097 u44 44),(R Z6890 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z499 90),Z4138,(R Z7730 u94 94),(R u90 Z499 90)⟩,⟨Z1493,Z5117,Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z6220 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R Z7029 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4490,Z690,Z690⟩,⟨Z1821,(R Z5493 u106 106),Z1821,Z1821⟩,⟨Z2694,Z6548,Z2694,Z2694⟩,⟨Z3439,(R Z7186 u82 82),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R (R Z7228 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R Z723 u94 94),Z4534,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1859,(R Z5633 u106 106),Z1859,Z1859⟩,⟨(R u22 Z2766 22),Z6620,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R Z165 u20 20),Z3718,(R Z7390 u44 44),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4760,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2107,(R Z5838 u106 106),Z2107,Z2107⟩,⟨Z2966,(R Z6782 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3954,(R Z7651 u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,Z4986,Z1287,Z1287⟩,⟨Z2327,Z6098,Z2327,Z2327⟩,⟨(R u63 Z3138 63),Z6930,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z573,Z4318,Z7764,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5154,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6288,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),(R (R Z7107 u92 92) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R Z7248 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),Z4583,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),Z5671,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),(R Z6682 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3765,(R Z7441 u94 94),(R u1 Z212 1)⟩,⟨(R u22 Z1081 22),Z4835,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2155,Z5930,Z2155,Z2155⟩,⟨(R u90 Z3006 90),(R Z6835 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z424 1),Z4028,(R Z7686 u92 92),(R u1 Z424 1)⟩,⟨Z1366,Z5011,Z1366,Z1366⟩,⟨(R u48 Z2360 48),(R Z6152 u44 44),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3194,(R Z6972 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z615 u92 92),Z4362,Z7796,(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6440,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7279 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z766 15),(R Z4668 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5729,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2860,Z6715,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z288 102),Z3831,Z7488,(R u102 Z288 102)⟩,⟨(R Z1154 u24 24),Z4882,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R u127 Z3062 127),Z6873,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z477,Z4092,(R (R Z7718 u44 44) u94 94),Z477⟩,⟨(R (R Z1420 u20 20) u26 26),Z5054,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z6190 u82 82) u94 94),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R Z3225 u94 94),(R Z6996 u44 44),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4460,(R Z7845 u44 44),(R u79 Z656 79)⟩,⟨Z1783,Z5462,Z1783,Z1783⟩,⟨(R Z2671 u20 20),(R Z6504 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3392,(R Z7166 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,Z7298,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4733,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2010 104),(R Z5769 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6749 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3874,(R Z7625 u44 44),(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4919,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2292 u106 106),Z6040,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3108,(R Z6901 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),Z4146,Z7739,(R u15 Z518 15)⟩,⟨(R Z1497 u94 94),Z5127,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6226 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R Z7038 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4502,Z694,Z694⟩,⟨(R (R Z1843 u40 40) u44 44),Z5587,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6558,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,(R Z7192 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R (R Z7235 u82 82) u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z4546,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1863 104),Z5645,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2781,Z6658,Z2781,Z2781⟩⟩,⟨⟨(R u84 Z181 84),Z3733,Z7417,(R u84 Z181 84)⟩,⟨Z1023,Z4767,Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z5845 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2977,Z6790,Z2977,Z2977⟩⟩,⟨⟨(R u88 Z393 88),Z3990,(R Z7659 u92 92),(R u88 Z393 88)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z4994,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨Z2342,Z6108,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6936,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4326,Z7768,(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5170,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6316,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),(R Z7116 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7253 u82 82),Z35⟩,⟨(R u79 Z753 79),(R Z4624 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,Z5700,Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6692,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,Z7449,(R u65 Z226 65)⟩,⟨(R u22 Z1085 22),Z4847,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2159 u44 44),Z5956,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3019 63),Z6842,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R Z7691 u94 94),(R u65 Z440 65)⟩,⟨Z1387,Z5019,Z1387,Z1387⟩,⟨(R Z2373 u38 38),Z6160,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3198,(R Z6980 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z619 15),Z4366,Z7817,(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6454 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z7136,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R (R Z7283 u44 44) u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z4688,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1970 102),(R Z5733 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6720 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3847,(R Z7585 u94 94),(R u15 Z302 15)⟩,⟨(R u88 Z1159 88),(R Z4888 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2236,Z6008,Z2236,Z2236⟩,⟨Z3073,(R Z6877 u44 44),Z3073,Z3073⟩⟩,⟨⟨(R Z483 u26 26),Z4100,(R Z7722 u94 94),(R Z483 u26 26)⟩,⟨Z1456,Z5090,Z1456,Z1456⟩,⟨(R u49 Z2515 49),(R Z6198 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3229 u94 94),Z7000,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4470,Z7850,(R u79 Z660 79)⟩,⟨Z1808,Z5471,Z1808,Z1808⟩,⟨(R u84 Z2682 84),(R Z6520 u94 94),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3399,Z7172,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R (R Z7348 u44 44) u94 94),(R u65 Z128 65)⟩,⟨Z934,Z4740,Z934,Z934⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5781,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2929 49),(R Z6755 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z349,Z3879,Z7632,Z349⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨Z2300,(R Z6058 u94 94),Z2300,Z2300⟩,⟨Z3118,(R (R Z6906 u82 82) u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z531 15),Z4158,Z7746,(R u15 Z531 15)⟩,⟨Z1504,Z5135,Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6234,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z7047 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4510,Z702,Z702⟩,⟨Z1847,Z5598,Z1847,Z1847⟩,⟨(R u113 Z2727 113),Z6568,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R (R Z7197 u44 44) u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R (R Z7239 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4558,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1885,Z5655,Z1885,Z1885⟩,⟨(R u102 Z2791 102),Z6666,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u84 Z187 84),Z3756,(R (R Z7429 u44 44) u92 92),(R u84 Z187 84)⟩,⟨Z1063,Z4803,Z1063,Z1063⟩,⟨Z2141,(R Z5852 u106 106),Z2141,Z2141⟩,⟨(R Z2989 u26 26),(R Z6819 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4002,(R Z7675 u92 92),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,Z5000,Z1341,Z1341⟩,⟨Z2347,(R Z6126 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6942,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z600,(R Z4341 u106 106),(R Z7787 u44 44),Z600⟩,⟨(R Z1630 u24 24),(R Z5175 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2593 u82 82),Z6340,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3294 127),(R Z7122 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R (R Z7260 u44 44) u82 82),(R u1 Z39 1)⟩,⟨Z758,Z4640,Z758,Z758⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5709,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2841 127),Z6702,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,Z7459,(R u65 Z239 65)⟩,⟨(R u22 Z1095 22),(R Z4852 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2204,Z5968,Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z6847,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4062,(R Z7695 u94 94),(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),(R Z5037 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2394 102),(R Z6170 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3202,(R Z6986 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z631 15),Z4424,(R Z7836 u44 44),(R u15 Z631 15)⟩,⟨(R Z1735 u38 38),(R Z5447 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,(R Z6472 u92 92),Z2647,Z2647⟩,⟨Z3351,(R Z7147 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R Z7287 u82 82),(R u1 Z90 1)⟩,⟨(R u79 Z792 79),Z4704,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1990,Z5744,Z1990,Z1990⟩,⟨(R u88 Z2892 88),Z6728,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3858,Z7596,(R u15 Z315 15)⟩,⟨Z1168,Z4902,Z1168,Z1168⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨(R Z3092 u44 44),Z6882,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u90 Z488 90),Z4118,(R (R Z7726 u44 44) u94 94),(R u90 Z488 90)⟩,⟨Z1471,Z5099,Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z6212 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z7022 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z680,Z4482,Z680,Z680⟩,⟨Z1814,(R Z5488 u106 106),Z1814,Z1814⟩,⟨(R u84 Z2689 84),(R Z6528 u94 94),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3420,(R Z7179 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z7356,Z141⟩,⟨(R Z941 u20 20),Z4746,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5788,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6761 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3886,(R (R Z7641 u92 92) u94 94),(R Z374 u24 24)⟩,⟨(R Z1260 u26 26),Z4961,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2312,Z6078,Z2312,Z2312⟩,⟨(R Z3122 u92 92),(R Z6911 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z545 79),Z4168,Z7756,(R u79 Z545 79)⟩,⟨(R u22 Z1514 22),Z5140,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),(R Z7052 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,Z4515,Z710,Z710⟩,⟨(R u104 Z1851 104),Z5605,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2738 113),Z6588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R Z7201 u82 82),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7224 u82 82),(R u1 Z5 1)⟩,⟨(R Z720 u94 94),(R Z4526 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z1856 104),Z5615,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2750,Z6600,Z2750,Z2750⟩⟩,⟨⟨(R Z162 u20 20),Z3704,Z7387,(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z4755,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2087,(R Z5822 u106 106),Z2087,Z2087⟩,⟨(R u113 Z2956 113),(R Z6774 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3930,(R Z7648 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1267 90),Z4981,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2318 u47 47),Z6090,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3127 63),(R Z6916 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4184,(R Z7761 u44 44),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5147,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6280,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),Z7080,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7245 u82 82) u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),Z4579,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),(R Z5665 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6676 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R Z7438 u94 94),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),Z4827,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2146,(R Z5886 u82 82),Z2146,Z2146⟩,⟨(R u90 Z2998 90),(R Z6829 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4012,(R (R Z7681 u44 44) u92 92),(R u1 Z415 1)⟩,⟨Z1355,Z5007,Z1355,Z1355⟩,⟨Z2354,Z6140,Z2354,Z2354⟩,⟨Z3177,(R Z6960 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z612 u92 92),Z4358,Z7793,(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5186,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,(R Z7127 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R (R Z7267 u44 44) u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z763 15),(R Z4653 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5715,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2852 127),Z6712,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3827,Z7484,(R u22 Z261 22)⟩,⟨(R Z1150 u24 24),Z4866,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2217,(R Z5988 u94 94),Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6858 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z463,Z4078,(R Z7703 u94 94),Z463⟩,⟨Z1413,Z5048,Z1413,Z1413⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6184 u82 82),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3215,(R Z6991 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z646 79),(R Z4444 u106 106),Z7842,(R u79 Z646 79)⟩,⟨Z1765,(R Z5457 u106 106),Z1765,Z1765⟩,⟨Z2664,(R Z6492 u92 92),Z2664,Z2664⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R Z7292 u82 82),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4728,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),Z5752,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6742,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,Z7619,(R u79 Z334 79)⟩,⟨(R u88 Z1217 88),(R Z4914 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6032,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3099,Z6891,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z502 90),Z4140,(R Z7732 u94 94),(R u90 Z502 90)⟩,⟨(R Z1494 u94 94),(R Z5120 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6222 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z7030 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,Z4492,Z691,Z691⟩,⟨Z1822,Z5506,Z1822,Z1822⟩,⟨Z2700,(R Z6552 u44 44),Z2700,Z2700⟩,⟨Z3452,(R Z7189 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R (R Z7229 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z4536,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1860,(R Z5635 u106 106),Z1860,Z1860⟩,⟨(R u22 Z2768 22),Z6628,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z167 u20 20),Z3719,(R Z7412 u94 94),(R Z167 u20 20)⟩,⟨(R u84 Z1006 84),(R Z4761 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2108,(R Z5840 u106 106),Z2108,Z2108⟩,⟨Z2968,Z6783,Z2968,Z2968⟩⟩,⟨⟨Z390,Z3976,(R Z7654 u92 92),Z390⟩,⟨(R u90 Z1324 90),Z4988,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2328,Z6100,Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z6933,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,Z4320,Z7765,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5155,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),Z6292,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7108 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R Z7249 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),Z4584,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),Z5686,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2820 63),(R Z6684 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3767,(R Z7442 u94 94),(R u1 Z213 1)⟩,⟨(R u22 Z1082 22),Z4836,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2156,(R Z5934 u44 44),Z2156,Z2156⟩,⟨(R u90 Z3009 90),(R Z6836 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4032,(R Z7687 u92 92),(R u1 Z426 1)⟩,⟨Z1367,Z5013,Z1367,Z1367⟩,⟨(R u48 Z2361 48),Z6154,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3195,(R Z6976 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R Z616 u92 92),Z4363,Z7804,(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6446,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,(R Z7132 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R Z7280 u82 82),(R u65 Z65 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4672 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5730,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2880 u40 40),Z6716,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z3832,(R Z7572 u92 92),(R u102 Z291 102)⟩,⟨Z1155,(R Z4884 u106 106),Z1155,Z1155⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨(R u127 Z3063 127),(R Z6874 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4093 u106 106),(R Z7719 u94 94),(R Z480 u26 26)⟩,⟨Z1447,Z5055,Z1447,Z1447⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z6192 u82 82) u94 94),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3226 u94 94),Z6997,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4464,(R Z7846 u44 44),(R u79 Z657 79)⟩,⟨Z1788,Z5463,Z1788,Z1788⟩,⟨(R Z2672 u20 20),(R Z6510 u94 94),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3394,Z7167,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,Z7305,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4736,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z5771 u106 106),Z2029,Z2029⟩,⟨Z2912,(R (R Z6752 u82 82) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R Z7626 u44 44),(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4920,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2293 u112 112),Z6042,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3109,(R Z6902 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z519 15),Z4148,Z7740,(R u15 Z519 15)⟩,⟨Z1499,Z5128,Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z6228 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4504,Z695,Z695⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5591 u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2712 49),Z6560,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3462,(R Z7193 u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R (R Z7236 u82 82) u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4548,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1864,Z5650,Z1864,Z1864⟩,⟨(R u102 Z2782 102),Z6660,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u84 Z183 84),Z3735,Z7422,(R u84 Z183 84)⟩,⟨(R u22 Z1025 22),Z4800,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2133 u106 106),(R Z5846 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2979,Z6791,Z2979,Z2979⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3992,(R (R Z7662 u44 44) u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4995 u106 106),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2343,Z6112,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6937,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4328,(R Z7771 u44 44),(R Z590 u44 44)⟩,⟨Z1606,Z5171,Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R Z6330 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7117 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R Z7254 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z754 79),Z4628,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5705,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2834 127),Z6696,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,Z7450,(R u65 Z227 65)⟩,⟨(R u22 Z1086 22),Z4848,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2162 u44 44),Z5960,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6843 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R (R Z7692 u44 44) u94 94),(R u65 Z441 65)⟩,⟨(R Z1388 u92 92),Z5020,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2382 102),Z6162,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3199,(R Z6981 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z620 15),Z4367,(R Z7833 u44 44),(R u15 Z620 15)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6456 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R Z7140 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3637,(R (R Z7284 u44 44) u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z787 79),Z4692,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),(R Z5735 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6721,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3848,(R Z7586 u94 94),(R u15 Z305 15)⟩,⟨(R u88 Z1161 88),Z4896,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2237,(R Z6012 u44 44),Z2237,Z2237⟩,⟨Z3080,Z6879,Z3080,Z3080⟩⟩,⟨⟨(R Z484 u26 26),Z4104,(R (R Z7723 u44 44) u94 94),(R Z484 u26 26)⟩,⟨Z1468,Z5091,Z1468,Z1468⟩,⟨(R u49 Z2518 49),(R Z6200 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),(R Z7004 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4472,Z7851,Z669⟩,⟨Z1809,Z5472,Z1809,Z1809⟩,⟨(R u84 Z2683 84),(R Z6522 u94 94),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3412,(R Z7173 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7349 u94 94),(R u65 Z129 65)⟩,⟨Z937,Z4741,Z937,Z937⟩,⟨(R u104 Z2063 104),Z5782,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2932 49),(R Z6758 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3880,(R (R Z7633 u92 92) u94 94),Z353⟩,⟨Z1247,Z4956,Z1247,Z1247⟩,⟨Z2302,Z6062,Z2302,Z2302⟩,⟨(R Z3119 u92 92),(R Z6907 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z539 79),Z4160,Z7747,(R u79 Z539 79)⟩,⟨(R u22 Z1508 22),Z5136,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z4512,Z704,Z704⟩,⟨Z1848,Z5600,Z1848,Z1848⟩,⟨(R u113 Z2731 113),Z6572,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R Z7198 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R (R Z7240 u82 82) u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z4560,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R Z5656 u106 106),Z1886,Z1886⟩,⟨(R u102 Z2793 102),Z6668,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z189,Z3758,(R Z7432 u92 92),Z189⟩,⟨Z1064,(R Z4806 u106 106),Z1064,Z1064⟩,⟨Z2142,Z5856,Z2142,Z2142⟩,⟨(R Z2990 u26 26),(R Z6820 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z406,Z4004,(R Z7677 u92 92),Z406⟩,⟨Z1343,Z5001,Z1343,Z1343⟩,⟨Z2348,(R Z6128 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6943,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z602,(R Z4343 u106 106),(R Z7788 u44 44),Z602⟩,⟨(R Z1631 u24 24),(R Z5176 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6342,Z2594,Z2594⟩,⟨(R u127 Z3295 127),(R (R Z7123 u44 44) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,(R Z7261 u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z759 15),Z4644,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1958 102),(R Z5710 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),Z6704,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z3810,Z7475,Z244⟩,⟨(R u22 Z1096 22),Z4853,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5970,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3045 127),(R Z6851 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4064,(R Z7696 u94 94),(R u65 Z450 65)⟩,⟨Z1393,(R Z5039 u106 106),Z1393,Z1393⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6172 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3203,(R (R Z6987 u44 44) u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z632 15),Z4426,Z7837,(R u15 Z632 15)⟩,⟨Z1736,Z5452,Z1736,Z1736⟩,⟨Z2652,(R (R Z6474 u44 44) u92 92),Z2652,Z2652⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7288 u82 82),(R u1 Z91 1)⟩,⟨(R Z810 u112 112),Z4706,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1993,Z5745,Z1993,Z1993⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6729,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3860,Z7599,(R u15 Z318 15)⟩,⟨Z1181,Z4903,Z1181,Z1181⟩,⟨Z2276,Z6024,Z2276,Z2276⟩,⟨(R Z3094 u44 44),Z6883,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4120,(R Z7727 u94 94),(R u90 Z491 90)⟩,⟨Z1490,Z5100,Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),Z7024,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z686,Z4484,Z686,Z686⟩,⟨Z1815,(R Z5489 u106 106),Z1815,Z1815⟩,⟨Z2690,(R Z6532 u94 94),Z2690,Z2690⟩,⟨Z3432,(R Z7182 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3688,(R Z7357 u44 44),Z146⟩,⟨(R u84 Z948 84),Z4748,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5817 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6762 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3903,(R Z7643 u92 92),(R Z375 u40 40)⟩,⟨Z1261,Z4963,Z1261,Z1261⟩,⟨Z2313,Z6080,Z2313,Z2313⟩,⟨(R Z3123 u92 92),(R (R Z6912 u44 44) u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z550 79),Z4170,Z7757,(R u79 Z550 79)⟩,⟨(R u22 Z1515 22),(R Z5141 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,Z4516,Z712,Z712⟩,⟨Z1852,Z5606,Z1852,Z1852⟩,⟨(R u113 Z2739 113),Z6590,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R (R Z7216 u82 82) u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7226 u82 82),(R u1 Z6 1)⟩,⟨(R Z721 u94 94),(R Z4528 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 Z1857 104),Z5616,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2753,Z6608,Z2753,Z2753⟩⟩,⟨⟨Z163,Z3710,(R Z7388 u44 44),Z163⟩,⟨Z969,Z4757,Z969,Z969⟩,⟨Z2095,Z5831,Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6780,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z3946 u106 106),(R Z7649 u92 92),(R u88 Z382 88)⟩,⟨(R u90 Z1268 90),Z4983,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2319 u47 47),Z6092,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3128 63),Z6917,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,Z4186,(R Z7762 u44 44),Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5150 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6284,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7101,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R (R Z7246 u82 82) u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),Z4580,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5669,Z1897,Z1897⟩,⟨(R u63 Z2811 63),(R Z6678 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3763,(R (R Z7439 u44 44) u94 94),(R u1 Z207 1)⟩,⟨(R Z1074 u86 86),Z4828,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2153,Z5918,Z2153,Z2153⟩,⟨Z3002,(R Z6830 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z421 1),Z4020,(R Z7684 u92 92),(R u1 Z421 1)⟩,⟨Z1356,Z5009,Z1356,Z1356⟩,⟨Z2355,Z6146,Z2355,Z2355⟩,⟨Z3186,Z6970,Z3186,Z3186⟩⟩,⟨⟨Z613,Z4360,Z7794,Z613⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5190,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6428,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R Z7270 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z764 15),(R Z4656 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5716,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨(R Z269 u38 38),Z3829,Z7485,(R Z269 u38 38)⟩,⟨(R Z1151 u24 24),Z4867,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2218,Z5990,Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z6869 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z466,Z4080,(R (R Z7707 u44 44) u94 94),Z466⟩,⟨(R (R Z1415 u20 20) u26 26),Z5049,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z6186 u82 82) u92 92),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3220,Z6992,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z647 79),Z4448,(R Z7843 u44 44),(R u79 Z647 79)⟩,⟨Z1770,Z5458,Z1770,Z1770⟩,⟨(R Z2669 u20 20),(R Z6494 u94 94),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3375,(R Z7163 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z7296 u94 94),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4730,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2007 104),Z5763,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2903 88),(R Z6743 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3869,Z7622,(R u79 Z335 79)⟩,⟨(R u88 Z1218 88),Z4916,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6034 u82 82),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3100,(R Z6896 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R Z507 u106 106),Z4142,(R Z7736 u44 44),(R Z507 u106 106)⟩,⟨(R Z1495 u94 94),Z5124,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6224 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z7034,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨Z1828,Z5507,Z1828,Z1828⟩,⟨(R u49 Z2705 49),Z6553,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3456,(R (R Z7190 u82 82) u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R (R (R Z7233 u44 44) u82 82) u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z727 15),Z4542,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1861 104),(R Z5636 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u22 Z2771 22),(R Z6654 u44 44),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u84 Z175 84),Z3721,Z7413,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4765,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2121,(R Z5842 u106 106),Z2121,Z2121⟩,⟨Z2971,Z6784,Z2971,Z2971⟩⟩,⟨⟨(R u88 Z391 88),Z3978,(R (R Z7655 u44 44) u92 92),(R u88 Z391 88)⟩,⟨(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),Z4990,(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u82 82) 90) u92 92) u94 94)⟩,⟨Z2338,(R Z6102 u82 82),Z2338,Z2338⟩,⟨Z3149,(R Z6934 u92 92),Z3149,Z3149⟩⟩,⟨⟨Z582,Z4322,Z7766,Z582⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5156,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6306 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),(R Z7112 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3587,(R Z7251 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4588,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),(R Z5690 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),(R Z6686 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,Z7444,(R u65 Z221 65)⟩,⟨(R u22 Z1083 22),Z4838,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2157 u44 44),Z5942,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3012 u106 106),(R Z6837 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R Z7688 u94 94),(R u65 Z434 65)⟩,⟨Z1381,(R Z5014 u106 106),Z1381,Z1381⟩,⟨(R u48 Z2364 48),Z6156,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3196,(R (R Z6977 u44 44) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R Z617 u92 92),Z4364,Z7812,(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6448,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,Z7133,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R Z7281 u82 82),(R u65 Z66 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4676,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1967 102),Z5731,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6718,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,(R (R Z7573 u44 44) u92 92),(R Z294 u86 86)⟩,⟨(R u88 Z1156 88),(R Z4886 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2229,Z6000,Z2229,Z2229⟩,⟨Z3068,(R Z6875 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z481,(R Z4096 u106 106),(R Z7720 u94 94),Z481⟩,⟨Z1452,Z5056,Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6194 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u94 94),Z6998,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4466,(R Z7847 u44 44),(R u79 Z658 79)⟩,⟨Z1789,(R Z5466 u106 106),Z1789,Z1789⟩,⟨(R Z2673 u20 20),(R Z6512 u94 94),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3395,Z7169,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R Z7333 u92 92),(R u65 Z126 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4738,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5772 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2920 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3876,Z7629,(R u79 Z344 79)⟩,⟨(R u88 Z1228 88),Z4953,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6054 u92 92),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3111,(R Z6904 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z524 15),Z4149,(R Z7743 u44 44),(R u15 Z524 15)⟩,⟨(R u22 Z1502 22),(R Z5131 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2535 113),(R Z6230 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,Z4506,Z696,Z696⟩,⟨(R u104 Z1845 104),Z5596,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2717 49),Z6562,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3463,(R Z7194 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R (R Z7237 u82 82) u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z735 15),Z4550,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1868,Z5652,Z1868,Z1868⟩,⟨(R u102 Z2787 102),Z6662,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u84 Z184 84),Z3745,(R (R Z7423 u92 92) u94 94),(R u84 Z184 84)⟩,⟨Z1038,Z4801,Z1038,Z1038⟩,⟨(R Z2134 u106 106),(R Z5850 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2986,(R Z6813 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R u104 Z397 104),Z3998,(R (R Z7673 u44 44) u92 92),(R u104 Z397 104)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z4997,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2344,Z6120,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6940,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z593,Z4332,(R Z7782 u44 44),Z593⟩,⟨(R Z1627 u24 24),(R Z5172 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),Z6334,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),(R Z7118 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7255 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),Z4632,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5706,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2837 127),Z6698,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z7451,(R u65 Z232 65)⟩,⟨(R u22 Z1093 22),Z4849,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2189,(R Z5962 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6844,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4048,(R Z7693 u94 94),(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),(R Z5029 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2383 102),Z6164,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3200,(R Z6982 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),Z4368,(R Z7834 u44 44),(R u15 Z621 15)⟩,⟨(R Z1733 u38 38),Z5442,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6458 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z7141,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R Z7285 u44 44) u82 82),Z88⟩,⟨(R u79 Z789 79),Z4698,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R Z5736 u106 106),Z1977,Z1977⟩,⟨Z2886,Z6722,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R Z7587 u94 94),(R u15 Z308 15)⟩,⟨(R u88 Z1162 88),Z4897,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨Z3082,Z6880,Z3082,Z3082⟩⟩,⟨⟨(R Z485 u26 26),Z4112,(R (R Z7724 u44 44) u94 94),(R Z485 u26 26)⟩,⟨Z1469,Z5092,Z1469,Z1469⟩,⟨(R u49 Z2520 49),(R Z6204 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3233 63),Z7006,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4474,Z7852,Z671⟩,⟨Z1812,(R Z5481 u106 106),Z1812,Z1812⟩,⟨Z2687,(R Z6524 u94 94),Z2687,Z2687⟩,⟨Z3417,(R (R Z7177 u82 82) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R Z7350 u94 94),(R u65 Z130 65)⟩,⟨(R Z938 u20 20),Z4743,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2066 104),Z5786,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2940 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z3881,(R (R (R Z7638 u44 44) u92 92) u94 94),Z354⟩,⟨(R Z1257 u26 26),Z4958,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2303,Z6064,Z2303,Z2303⟩,⟨(R Z3120 u92 92),(R Z6908 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4162 u106 106),(R Z7754 u44 44),(R u79 Z543 79)⟩,⟨(R u22 Z1509 22),Z5137,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2540 113),(R Z6248 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3258 127),(R Z7049 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4513,Z706,Z706⟩,⟨(R u104 Z1849 104),(R Z5601 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2732 113),Z6580,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3488,(R Z7199 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R (R Z7242 u82 82) u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),(R Z4564 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1887,Z5660,Z1887,Z1887⟩,⟨(R u102 Z2796 102),Z6669,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z194,Z3759,(R Z7434 u94 94),Z194⟩,⟨Z1065,Z4810,Z1065,Z1065⟩,⟨Z2143,Z5868,Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R (R Z6824 u44 44) u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4006,(R (R Z7678 u44 44) u92 92),(R u1 Z408 1)⟩,⟨Z1344,Z5002,Z1344,Z1344⟩,⟨(R u48 Z2349 48),Z6130,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3165 127),Z6944,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z604,(R Z4344 u106 106),(R Z7789 u44 44),Z604⟩,⟨(R u88 Z1652 88),(R Z5177 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2597 49),Z6344,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R Z7124 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7262 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z760 15),Z4648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1959 102),Z5711,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),Z6706,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3813,(R Z7479 u44 44),Z247⟩,⟨Z1129,Z4857,Z1129,Z1129⟩,⟨(R (R Z2211 u44 44) u47 47),Z5980,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3049 127),Z6852,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4072,(R (R Z7700 u44 44) u94 94),(R u65 Z452 65)⟩,⟨Z1400,(R Z5040 u106 106),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,(R Z6988 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z633 15),Z4428,Z7839,(R u15 Z633 15)⟩,⟨(R Z1737 u38 38),Z5453,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2655,(R (R Z6476 u44 44) u92 92),Z2655,Z2655⟩,⟨Z3353,(R Z7158 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7289 u82 82),(R u1 Z92 1)⟩,⟨Z811,Z4708,Z811,Z811⟩,⟨(R (R Z1999 u40 40) u47 47),Z5746,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u104 Z2897 104),(R Z6731 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7600 u44 44),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4906,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2277,Z6026,Z2277,Z2277⟩,⟨(R Z3095 u44 44),(R Z6884 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z496,Z4130,(R Z7728 u94 94),Z496⟩,⟨Z1491,Z5101,Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),(R Z7027 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,(R Z4486 u106 106),Z688,Z688⟩,⟨Z1817,(R Z5491 u106 106),Z1817,Z1817⟩,⟨(R u84 Z2691 84),Z6536,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3434,(R (R Z7183 u44 44) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z152,Z3697,Z7360,Z152⟩,⟨(R u84 Z949 84),Z4749,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5818 u106 106),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6763 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3914,(R Z7644 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),Z4964,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2315,(R Z6082 u44 44),Z2315,Z2315⟩,⟨Z3124,(R Z6913 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4172,Z7758,(R u79 Z551 79)⟩,⟨Z1516,Z5143,Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6264,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z7062,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4522,Z715,Z715⟩,⟨Z1853,Z5607,Z1853,Z1853⟩,⟨(R u113 Z2743 113),Z6592,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R Z7217 u82 82),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
