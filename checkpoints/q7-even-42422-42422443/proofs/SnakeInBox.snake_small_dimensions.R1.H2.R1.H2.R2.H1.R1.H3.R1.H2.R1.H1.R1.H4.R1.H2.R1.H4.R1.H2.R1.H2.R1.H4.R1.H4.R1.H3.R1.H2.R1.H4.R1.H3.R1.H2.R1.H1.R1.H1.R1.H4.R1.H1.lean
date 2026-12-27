import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 101160975827000) (lf 57349)) (node (lf 1368227) (lf 113262784806990) (lf 1368227) (lf 1368227)) (node (lf 15101190345) (lf 981883680853491752) (lf 15101190345) (lf 15101190345)) (node (lf 68727597867109) (lf 120955406614536) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79791760605869320014209030) (lf 3342709) (lf 1044956066809086040) (lf 79791760605869320014209030)) (node (lf 63225610018867) (lf 100059182383120) (lf 63225610018867) (lf 63225610018867)) (node (lf 104576584825608357357961242) (lf 119854284357678) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 6125057704176870785044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 107214866432024) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 123151745089560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 8265123239698251857992) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 7748434241857140441124) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 7516741672) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1116978477548240924) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 630578720528236552) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1044926379994873894) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3539287) (lf 8560280143281303289912) (lf 1204363)) (node (lf 30239321546759) (lf 119859854573658) (lf 30239321546759) (lf 30239321546759)) (node (lf 14430134419) (lf 963880277192015912) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 9003074032256896827400) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 98963563118608) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 9297996781644673400884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 7453250299084138692628) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925139) (lf 138551552344088) (lf 12147925139) (lf 12147925139)) (node (lf 31339772715033) (lf 837768490630152216) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258149) (lf 1008923971792142422) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 1044925280483246116) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736230924) (lf 117658683621422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 810733702350274588) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194667) (lf 6567779555349635563528) (lf 7584194667) (lf 7584194667)) (node (lf 3244331) (lf 9003056034351061729318) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1044956066809086012) (lf 10000375941)) (node (lf 31338833158153) (lf 3087204368) (lf 31338833158153) (lf 31338833158153)) (node (lf 48934106488855) (lf 1117015860944044072) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 93467883945996) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 13086605328) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 1008919572671741968) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353243) (lf 1116991671688364084) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 1098959680723976212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 102262098051096) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449927751) (lf 9932890132) (lf 7449927751) (lf 7449927751)) (node (lf 3178765) (lf 8707809048879858073636) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 963877534721294388) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 9298059818845317169180) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 8117315064743311228936) (lf 7449927727) (lf 7449927727)) (node (lf 3424565) (lf 9003074050948594499626) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 134153975529546) (lf 13355901063)) (node (lf 1400997) (lf 981870486713761808) (lf 1400997) (lf 1400997)) (node (lf 53332287348761) (lf 100063074762798) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528305946681) (lf 115458116829196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224988445433233416) (lf 136352529055760) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 85764591550488) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843297) (lf 9298059835337991585850) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 91270471270436) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210760) (lf 100066497314856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860061) (lf 123152819290136) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227497) (lf 778328) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424537) (lf 97867675353126) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 1135014320695902262) (lf 1318945) (lf 1318945)) (node (lf 182525104832524) (lf 9298275991627431346204) (lf 182525104832524) (lf 182525104832524)) (node (lf 7852679251) (lf 101164197019656) (lf 7852679251) (lf 7852679251)) (node (lf 3326269) (lf 11946098738) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 1098979471933276216) (lf 155659)) (node (lf 29139809902597) (lf 981902379597906006) (lf 29139809902597) (lf 29139809902597)) (node (lf 1835214) (lf 1135006070465789992) (lf 1835214) (lf 1835214)) (node (lf 13724936103172250681396) (lf 7748542312855034740744) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 109960357789828) (lf 3424633) (lf 8707908158857985982556) (lf 109960357789828)) (node (lf 92487031319405306755432466) (lf 119852807602192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439131) (lf 1117015860944044078) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180968632) (lf 90169885884436) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7748434236364146507923) (lf 117660831105048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 98959536537624) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 9150593976835685220424) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 8707664933691781955620) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537051025421) (lf 136347495456808) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 900805692213280796) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 9002641686692668473352) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 115459861659686) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3293529) (lf 9003074058645175894072) (lf 1597587)) (node (lf 127005875298439) (lf 123156241973344) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443482323) (lf 1117002666804314152) (lf 16443482323) (lf 16443482323)) (node (lf 16443547829) (lf 666609716570521612) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 981884780365135888) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555816989) (lf 927840486801653812) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 7305712375291212873748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 85766403637276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119913) (lf 1008905279020367896) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906709733) (lf 9298276023513268551766) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 111061680865316) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 123156241842222) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 8264961085922410414108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 7748371176069194350600) (lf 8389533805) (lf 8389533805)) (node (lf 3359023) (lf 11408998442) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3514795) (lf 111063962566726) (lf 1105927)) (node (lf 10920940896786378440740) (lf 109955994812432) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 103367511432038939215052822) (lf 1135043453861691432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 828739301277106188) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 102265520603152) (lf 5301739535) (lf 5301739535)) (node (lf 64324987297813) (lf 117655261069328) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101304989) (lf 8264979114614571089974) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245789) (lf 9932832788) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31337759301653) (lf 107212853608476) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550600218) (lf 1008916274136809496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 11140849702) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 1098968476817227812) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 98966986162228) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 927827292662120476) (lf 120410416439435) (lf 120410416439435)) (node (lf 131407344877774) (lf 6789167505832317108232) (lf 131407344877774) (lf 131407344877774)) (node (lf 3473719) (lf 8560118010396182773810) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 134154512400466) (lf 13745036271623)) (node (lf 1351821) (lf 98959536488464) (lf 1351821) (lf 1351821)) (node (lf 66526963769417) (lf 1008916274136809518) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 129751768203276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1204243) (lf 107212852920344) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319124) (lf 900805692213133336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450695200) (lf 9298167921729048674362) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056831) (lf 8707610890496253411364) (lf 1056831) (lf 1056831))) (node (node (lf 6107144219) (lf 109955995164712) (lf 6107144219) (lf 6107144219)) (node (lf 11658900734477227950108) (lf 138546787516440) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 66527500509225) (lf 15838576735) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 9002812839971183280166) (lf 3375389) (lf 3375389))) (node (node (lf 2214797329) (lf 1008908582051905594) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 109955994992680) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691)) (node (lf 3211591) (lf 134152364916786) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 12348751928) (lf 1138821)) (node (lf 10773348921001831055364) (lf 117660831318102) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63227757748243) (lf 1116992771199516712) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028083) (lf 9002920909869565952008) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 102816485367955) (lf 138546786975760) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855819) (lf 1135043453861691438) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 9002749779680795328532) (lf 8389615675) (lf 8389615675))) (node (node (lf 83417800140907063963435012) (lf 123158389325848) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685277862) (lf 113254932529176) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1925315) (lf 9298276015816687157320) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 828752497295687716) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 98966985670702) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1116978477548290076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 81372987424776) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 129753513033766) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 720956) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1135030262339436640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16376365266) (lf 1008923970718318632) (lf 16376365266) (lf 16376365266)) (node (lf 8121147495) (lf 8560027917512914272268) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944059559947) (lf 123156241842243) (lf 15944059559947) (lf 15944059559947)) (node (lf 29140480991253) (lf 981886979388424208) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389402717) (lf 9298122882434240004148) (lf 8389402717) (lf 8389402717)) (node (lf 68727732019261) (lf 828743699323617300) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 900805692213190684) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 963870381587218456) (lf 16711622839) (lf 16711622839)) (node (lf 15906676901) (lf 9298276025712291807322) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 127554355527716) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 136347495284771) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964745) (lf 837755300114546716) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484325) (lf 8707601867903835865096) (lf 16980484325) (lf 16980484325)) (node (lf 3506479) (lf 120957688315946) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79187223900077411688054791) (lf 3228003) (lf 127556637229126) (lf 79187223900077411688054791)) (node (lf 32438747488267) (lf 123151744958480) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116066455) (lf 927840484519739438) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 8560117989505461846028) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 117660831105040) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740197) (lf 1117012562409111568) (lf 101716973740197) (lf 101716973740197)) (node (lf 794719) (lf 7896134305132256542774) (lf 794719) (lf 794719)) (node (lf 141304224653533) (lf 134150351650836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48929945329673) (lf 3087335459) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001260044443) (lf 1008923970718318616) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 11946156082) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 9003056033251550101540) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 981884785264377910) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 8265123215508996046876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 8560054936911655288840) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391803) (lf 97862440943666) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541129293829) (lf 3457393) (lf 16375513176) (lf 22541129293829)) (node (lf 25841409253391) (lf 113254932480016) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691900407449987498056) (lf 1008919572671741998) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775554793) (lf 7748542315054057996300) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570256915) (lf 10939121688) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 85769423388696) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 8043708267617806041160) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909375) (lf 765702102512386084) (lf 909375) (lf 909375))) (node (node (lf 10537361555) (lf 117660831105064) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 819740897712603164) (lf 516143) (lf 516143)) (node (lf 136904835915977) (lf 129749620613208) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 8117396146029278461990) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 1116999922454822970) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 123151745138728) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 990866690986704904) (lf 16577880275) (lf 16577880275)) (node (lf 3342663) (lf 9002956961756329164850) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 134152767569976) (lf 1138823)) (node (lf 15369412773) (lf 1135024766928781398) (lf 15369412773) (lf 15369412773)) (node (lf 12470512451469747699730) (lf 102262098051112) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 1098953083654438920) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 927840484519739408) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675210) (lf 9297978767246163886132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 747678907909849108) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931262867980292) (lf 13087146008) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 7516569624) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 9298140911126400680014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 9002839860469435924516) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127537679366701088780) (lf 109962102112302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 7600869292068403839004) (lf 113812943986823) (lf 113812943986823)) (node (lf 15772246187) (lf 8707529810309797806088) (lf 15772246187) (lf 15772246187)) (node (lf 3375401) (lf 1044926379995103270) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3277149) (lf 16375513148) (lf 2483200005)) (node (lf 57727112241189) (lf 138549404860528) (lf 57727112241189) (lf 57727112241189)) (node (lf 16376365204) (lf 119854284357672) (lf 16376365204) (lf 16376365204)) (node (lf 7986798647) (lf 91268860657676) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887580933094851559428) (lf 107212852920336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538930286613) (lf 109958679560208) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839492374438441861148) (lf 9298140896832749518900) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 9002839851673342902292) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 927848736091652124) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 1116992771199516696) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449944167) (lf 1135043453861691504) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 909817290588504100) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 138549404860462) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638012103) (lf 8043681221830785957916) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 6789149491433807593480) (lf 7584211047) (lf 7584211047)) (node (lf 3277107) (lf 7453376411968333201450) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3539303) (lf 13556711498) (lf 13355786375)) (node (lf 12550758539) (lf 85764591550480) (lf 12550758539) (lf 12550758539)) (node (lf 1108007568553853078) (lf 98963563118638) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621122649) (lf 76971720015884) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 9346855575561) (lf 123158389325840) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1135030259721961488) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843423) (lf 1116992771199991862) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 6272640672762163413028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84626873552489231146975240) (lf 98959536488483) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 137451504222362) (lf 1008926169741606936) (lf 137451504222362) (lf 137451504222362)) (node (lf 9076870068535266164902) (lf 13288333382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 93469628776486) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 107214598438966) (lf 1269903) (lf 1269903)) (node (lf 6241738765) (lf 1008892085954936860) (lf 6241738765) (lf 6241738765)) (node (lf 1657395039200706664) (lf 8560090965708674318344) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3178813) (lf 1098976173398392882) (lf 3178813) (lf 3178813)))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 134155988795496) (lf 40134926082057)) (node (lf 11142328850567594852366) (lf 7516520464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1794139) (lf 1008923970718318638) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1062926485121859596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 107214463729688) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258007) (lf 98959536488472) (lf 65424633258007) (lf 65424633258007)) (node (lf 942115) (lf 8265105225299742343240) (lf 942115) (lf 942115)) (node (lf 2105583) (lf 801730897652367396) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 123151745310760) (lf 12550627475) (lf 12550627475)) (node (lf 17181376672) (lf 963856087935942684) (lf 17181376672) (lf 17181376672)) (node (lf 128108541542600) (lf 6124949611188743929864) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440927) (lf 11140562982) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 819754091852234792) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643)) (node (lf 3244363) (lf 9003074055346641010738) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 990893079265771576) (lf 90117)) (node (lf 1400995) (lf 1117005970372755534) (lf 1400995) (lf 1400995)) (node (lf 15034073288) (lf 1008905279020367912) (lf 15034073288) (lf 15034073288)) (node (lf 68727597867061) (lf 127552476479496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 1098999263142838360) (lf 79791760605869320014209028)) (node (lf 32439284424723) (lf 109955994992656) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1117012562409111598) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284664) (lf 6567779561946705330196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 109964249595928) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 7516520472) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 981894677446475848) (lf 1876163) (lf 1876163)) (node (lf 1153058960071049438) (lf 801730899531415588) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8043618171440365453450) (lf 13087146024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1134992876326158364) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 8117197971152999383048) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 1062940778772791334) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3178841) (lf 8707854095871248138296) (lf 1335435)) (node (lf 56628540203047) (lf 1117012565295038554) (lf 56628540203047) (lf 56628540203047)) (node (lf 16309248211) (lf 981894675969933352) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 6051198665889813790732) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286643) (lf 1116991671687872528) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810525) (lf 8043681235024925491252) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 6789203541226405904404) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 89620666974236) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 900818886352863256) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 9150593984532266614870) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 1062939679261163556) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 117660831105070) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489772093634) (lf 9150395794262824747036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389501035) (lf 6789140484234552836104) (lf 8389501035) (lf 8389501035)) (node (lf 3260715) (lf 97867943788586) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 1098999263142838332) (lf 11074117765)) (node (lf 57728185999397) (lf 98959536357392) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834326425623) (lf 1135030259721961512) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 765688908372852748) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 98966985670672) (lf 1140973579) (lf 1140973579)) (node (lf 33538661720085) (lf 113257214492688) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853149) (lf 1135006070466281524) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 108861583835156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 1008892084880957468) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 1116994970222805016) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 1062930883168428052) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 990882084149723172) (lf 3244301) (lf 3244301))) (node (node (lf 221207) (lf 981883685752750132) (lf 221207) (lf 221207)) (node (lf 6107553867) (lf 7896134290838605381660) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 8560036922513145774088) (lf 7449731119) (lf 7449731119)) (node (lf 3359031) (lf 828760191998033970) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 14093582418) (lf 13356032135)) (node (lf 1400973) (lf 85769423388688) (lf 1400973) (lf 1400973)) (node (lf 66526426882121) (lf 1116992771199516718) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 9395961868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784716) (lf 138549404860432) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702322458773) (lf 85764994203672) (lf 134702322458773) (lf 134702322458773)) (node (lf 12987084341976450695256) (lf 9150548933142830039098) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056887) (lf 747687704002871332) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107194376) (lf 107214597963816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810909) (lf 1117015860944044056) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 14764728412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473689) (lf 7453286337776762372134) (lf 3473689) (lf 3473689))) (node (node (lf 2214830105) (lf 963872585778118714) (lf 2214830105) (lf 2214830105)) (node (lf 1495254456089526284) (lf 98959536537640) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7852679219) (lf 828737104132898824) (lf 7852679219) (lf 7852679219)) (node (lf 3350935) (lf 120958225186866) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 108863999754296) (lf 286739)) (node (lf 55528894308389) (lf 1008923975214694486) (lf 55528894308389) (lf 55528894308389)) (node (lf 1835208) (lf 900819985864507432) (lf 1835208) (lf 1835208)) (node (lf 13724918087124272316468) (lf 909801897425715208) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13422895238) (lf 3449251) (lf 9003056064037875679324) (lf 13422895238)) (node (lf 102816619602099) (lf 123151745138704) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139083) (lf 1135030259721961518) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 738671708655091732) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 119857706909720) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 100059182383128) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 9298167929425630068808) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 9002812838871671652388) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 138546786926627) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 927827290380156956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 11140792358) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 13288128572) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 123158389456992) (lf 100066766635142) (lf 100066766635142)) (node (lf 14832787605) (lf 1135017065582231592) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 6125057699778824273932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 100063074762768) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369947) (lf 9298086853637220974644) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 7748434233061047418900) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 810733699330375708) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 98963563118616) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443580645) (lf 1008926170815397978) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 115459727441956) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 123158389325870) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 9150404801462079504412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 738665111585325064) (lf 8389501029) (lf 8389501029)) (node (lf 3408175) (lf 1098971775351881770) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 115462009143366) (lf 2617319431)) (node (lf 10920940896786378440712) (lf 113254932348944) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804116164807) (lf 819754091852234798) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 101164465455116) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723147) (lf 109964249595920) (lf 5301723147) (lf 5301723147)) (node (lf 93091568025198314593337380) (lf 1117010363385823248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218653) (lf 9150422830154240180278) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 120956211920916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 48929945346069) (lf 1116982328255512604) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816351084699) (lf 109958679560216) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 11409285162) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 8560280132286187012132) (lf 3440913) (lf 3440913))) (node (node (lf 778263) (lf 1135014320561684532) (lf 778263) (lf 778263)) (node (lf 129206509461643) (lf 9298086840443081441308) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 765686707470549000) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506487) (lf 9002839868166017318962) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 14764703832) (lf 22541129293831)) (node (lf 1941669) (lf 100059182333968) (lf 1941669) (lf 1941669)) (node (lf 53332287234073) (lf 109958679560238) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643491687329514818043960) (lf 134149814779916) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3422724115) (lf 10939072536) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 963856087935844376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12987084341976450662432) (lf 1116994970223247418) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007735) (lf 9002758795676143108132) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 109964249595944) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656064065564) (lf 1135043453861691416) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 108807751488355205487820872) (lf 16375513183) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391773) (lf 828753594928267302) (lf 3391773) (lf 3391773))) (node (node (lf 6509830169) (lf 1008913531397734458) (lf 6509830169) (lf 6509830169)) (node (lf 43435743043599) (lf 113254932529192) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147)) (node (lf 3227975) (lf 9002902918560800620594) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 120958627840056) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1117010366271782998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 63228026183699) (lf 1135007169977434152) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114419) (lf 945830694444744712) (lf 16712114419) (lf 16712114419))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 133603213615283) (lf 819754091852234768) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410684874907) (lf 6863008549512073887796) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 6567788569145960087572) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182728842672787832836) (lf 7516479512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986675685277846) (lf 117653515911192) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1925283) (lf 8043744299713359953998) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 8117396144929766834212) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 100066497314862) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 1134992876326207516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 666607517547266056) (lf 16040943787) (lf 16040943787)) (node (lf 3260711) (lf 134151559610406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 14764703804) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14765670548) (lf 117655261069352) (lf 14765670548) (lf 14765670548)) (node (lf 8121147479) (lf 6567788564747913576460) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957195) (lf 10938941456) (lf 1140957195) (lf 1140957195)) (node (lf 64324987412517) (lf 102262098051088) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321693) (lf 8265123228703135580212) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558077) (lf 101165002326036) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838675991) (lf 900809546141335580) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 981884780365135896) (lf 16711622837) (lf 16711622837)) (node (lf 16443547813) (lf 1117015860944175200) (lf 16443547813) (lf 16443547813)) (node (lf 3383707) (lf 129753378816036) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 136350381572142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 9150422815860589019164) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554371817700) (lf 9002749773083725561864) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522863) (lf 127554758180906) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 129755660517446) (lf 9597689991)) (node (lf 58827831894059) (lf 7516389392) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568553951430) (lf 963869282075574318) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393833) (lf 8707691942095406694412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 119857706909712) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 1135026961187029008) (lf 101716973740181) (lf 101716973740181)) (node (lf 778331) (lf 8265105215404137693238) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 990873288056700948) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48932092846101) (lf 10939121704) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816283967642) (lf 117655261069336) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577781959) (lf 14966734898) (lf 16577781959) (lf 16577781959)) (node (lf 3424531) (lf 9003074047650059616292) (lf 3424531) (lf 3424531))) (node (node (lf 1319063) (lf 1008906383028650038) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 981870488190664732) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171752) (lf 9002776794681489833992) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440955) (lf 990889780730888242) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 127558113624156) (lf 22541666230281)) (node (lf 61026049810471) (lf 117653515862032) (lf 61026049810471) (lf 61026049810471)) (node (lf 12691792317210438467608) (lf 113257214492718) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905775554745) (lf 9002956940865608237068) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 4496670744) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 1116978477548142616) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 8265069196502723313736) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 8560054952304818077732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 119857706909736) (lf 10537361547) (lf 10537361547)) (node (lf 1515681) (lf 837755296490520604) (lf 1515681) (lf 1515681)) (node (lf 136904835899593) (lf 1062970465587003455) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522845) (lf 8560118003799113007142) (lf 3522845) (lf 3522845))) (node (node (lf 1843361) (lf 963880284506996808) (lf 1843361) (lf 1843361)) (node (lf 13893198023) (lf 7516569640) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 1044909887320457224) (lf 16577880243) (lf 16577880243)) (node (lf 3457353) (lf 1098976173398622258) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 990893079266000952) (lf 1204359)) (node (lf 1026919682161262724) (lf 1008926169741606947) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470512453668770955282) (lf 1116994970222805032) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 8560280116893024223240) (lf 16980582645) (lf 16980582645))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 963869282075574288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191345281055680184474) (lf 7379535397975390371892) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 8117315071340380995604) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931263069331460) (lf 136350381572120) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772813353) (lf 136347495284760) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 1117005965339525198) (lf 1876069) (lf 1876069)) (node (lf 2105593) (lf 11006345252) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 109964249595950) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 7896017197248293535772) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 9002677715489687502856) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424553) (lf 8560280133385698639910) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3342685) (lf 909835981346619452) (lf 9463472261)) (node (lf 31338833174537) (lf 1135043458626453624) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 1117012562409111592) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 747674509863337996) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246859) (lf 10939072528) (lf 10537246859) (lf 10537246859)) (node (lf 64325524332597) (lf 1117002666804314128) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101305051) (lf 1008905280094470196) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 9932603412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 963859940924637212) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 1135007169977434136) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986815079) (lf 9127583752) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 8707773020082839044132) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 138551552344110) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13490512009) (lf 8265042150715703230492) (lf 13490512009) (lf 13490512009)) (node (lf 7584211023) (lf 747672308961034248) (lf 7584211023) (lf 7584211023)) (node (lf 3309875) (lf 7748542331546732412970) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 120959835799626) (lf 11208351879)) (node (lf 15772115115) (lf 85764994203664) (lf 15772115115) (lf 15772115115)) (node (lf 9076798001593970114710) (lf 1116991671687872558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122617) (lf 1044912086343712780) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 18143082815497) (lf 10939662352) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702322573461) (lf 136347495825424) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827035) (lf 1135007169977909302) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910172) (lf 6567788577942053109796) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054144109948558278664) (lf 98966985670696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1126002723126591642) (lf 119854284357656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1908841) (lf 13556768842) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 8117333095634495160358) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 1116992774085738550) (lf 1826971) (lf 1826971)) (node (lf 7315480589) (lf 9150593952646429409308) (lf 7315480589) (lf 7315480589)) (node (lf 1990771) (lf 8707664918298619166728) (lf 1990771) (lf 1990771)) (node (lf 3244349) (lf 108863597101106) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760533807327459983364) (lf 3178869) (lf 134156257230956) (lf 79791760533807327459983364)) (node (lf 11142328850567594819598) (lf 136347495235600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033349713947) (lf 117655261069358) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238713) (lf 1098955282677694476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013707411) (lf 100066497314840) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 100059182333976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106994141370981130044981282) (lf 963880278936961096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 97867541135396) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 123158389325864) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 981870486713860124) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425608) (lf 6789032397843495747592) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 891803990382575654) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 963883583041880142) (lf 352291) (lf 352291)) (node (lf 13893165199) (lf 837768490630152232) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056519836713138) (lf 111059801817096) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260747) (lf 12348522552) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 1044936275599523896) (lf 155653)) (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 15034073288) (lf 98963563118632) (lf 15034073288) (lf 15034073288)) (node (lf 13724936103172250681444) (lf 129751499767816) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9195012228) (lf 3375481) (lf 1062977062656868440) (lf 9195012228)) (node (lf 63225878470707) (lf 113254932529168) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 1135026961187029038) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 6789140490831622602772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161240211) (lf 113262784528408) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 136347495235608) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 9298140907827865796680) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 8117369123332002562084) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 136347495235619) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 810733698323693596) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 8559919828922833928200) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 1098969576328626214) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3211609) (lf 9003002001051137835064) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1117012567442522202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605092909203) (lf 1008916274136809512) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461493) (lf 6789068428839538032652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 1135006070465789968) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321755) (lf 900818889037381684) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 801722101559345172) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 85766403588124) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136281) (lf 927840484519739416) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 9298167937122211463254) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 1098968476816998436) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230805) (lf 119857706909742) (lf 121506572230805) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 9297969746852769595420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 738665109706276872) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309867) (lf 101166478721066) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 1062977062656868412) (lf 11074183301)) (node (lf 57727112224777) (lf 100059182202896) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151174) (lf 136347495825448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 97865930522636) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 100066497314832) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299813) (lf 981902372551442448) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103053766813) (lf 9298276004821570879540) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792886373586534460) (lf 111060607123476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870385950048390) (lf 1008913529384468508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665770) (lf 927851479636181016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118569510) (lf 11006631972) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326221) (lf 1044925280483475492) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 1008905283517022260) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 8043708243428550230044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 8707610875103090622472) (lf 16040943823) (lf 16040943823)) (node (lf 3408183) (lf 101167015591986) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 127557442535506) (lf 7305658333200028598407)) (node (lf 1941675) (lf 1116978477548142608) (lf 1941675) (lf 1941675)) (node (lf 48934106505241) (lf 1135007169977434158) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943320) (lf 120955675049996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971784712) (lf 138551552344080) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 828761849185206420) (lf 810733698323546136) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12986944728738600517664) (lf 9150566947541339553850) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056879) (lf 8117315080136474017828) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 102265520603176) (lf 1269787) (lf 1269787)) (node (lf 1423171021246464028) (lf 1135030259721961496) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 66528037642281) (lf 15570108479) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 8560090982201348735014) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 963877535123947578) (lf 2214830097) (lf 2214830097)) (node (lf 182526178721804) (lf 100059182383144) (lf 182526178721804) (lf 182526178721804)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347)) (node (lf 3547567) (lf 127555295051826) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 111063023042616) (lf 77978150488493595035746308)) (node (lf 10773132748219717271556) (lf 1008923977362178134) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728595) (lf 1008906378532012072) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 8560199052099731406856) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13422895236) (lf 3473785) (lf 9003074085033454960744) (lf 13422895236)) (node (lf 100617462112403) (lf 7516569616) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733373595) (lf 136347495825454) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 8560027921910960783380) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 119859854393368) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669463) (lf 102258474074136) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892515) (lf 1117002666804641864) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 828752495416639524) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537319477261) (lf 138549404860456) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 1008892084880785436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 6567707497755597504520) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 120957419880486) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3359067) (lf 13556596796) (lf 1089541)) (node (lf 126456052375714) (lf 1117015863829921888) (lf 126456052375714) (lf 126456052375714)) (node (lf 16443400341) (lf 113257214492712) (lf 16443400341) (lf 16443400341)) (node (lf 2023543) (lf 738667308729532428) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 1116992771199516688) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869853) (lf 8265105214304626065460) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084845) (lf 801722103438393364) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 819744752848519196) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 1135006070465789976) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638241445) (lf 9298167939321234718810) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 11006574628) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 10939662382) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 7379535384781250838556) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 8117306057544056471560) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 111062083518506) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 13288276038) (lf 4764803079)) (node (lf 10920940896786378424328) (lf 117653515730960) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 118211661586583) (lf 837768490630152238) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 828739303156154380) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239495) (lf 113262784528400) (lf 3154239495) (lf 3154239495)) (node (lf 93091568025198314593337364) (lf 1008926169741606928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353181) (lf 900819988549009462) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 127553281785876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48930482233365) (lf 1116999920441557020) (lf 48930482233365) (lf 48930482233365)) (node (lf 138001260109995) (lf 1117002666804314136) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 1098971775351906346) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 9003001990056021557284) (lf 3457297) (lf 3457297))) (node (node (lf 516111) (lf 837769597188259894) (lf 516111) (lf 516111)) (node (lf 129207314768011) (lf 8043744272225569259548) (lf 129207314768011) (lf 129207314768011)) (node (lf 70926084186217) (lf 93467615510536) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522871) (lf 11945869362) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666164743) (lf 3408241) (lf 15570108504) (lf 22541666164743)) (node (lf 1941645) (lf 102258474024976) (lf 1941645) (lf 1941645)) (node (lf 66526963769369) (lf 1117002666804314158) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 7453376395475658784780) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570207763) (lf 13086556184) (lf 5570207763) (lf 5570207763)) (node (lf 1098977826827436180) (lf 981870486713761816) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17248821469) (lf 9298276008120105762874) (lf 17248821469) (lf 17248821469)) (node (lf 1007727) (lf 765702100633337892) (lf 1007727) (lf 1007727))) (node (node (lf 3959644171) (lf 113262784528424) (lf 3959644171) (lf 3959644171)) (node (lf 516155) (lf 85764994301980) (lf 516155) (lf 516155)) (node (lf 108807456308923179341512744) (lf 1062964968028889170) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440925) (lf 101166210285606) (lf 3440925) (lf 3440925))) (node (node (lf 6509830161) (lf 102265521045562) (lf 6509830161) (lf 6509830161)) (node (lf 12322848423038629232654) (lf 117653515911208) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 9127297032) (lf 16443662547) (lf 16443662547)) (node (lf 3260743) (lf 9002920932959310135346) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 127555697705016) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1117010368419266646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12470512453668972421186) (lf 900822184887795752) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 1044909887320686600) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 837768490630152208) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 8264961099116549947444) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 747678906030800916) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931263069331474) (lf 10939662360) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1107986675685179542) (lf 119852807602200) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990851) (lf 8265105228598277226574) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 8560118002699601379364) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 107214597963822) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 6715425576528734748700) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 8117233999950018412552) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 7748542329347709157414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 15570108476) (lf 1409392645)) (node (lf 31338833174565) (lf 136350381572208) (lf 31338833174565) (lf 31338833174565)) (node (lf 134155184259220) (lf 1117010363385823272) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147447) (lf 6789149493632830849036) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957189) (lf 13086425104) (lf 1140957189) (lf 1140957189)) (node (lf 64324987412501) (lf 1116994970222805008) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 981883682330198068) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 8117396136133673811988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 900805692213452828) (lf 3691175955) (lf 3691175955)) (node (lf 136351858475188) (lf 1008906378532012056) (lf 136351858475188) (lf 136351858475188)) (node (lf 1099008067021611172) (lf 1135030259722092640) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3457287) (lf 134151425392676) (lf 3457287) (lf 3457287))) (node (node (lf 990879889489084564) (lf 136347495456814) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745161) (lf 7600959364060951412764) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 6272640657369000624136) (lf 1957999) (lf 1957999)) (node (lf 3162419) (lf 129753781469226) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 134153707094086) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 136347495104528) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999917328870719638) (lf 981883680853491758) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440393785) (lf 9002839847275296391180) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892706439) (lf 119859854393360) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025331) (lf 123152819290128) (lf 134702591025331) (lf 134702591025331)) (node (lf 778327) (lf 9150548930943806783542) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 1044916484390453268) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48930482233353) (lf 4496670760) (lf 48930482233353) (lf 48930482233353)) (node (lf 137451504287914) (lf 1117010363385823256) (lf 137451504287914) (lf 137451504287914)) (node (lf 16577781927) (lf 12348809272) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 6567806593440074252326) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 1008913531129298998) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 9150566931048665137180) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723052) (lf 801715504489578504) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506491) (lf 1044932977064640562) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 129757136912476) (lf 40133852274697)) (node (lf 11142112669538808283150) (lf 119852807553040) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12691900407449987498008) (lf 1117005965339246638) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905775456441) (lf 990868890010189836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82814444134824463330082835) (lf 13086605336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 1134992876326060056) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 9298086864632337252424) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 8707628904894762926116) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 123151745089571) (lf 12550643867) (lf 12550643867)) (node (lf 2105529) (lf 900805692213231644) (lf 2105529) (lf 2105529)) (node (lf 1117020816129425608) (lf 5460866824533992112136) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359007) (lf 8707691956389057855526) (lf 3359007) (lf 3359007))) (node (node (lf 1335331) (lf 1008916280780783688) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 136347495284776) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 1062924286098374664) (lf 16846315731) (lf 16846315731)) (node (lf 3162443) (lf 9003001997752602951730) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1044936275599753272) (lf 1335431)) (node (lf 1368103) (lf 1008926176385433690) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 1135009369000722472) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028021) (lf 8707908112678497615880) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 981883680853491728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675162) (lf 8264979113515059462196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 8560036929110215540756) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 136352529055768) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 138546786975768) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315726437) (lf 8265123247394833252438) (lf 7315726437) (lf 7315726437)) (node (lf 2105569) (lf 90165859549220) (lf 2105569) (lf 2105569))) (node (node (lf 85837127663781805736280076) (lf 113260637044782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 8043591149838238384156) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 8707854085975643488294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 120952453791804) (lf 10000343173)) (node (lf 57728185999399) (lf 85763786211344) (lf 57728185999399) (lf 57728185999399)) (node (lf 48934106587207) (lf 1135026961187029032) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 8117315066942334484492) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537246853) (lf 13086556176) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 1135017065582231568) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103322218715) (lf 9150593965840568942644) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 81369766526996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 963872580610506776) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274567) (lf 1062924286098661384) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 945846087607533604) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 819754099167117364) (lf 270363) (lf 270363)) (node (lf 15638012041) (lf 900805694897848348) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 91268592222216) (lf 7584210991) (lf 7584210991)) (node (lf 3326259) (lf 1098971775352111146) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 127556905664586) (lf 13355835527)) (node (lf 15771984011) (lf 810733698323546128) (lf 15771984011) (lf 15771984011)) (node (lf 53332287348809) (lf 1135006070465789998) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 108861046964236) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 13087146000) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973625493) (lf 138546787516432) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827031) (lf 9298276005921082507318) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 6789149506826970382372) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84628054252200188107210772) (lf 98960543219752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064504349) (lf 1117012562409111576) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129454243881) (lf 14093533247) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 8560054953404329705510) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 9298167905236374257692) (lf 7315628045) (lf 7315628045)) (node (lf 7986913395) (lf 9002812823478508863496) (lf 7986913395) (lf 7986913395)) (node (lf 3277117) (lf 111062620389426) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 8707773038774536716358) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 138546786926608) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 1117010363385823278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 9003056020057410568204) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161191059) (lf 107214597963800) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 109955994943512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892581) (lf 9150548940839411433544) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 7305712384087305895972) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 7516520483) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1008892084880736284) (lf 581699) (lf 581699)) (node (lf 136355080093896) (lf 630578718649188360) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490079) (lf 91265371176998) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 981897981551394894) (lf 417827) (lf 417827)) (node (lf 16040714383) (lf 900818886352863272) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 115457848393736) (lf 2007157) (lf 2007157)) (node (lf 3342667) (lf 891813885987225656) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 1062950674377441336) (lf 155655)) (node (lf 1351717) (lf 981902377450422358) (lf 1351717) (lf 1351717)) (node (lf 1687752) (lf 1116991671687872552) (lf 1687752) (lf 1687752)) (node (lf 112434676557187077582389300) (lf 134149546344456) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 109960357789828) (lf 3408249) (lf 1099008059235991640) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 117653515911184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139091) (lf 123152819290158) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 738671706776043540) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161436819) (lf 117658683621400) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 138546786926616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 1008916275210747976) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8560090981101837107236) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025429) (lf 136350381572136) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 819740897712652316) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 8707493781512778776584) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 111061815083046) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3277145) (lf 8707908139066776682552) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1135026965952036954) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 109958679560232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 81373255860236) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 963870381587218448) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 9298059832039456702516) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 97866467393556) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 89620667023388) (lf 12147925125) (lf 12147925125)) (node (lf 31339638497305) (lf 963869282075574296) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564517) (lf 1117010363386036310) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 108862657576996) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 119859854393390) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 7379517370382741323804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 90169080578056) (lf 7584194661) (lf 7584194661)) (node (lf 3326251) (lf 8117396148228301717546) (lf 3326251) (lf 3326251)))) (node (node (node (lf 738671712145571973) (lf 3490145) (lf 1099005860212703292) (lf 738671712145571973)) (node (lf 57728185999369) (lf 102258473893904) (lf 57728185999369) (lf 57728185999369)) (node (lf 103367511432038939215151126) (lf 138546787516456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 9002812825677532119052) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 107214597963792) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 1008923970718318608) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980386013) (lf 7896044233139708969014) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 115458653700116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13745439023113) (lf 89620667564060) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 963880277192015896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 801731999512805414) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 1062939679261392932) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 1008913530995081268) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 8265069172313467502620) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 9002758780282980319240) (lf 16040911055) (lf 16040911055)) (node (lf 3424567) (lf 8117396152626348228658) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3260781) (lf 129756465823826) (lf 1122313)) (node (lf 11476967565) (lf 3087335440) (lf 11476967565) (lf 11476967565)) (node (lf 66526426882073) (lf 1008908577555300398) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943288) (lf 127552744914956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971768328) (lf 89620666875928) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1098979476296319140) (lf 819740897712504856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 106390194929471084095537184) (lf 9150593969139103825978) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 8560036937906308562980) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 109955994943523) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656064114740) (lf 136347495825432) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 62129453998121) (lf 15570108511) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 8707664934791293583398) (lf 3522841) (lf 3522841))) (node (node (lf 6509830173) (lf 981891933633462330) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 102258474074152) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 8560117987306438590472) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3162439) (lf 129754318340146) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 115461069619256) (lf 1106053)) (node (lf 10773348927599102173218) (lf 117658683834454) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 50033618214931) (lf 100063074762792) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566708) (lf 8707773004689676255240) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 133602945179827) (lf 136347495284752) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139035) (lf 138546787516462) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 8707601874500905631764) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 123156241842200) (lf 29139004497941) (lf 29139004497941)) (node (lf 828762948696850582) (lf 109955994992664) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990891) (lf 1135017065582559304) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 101166076067876) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 138546787147816) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 85769423536156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 666607515668217864) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 127554489745446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3391835) (lf 14093533244) (lf 872488965)) (node (lf 126455045701766) (lf 1117015865977405536) (lf 126455045701766) (lf 126455045701766)) (node (lf 16443482261) (lf 1135020364117164072) (lf 16443482261) (lf 16443482261)) (node (lf 8121147507) (lf 90169349013516) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 1135007169977434128) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 963869283820683316) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084797) (lf 8560090972305744085012) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910023) (lf 878301993364799516) (lf 1677910023) (lf 1677910023)) (node (lf 12416639157) (lf 837769590141796376) (lf 12416639157) (lf 12416639157)) (node (lf 16443613413) (lf 1117012562409291866) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 120957285662756) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 13087146030) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745223) (lf 8264979100320919928860) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980484331) (lf 8560027915313891016712) (lf 16980484331) (lf 16980484331)) (node (lf 3457327) (lf 11409227818) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 120959567364166) (lf 4765048839)) (node (lf 1400875) (lf 119852807421968) (lf 1400875) (lf 1400875)) (node (lf 135804116164759) (lf 900818886352863278) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 8117396131735627300876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 117658683621392) (lf 5301723143) (lf 5301723143)) (node (lf 93091568007182266614972436) (lf 119854284357648) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1135030266232520860) (lf 9298059833138968330294) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 129752305074196) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 1135014318951071772) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 1135017065582231576) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 11945893938) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 8707908128071660404772) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 963877534855512118) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 8265105201110486532124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 7453250292487068925960) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359035) (lf 909824986230259762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 15838576728) (lf 13745036271621)) (node (lf 129753781928076) (lf 109955994943504) (lf 129753781928076) (lf 129753781928076)) (node (lf 66526426767385) (lf 1135017065582231598) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955257345633878072) (lf 9002902897670079692812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570224147) (lf 3087294488) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296204436) (lf 1008892084880637976) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101304993) (lf 7896134315027861192776) (lf 15101304993) (lf 15101304993)) (node (lf 974959) (lf 93469494558756) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 117658683621416) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 810733698323644444) (lf 516151) (lf 516151)) (node (lf 108807751456828358694338600) (lf 129749620555839) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473693) (lf 828753596807315494) (lf 3473693) (lf 3473693))) (node (node (lf 1319069) (lf 1116994973108994106) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339945998) (lf 119852807602216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 74772696760328) (lf 16443662515) (lf 16443662515)) (node (lf 3293511) (lf 945853784188928050) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 129754720993336) (lf 1597573)) (node (lf 12148056197) (lf 1135024764781297750) (lf 12148056197) (lf 12148056197)) (node (lf 12470404365078690807826) (lf 1008908577555300392) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662517) (lf 1062924286098604040) (lf 16443662517) (lf 16443662517))) (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 900818886352863248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407790235) (lf 819754095744565300) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 91269397528596) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836929063844724740) (lf 7516741656) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986125593821334) (lf 123151745138712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990819) (lf 981897975981359182) (lf 1990819) (lf 1990819)) (node (lf 2105597) (lf 8707691955289546227748) (lf 2105597) (lf 2105597))) (node (node (lf 85835946946058649289785356) (lf 102265520603182) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 7379508363183486566428) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 8559955857719852957704) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 8707773021182350671910) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3178845) (lf 15838576700) (lf 2483134469)) (node (lf 22542605918217) (lf 136352529055856) (lf 22542605918217) (lf 22542605918217)) (node (lf 16376283284) (lf 1008926169741606952) (lf 16376283284) (lf 16376283284)) (node (lf 7986896951) (lf 747674507984289804) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946296333) (lf 89620666875920) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286629) (lf 981894675969933328) (lf 33538930286629) (lf 33538930286629)) (node (lf 8389369885) (lf 9150566944242804670516) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366077) (lf 8560117993903508357140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175943) (lf 900827138327379996) (lf 3691175943) (lf 3691175943)) (node (lf 1531963) (lf 100063074762776) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 9298276029010826690656) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 136352529055790) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12101532535098123534344) (lf 7896107269240841109532) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7584211051) (lf 6567788562548890320904) (lf 7584211051) (lf 7584211051)) (node (lf 3227955) (lf 134151828045866) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 115462277578826) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 138546786795536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951382) (lf 1008905279020367918) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295513) (lf 9395732492) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 113259295359110) (lf 123156241842192) (lf 113259295359110) (lf 113259295359110)) (node (lf 99517816152213) (lf 1117015860944044048) (lf 99517816152213) (lf 99517816152213)) (node (lf 778319) (lf 9150593966940080570422) (lf 778319) (lf 778319)) (node (lf 1153060609606975724) (lf 1098959680724205588) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 48932092846089) (lf 13086605352) (lf 48932092846089) (lf 48932092846089)) (node (lf 137451504287898) (lf 1135024762163740696) (lf 137451504287898) (lf 137451504287898)) (node (lf 15503777959) (lf 778300) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 765703200144965670) (lf 3195157) (lf 3195157))) (node (node (lf 1269911) (lf 100066497790006) (lf 1269911) (lf 1269911)) (node (lf 7315628107) (lf 9298140883638609985564) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723048) (lf 97865662087176) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3522875) (lf 1062947375842558002) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 129757942218856) (lf 40134926016521)) (node (lf 11142328850567594852390) (lf 123151745089552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12691900403601495359512) (lf 1135020364117164078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956283625) (lf 1044912086343942156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659219) (lf 98966985670680) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 3087335448) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 8043744296414825070664) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 6789203550022498926628) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 123156241842216) (lf 14698127515) (lf 14698127515)) (node (lf 2105505) (lf 927827290380107804) (lf 2105505) (lf 2105505)) (node (lf 136355080093924) (lf 6051162634893771505672) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408159) (lf 9002839861568947552294) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 109964249923656) (lf 303139) (lf 303139)) (node (lf 13893197967) (lf 138546786975784) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 1098953083654209544) (lf 16846315699) (lf 16846315699)) (node (lf 3195211) (lf 9003056040948131495986) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1098979471933505592) (lf 1597575)) (node (lf 30239724216359) (lf 119857707090010) (lf 30239724216359) (lf 30239724216359)) (node (lf 16309215443) (lf 927851479636181032) (lf 16309215443) (lf 16309215443)) (node (lf 16712114405) (lf 9003056017858387312648) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 1008905279020367888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 837768494254080052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 93468420816916) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312403) (lf 138549404860440) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 819754091852234776) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 9298140915524447191126) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 990882084149493796) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 113262784528430) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 8264952078723155656732) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 6272631650169745866760) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195179) (lf 8707908129171172032550) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 134148203937852) (lf 11074084997)) (node (lf 57727112241161) (lf 2684551184) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426915254343) (lf 123152819290152) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 8560036924712169029644) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771370446980) (lf 10939121680) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864357) (lf 963883575726948368) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709890977949) (lf 9298167918430513791028) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 1044916484390223892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 1008908577555300376) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274535) (lf 9396019212) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 8560235096289913225252) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 837768491234181172) (lf 270359) (lf 270359)) (node (lf 127556839325832) (lf 9150485866255372320796) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960495) (lf 747672310840082440) (lf 7449960495) (lf 7449960495)) (node (lf 3375413) (lf 9003056036550084984874) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 129755928952906) (lf 11208417415)) (node (lf 1053944578863022218) (lf 900805692213133328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526963769431) (lf 1008906378532012078) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 111060070252556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035172900632860393480) (lf 136350381572112) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025317) (lf 1135043453861691408) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827023) (lf 900822187572265018) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256988) (lf 747687702123823140) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054252196339615170568) (lf 107214463729704) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570860085) (lf 1135026961187029016) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 14093639762) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 801731997163995174) (lf 3375385) (lf 3375385))) (node (node (lf 999887088542466190) (lf 1135007172595253302) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 182526178721866) (lf 1116978477548830748) (lf 182526178721866) (lf 182526178721866)) (node (lf 8255348851) (lf 828737102253850632) (lf 8255348851) (lf 8255348851)) (node (lf 3309885) (lf 115460666966066) (lf 3309885) (lf 3309885)))) (node (node (node (lf 79791760605869319544422404) (lf 3309941) (lf 8707809069770579001418) (lf 79791760605869319544422404)) (node (lf 32439284441139) (lf 98959536537616) (lf 32439284441139) (lf 32439284441139)) (node (lf 104575551798932480008470554) (lf 1135024762163740718) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284712) (lf 9003074034455920082956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013723795) (lf 102265520603160) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 117653515862040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 9298122893429356281928) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 7453286336677250744356) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 10939662376) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 85769423487004) (lf 614467) (lf 614467)) (node (lf 136355080077512) (lf 76974940848136) (lf 136355080077512) (lf 136355080077512)) (node (lf 3522847) (lf 990883183661121574) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 1008919579315667022) (lf 1351843) (lf 1351843)) (node (lf 8781650092016033906830) (lf 927840484519739432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 9127526408) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375437) (lf 945857082320977976) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p33219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ae100822a87530e0c1d4445b89ba116a22cc4dd08b1115e26e8456853f081414f4299840a0a6214ec2050539097e101825e87570e0c1d543a787060e9a1d1c38307450e961c183a487a70e141e943d5870a0f52229c4dd08a5115626e845489e3136427844a189b6128224ec4db0939126e26d849a893f136c24f5093870a424a8d2c383234944ae299912aa1a7137486941bb840a06ea861c201218546ee01e917d025146e60758287226e04628dbc15d236b210c3b0c88b0ec108c639982310a9a0efa117c557045d1dde3bb81cea36714ac2bb91b18a1218aa3cdc88b0f351f1e44587c6a35f05d40d851ad845608b400784fd043546ae3ad887ea35305fc04651a780ae018c1df51a580c6155c1d551a3840a1a7434b829ea343142c00f910ea33f131c278519d8d36131436c519b82ce066a74cc5290af538ee0f3884b03361dce3f287729b271a741aa44eb89a213aa6c1ce991efa063c71d4d819bde36040c78d929afb210c444c88b111135d66be8d83032606546ba4d839b2a063c6c14df18a9a15da6becd8f1afa06446f8519980ae465e01e8084a32b1bdc37d86d4a3270e1c21b519182e602ec0d8518f89ba19241cd8458a31b137439991790c92116255dcb4d00e62aea8c5c3bf07e60eaa8c4c0b714a9461e5b18c4100e62b5a8c2c03f00ae02128c1c585012613ec12a88570f4f1f8c3d3518186422eaa8bfc017003e02128bec01b010945ee0be8358a2f3015c11851778aaa1544381428783fa0a1a8bac69d06ad45ce38b8378a2e314f4026856f00fe45be430873d907a1cf28b6c2010a9a08b28b5c0c706de16f438890ff2173175c3d4d0b90f5145a6063827aa2cf1a741ac516582ea06da8b1c7070c061b028b0c5850b0e417a8afc1fb0126095a8aec3bf07f20eaa8add06d0766413267cc46f19f14566233846108ca34228abce651cd20f5c72f5155808a04a28a9c6fb0dea1a1a8a8c7090d81453e1ec9074a29b17ac2f78354a29707ec04c8256a29317b421951478a6618aa3adc83d0eb51d763f1875ca28b141c28486a88e67155c39951438e3a07cc1bc47a18e2e1b6a3a6c1ed0e2213442de8371018e0cdc41f8845114a21cc3ba87a911461d34438914104f6038c07285d50bae093c29f804b012600bc2c2851d04ae1e943d0883d11061cac4288791001a13ec11381350c6e073c37981650d160d628a0c5bd06e2031c13c513f912e2264436513d89a21c4427446df81761b7c02d802aa25707fc171912aa277148c01990e0a2731e743c051378f6a1d5289ad1130e261c0a899c6750cfa1c0a898c151022d44be04c82548f6b22443da512d83fe0b74895c045043544a6894824104763b82894cf6d046e3c3a893d1270a4e149483d51279e66148c79a51258a3218442d95123820e109a17fc36f05fd08be1008063045d448605083d0a23f05dc0b983d0a23b22943d4511b89a213a40cc91199082445e44c876aa1f318d487c5115a172201a889c6990d2e1462888c5910b91443e100822ea21b02841e9473384021cca885c59507a60f3c011869f0a314426295867b0aed441e0e280e2a20b1a6c26286daa20705a424151018b7a175a87fc5bd043e09ea87ec0a107a943ee34f84230939211e4248846a1f30dbc10f85bd04f6072418050f78d2a05bc1a350f589b2132427850f389b61a9c38150f18ae219fa877c61b0db106ee2fc8107053506e60dc81d1037543b60758118a1d7148410950e98a86013c1c8473991261ce2873c3bd01111a2601d80be8d0b1a2437b8684a1cb0914108420f83ee083a871c1f7006e0852870c1f721bf0b1410a48659106219286ec2c521b71adc30650d98c9a050c18947f58fea22443c050d781da046286ac52705920852869c64d0286115a868c3810bc203b420d50cf823243363c3875990d21d62865c1cf105e22643bb50c98ce219dc38150c7826618cc0b0888f8cda1d963b28849111d43161b781310c6a0c0433687c3114a2212046c69b0939022e046800f011542fe1c290bea1871534184805f0461430642e8128a17f166405583d2a16b09a485a508f8d4a0d5242ec0f901ee077a3c6c56f10ba1e3236fc1a3035202ec0ef80f7211d1b7636e86f50dbd423e10080bf0056068c0d4908ea133081416d90988f2f216c2b7472f8e5e1e5a85ec7950fdf20f43f750bb8de6175c45190b9914a21aa85bc8910fe91f9e3f4879e8e431c843f34f3b8fce2176448885a902f09b479d479d91221e72394c729102d1c96392885c8f731ca43dc47e98e4a1fa285ac26b1cd142ce38485d68f1f224c3c750b184d2395a857c8910f191ede3db90ad91061e82855c53f0add42a60f584d100e613a4853c0e7214b2114851c8730e99428609e81410055427e09f813b0055427634d817709391cce03182308e6316f438884d3018e07b4274883f108a1ccc398882d0e9a21c424180e307b6175284dc2d301f60a6a84cc0fb0bde0a6a84bc1d303ae06da84ad01307b24032849c17302ee0f52848d00d07b6405a785c1d503b206da108c1f704210a967859091212a3c941528fd89e17424c15d82a3056e3c2a84ac2a9057e3be2848d0912127424c15782c51ded424e78c82ab1f9542467868fc305664022847c05f03bd388e8479091005e00cc7115091a11e362c01b8d74a11f00c401a80391aed) (ReplayFast.packedGroup 6 0x39292ac0c901c5494e2d49222a4a3011410d481d903a20fc275457b8a5a15ea90bc167242d493e2de90ff0f521752926c17102e600aa90bc361242d492e0988160a33b05dc0db4ba38ea22012551cba3154607c438e919d09e149268518774a48f087418a5243905e20228cecaa309922e8a662c71d09e133062b38077239132f60b8811f036932de27591b502c5316e05792228e6305bc34a8730980f1bdc37d86da9547316c9218cc5197a33043888aa303da2e8c0f78717180e486c8df84a30812129426f8cb702ee42748ce842d0369491612f826ea48732f46608711154612c42d491bf108a21c42ea85bd18b5490690d91bea47f1914381523d878648ee2e183eea47317cc38142798b8609e291bc1ef22c948d62b792338e4a1e0a918d09307fd48be42384eaa45b0164043522b8b2e097a914c6a506b1489e34d84bd0db5488626386da97472e8c6629221244b07cc449c71511252e8e6608aa3174602dc0f287090b52316c911c0c70b7a4492910caa3174632f466081e5016e12cc8df88452146038c0638c5aa3ff0d848ff521f818e038a90ec4b50e1613a290dc84510e2428c41f911d018e16f4880888b047e039290cc24f2281485e34883488fe71fcc422521580ea0392909d1d90ba948460f6807508d6483e27591b502c148363b0874aa41742942755209a23a1d1a903c6950786120a902d09f06290fc606883f0a4071a9c2505201883a12828ffc167096a079c4209117016e06728f1c5bb23c547be02080be914316a438484b702d21a3c1e186c323de120a3bbd1170eed1dce3b988a0a3fb05bc24151fb80ae443a8e2d1c509d1441e883819ca3f3153488751f7826605828fac177093d47ce2dd83eea3e31a3c24151ef8fc6227a8f6c1810d4e127a2ecc6ff08b1174e2ec86e50ba547ae36186ed0ba947a601f821aa23344640ce51e78eaa045a8f2c8470f61478e06483eea3c3428c07251df833a446427451dd8d36127a8edc03f231547668e884eaa3af07c42784089a2d202228eac5bb0bad474e27491d1908e21d28e7c87701c947362b39100a397170c13d51c981ca21dc2eb51c78d1e12028e2c6c3238721a442051c1a37e467e85280e4a31b01148c5c52d0435460e427883ea2e31cb441f516980a601540ef514f8e561de2898c5290aed429e85391bea25f073c429512581c6175443bc75110ed446e00c8084a21714a46f85103894610e287cc39508b143c6347887ca1df032407250eb8e16438625a84e6a1bb1f5c42550d5820e17e414e46df80821b7a863c385231543160fd9182915f14bc8924731894a1cc2118c201046122b61d991709157079c88d48a9864643e2453c467218d2296100918c914700c48984899864a431244bc52721b9224e26c919e91230f6c8a7488b86e245a2441c587225d21f6269910290f300e486a48738a4e4382424c1f721d520f61c2910a906718fc87847e58e2643ba106c1f7041909e61b8827884af07ec12b425583f609521e2c37f078913a626884e887170df41c5439186fa0e42180c36f0601089e0fc8226844b07e4112427b86e209ea13ac37104e90bf61b782fc85f70dbc17d434586da0d1213bc37104ed084e0fb8212842b07dc10a428983fa0a2220cc38108310e361be838c871f0df41c7439386fa0e4a20ac3810829105e1c0841688ff134c23f448389a6120a1f7c4d707dd11f6269847c8ea71f943a947d78fca1f5a3e6c7e50f991ece3f287b28ecf1f943b347518fca1d420e7c849039d1dc6424877090072124401480f9092203a3f1c84910651d3e424874e801b1f8c00647e18fc61f823c5c7e30f151d163f187448e7f1f8c39f47bd8fc61ef2395c83d0e5520a641e8828903320f440c405190e60142438c87310e12036439880c8fe721cc3f947af90e61eba07ac88b01e91f0644587c0903f222c40f48699132225a417c899105d200644c88008fa322643e8484f914a213a396c8a50e5920b6452882c903b229440e4807914a201a3e7c8a50f9d1f0e45287c290b321a443e483990d220e2413c869104d1f7643487dc8ff3220c3fc47db91061f6a3a1c8830e85209644988248efb22443be471f91221c7a409c89110251bce45586f290af22bc3794855914e1bca429c8ad0de5214645486f2909f228c37945e790f2179a2a2c8590a8913ee42984fa909b214427d477f909e13ea3bec84d09f51dee42b84fa8ef3215427d41cf8efa073a3bac77b039d1d4e3bf81ce8e6b1de40e7472d8eea073a07ac75301e9014639a8050801b1cb4006472b8e560032393c72700191c8e391800c8e3f1c7c006476b83ce1344274884111321dac0b3819b112e1a44360883f114a1f3c15a8346a1bf07dc29190de868f0db41a3434986da0d22240c4d30901111626a8444888f1354223444989aa11221f6c4d707d90fc626b83f088370e0420d44e789a2139a271c4d109c5139626884e4a353136c8d4408d89b602328bcc20122f146fe0f6913ca297161c8a5511f870a447a890c3852241448e2fc9122a1fb0e1487e51bd8a4a438a87ac1f121e943de1b690f6a21b0e1488650e986fa43a287dc4db21f54276262909c843707fc10d43ff89be0ffa24cc4db09310f461c283d0879f0e141e7509b840a426a116c201045908ce1008232852f081414b429b840a0a6a213c387084d)) (q (ReplayFast.packedGroup 6 0x3ec16d829ca7af0b7c8f453d5911221429e9c7211026106420b84f507860e2a9e8c03b01094f3e0278543071d435e2f093bd21ad4f363948726a79735f433653c9826607ac230870b236e139a9e3c32d114d4f162878426a78710bc36b43eb8bde0a721f4c3eb07d244ba5afc4a516bd4f0631386d8a77f045c9ded1ab0c192bb657693bd16b212d45af53bd895212bc5b253bb862a0a629dcc1e7276f4ec427453b581da17848a753b38e2246fc9d8d1d10bad4ebe07e8426995b119c65653ad81f64552891c3872245475e2c683ce89971c5426591d6a7571a9c0c08358a75311b425886691afa139a962cd7d0cd12bb657692c515dd4e9e07585e3056a045c89bd13705114cce331823d0add4cc69999330a74b013c11253a3a7460acc15a8d8aa74736341648da0a743152c1d3539fa46a10529cec65d08e14e6e163818f21ad4e66161818f219e08529cbc58d07a54e5630285a90ad54e4e2cc83d4a46748cc108539189ee0f12048c38101e2024438f538f8a7a0ecc026838e90ff0b1c86d818f10fe1d6c86b538d860608ca9c5c69d0dad4a7629f929ca71314f41d9856ea70f48d420b538586060a6a9c1c81b0eba045a9c0c6fb0dee189436b52c78c9a4b1a9bfc4ff09fa0fcc1d3937d80320f4a9bdc21506d21f6e3ed8784a6f300dc0198d7ea6ef09640be8352a6e703cc155828926e608523d1c039067203ac12b87a30f3a1ee43c0828909e608529bac62119294dce3da8780a6e34cbc429536f82a201fa9b6c0090511219e42c8866a6d70a243de877aa6d30a249b3c7b50fb11f7e3f787dea6cb12141e853638e3e1d529b0c3b90ae94d7e44b930721bd4d7626a8418a1b7178486d51258b5244929adc013004202fa043c03b010d4d66331856ea6af14dc116531786724c5a9aac85b0ad94d4e29e856ca6a3143c12f534f8fde1de29a6c7c70e694d2e28385b2a69303ec14f534782664af43b2815ca68b4be43d4888aa687013403f53418a1e18aa3a0c74101714cfe04f825ea67b1e2c108533b8b3202ac12f5273a4e615ba99cc5850ef94cde28383d2a45f48bc3e5460b8c1646ac451460b8a3e0ad43055335872213d420c52358e521fb2424c521246a2122999c46708da2b1a998cacb14aa118456b532f89ae03440e7532d8fd21c8a986c0eb05624c32305c5e30c154cae21e838a903320643c4532980720af40a7930ca64f163487e5325803202fa991c15700fd4c861f990bea63f14f41c5531d890a43f2305c65d0c154c6e08385f9053d4c662c685b2a62f000c00282570f6e0a22942c635211a1c3494253158bde0a62989c339262316148af530f8cba2a8a986c117219a2122985c3b30a7a01341c853098bca03cc20c530790b21e1a982c5e30c154c0e29385e32603182c440878b04294bfe01f92fd8a66086a97dc05704554be62de85d4a5af119c96b52f786da1a444274c9b972e329c1b08c9aa5eb109422d52398bee48e2361c6910d854bce01c820ca5e3158c2e95279a4f20efa91dc0d12475487642387e309d206f424151c3894e1a3c38581e7243a0d8c8e152ef83d64bb60ae8761108613aa975c1810d4e1272974c7130c361a0a945c70b25154b9e38c8682a5cb07ac03a8cb6a5c71324970c71923ad4b7e0b38691068d4b763258316a5b71c2c25384e8a5b307b427541398c7604e418052d7826618cc22352d58f8e1f4a969c27d0bfa0bb2968c843108a2224438866d0dde173a967c7cd109534a623684611a514b3684f802b051a0c4a95fc5bb0ba94aee31a83250ccd44660f38169095244642735159864a4aea846c3250262348e31a830099f333e48138661211933e632e866320512d2667c8b631692118c5a84cf9a2b233e46914cfda57e33f2965c193032a38a2964c563189147562b291d4a57f11ac95f52c78286116a907c1eb241d4b162538af4a5871a3c8e252c183d6058267ed2c119fa11b45a352c188be11845a652bf88d211745aa52bd8c6619a295dc1312561416e0b881b0820b455c448905a8203041408081dea573117c5754bd7896212cc2528bd6a56f107422952b5824a06c28dad1b502b14ace1de857ca5631c3c0f5846d241d4abe0ba81dea51f05d41ac524b80ea492a940c139250147f6150928f054945d634a91fca20f05d48ba457f83ca1c2405b92528afb15f427e857e8ee307943a78771220d4ab605b81e5243a4aae85280e2a55304e431d81cf0f960bfa953d24901c54a960f684d101ca1d1c851872d108a052c27552a3883a115a8b8c4d108c204cc8b884eaa5431cd43b08158a53f14bc315529d8096089a94dc07502c14a6608781e303354a5e0f3921ca52b1a3c3615277a4ee066a949c4b1096e2f6a948c27f21ed4a2609c9288a51f03ec14b528d82861162945c4e72387470c360528989aa0db431d827f250f0bfc942c7cd10ad471638591c4a50705d40da52818c760bfa93fc01b025149f693a8160a4f71d4c408527980ce0392672c6910d1e33920cec773033949de3b887d4a4eb1d8439a476b896a1daa1a4c34909061f8c3ea52738e4a1dfa938c75b0f4949be20e90d2a4db1cac3d2526b863a4842934c6a504b60d62933c03d24cb45a40425263a386139a13cc35901a2093c13c52619bea3e0c11b8f22a4bf207c421525d90e2174a92dc82f108149660f4925780e6) (ReplayFast.packedGroup 6 0x54868a69146aa3f18d4669551d8bde451aa8dc09d0136077aa8cc00f0022035aa8bc55b077d54560eb8312aa2753bc21b5489870e5222a88c14329de0c5a841c65f210550ae383846d0962139a8c1c4d1230650aa3b9c68f095e05a43b954598c6a5162a3fc1d306255166a3f88508cd75164335543b898650eaa3fc1310c6a51fa09cc21f0271543e2a38578aa1b00741d3550b8a12143c2e454f989ae481c34a94f88ee7066c3b99162a6cf4d9c1b4550986260c4409f910ea92b1c2c08784b52929541e42184e6aa0b107c22b536b83fa4daaa81c39508a554060208128a9ff0a2c1ab54fd8402081418854fb9afa19aaa4ac1e309ce210c4208761222e52540ae54f9905e2152a7bc5470aed49de84e836102ce49daa12c5c7284953d61498356a877108ca1d54f388ae114c0a083a6a9e30e1c1c18452a9df08141c385f90a3153b61638f48a9d71a540b78480a9d3149410846e382a23a02337d0a108b119ae33786e30cd5539e20f8452a9cb1c2c25884e2a9c70f7473154e1a40e490c91e51b783d604c48db54df8d1e05a436087730335498e93186c2a9bb1c2c90754db81da433aa6cc707096211b40f5928b0dd64ea2a6bc53320f547d626291f4a9ab1c3c27554c38042006c06b51b7a36e1392976c10f065611b438794c325d9534e0a183169133087c44c54d18df21bfc33f54cf80e6456271dce3b09d153361988680a99707ac0f48a76a90f1c3c6224c3588c230d29f8c04d26164fc403e41a18342521aa39c10f02b9366ea398d9aa993074424e5483a906341c2378d32a98f131c21c54c582620c94a559462a8b71c34a2d54c3838622aaa60c131287d48be387922ea97f18cc22454bd90d2221a917c1eb245d52ee38884eaa97304c40ae54b78e22138a917d08d08da48ba8add15b1bfd52662b1846f293152d61d98f26a96721740a254b18c6a0c9433654af872a1722a56d27502b952ae3b28160a953424472554a78d761adc81246ad8d5a213a706ce1d1c1a0f6c6c254a59c72366c72e54a38a860e4aa50c0ed0831527e236870f293b05843b28668a937050c18a54998e1a22629d2c46b25b14e8e0f6846909d6429406f4d9b8a864e920cec169033a4a520d0c2072746366c1588ddc833f067c0de81a0a92f00e410841638852434a0afc163037e057aa4ac1c30335524e385876aa92334cc5b384611a4d523e86a8316a91b2ff457e810f16e9522e5818c4508ce30caa32c70f28c95226210802aa8c35184799547180be51c2447c635111e492aa43d3a31b654b1630192c509d5521630192bca90711ac2368d0ca90307aca40526b826249aaa40c46d0c6a04c438784eb108651fe3b087c7111250fc0ae82b50cd144662369118a8fb1c1c3018668a8f718d4a3cc131225d51de02b8055062d51d638781eb08da13aaa39c7950fde43a2a38c309046551be23391f68fe71fcc275546d8062369aa35c0fb0535421e32f9086a3071a548c1546989921022a33c101084d519623493cba79613aaa31c6350cd9518679783d71e51517e1de808aa8bb35f427553d5a7aa19b2a2dc5cf0cda5166444886ea8af21c42e754559e520f6c7175363a6c60462a29c3f522195146099920ea89f01641d3544d8bc603ac144544b82060a6aa09c0eb2825512600d829e8dbf080436f536b87024daa9b9c5e526e51e8e15687a2a68f119c9a352a989aa4aa265bc1eb196d45c60f59170a8871914a21487f8a4621fa961c4a725854c3601c930ca653091c99452e588d64b929a2c5bd2689492e0f4924a8ed70d7c3b554358a8e50d2a15c1e72855508e0f69422903b117c40e5409806e08429cdc03928114cbe01a939aa5eb0dc4997523d81a248f2903c16f240d46b60ff91aca1ff0dc487f529d847e4a7296fc64525e942761b092de910707ec441487983ee21e226dc4db2139511e049858504a9511624283d4a887145c28a90a100560e7422c528d8c9a4a32a20c5470a921c0aa1ec4c3287950fe31a82fea87b1074a1dc177093950e603083a4a86f075c0e981b2a86b16242948518a867153c1d3543180ba077a1f6c0c907d950bea178ead05563a2aa17c2c3055a3c0aa16d239053950ae25484e69213241c4848518a82b117ca0a5429a0660f5c81654279912031c56b42cd84fe0b32a12c5c50a31508e06392ab237d33160f98cc4a84302a424683d4a83f1c4c33f541d894a46faa0dc1ef06f150663108684a82f16ec9d954158e1e4af286bc0390592435aa09c5e3050d207638781eb103a4b5aa08c43d2611503e16a829aa81b17b4213540b8bde18aa867c039219e084aa04c2bd0425501e29982df043544663879118a80b07dc43c91391105500e3f78788a1cb00cc87250cda19a4fd29ccc0392731500601d809f017d4ffe16f92fea7fb015c9e853fb884e10da9fcc3030536006c9c653f7a60e084a9fac039022d4fce29982d923d14fc639f87f0995b2c9c6568b28964f117c2368b26a72b21ec9ca53ef8b521812853c1ed214d4ce60fd851d26714fb607d82d7053a140410d4d31894a34c29b5c0f30bca4daa9f5c59f0ad54fa6150821aa7cf008409444df89b2137c20453e581f604a2112c53f009608fc11250e58a4243929f1c521042149ee93d83eea7c3482c07253df81f60a729eec0db0ea54f6e233856ea1c7148487153d98bde))) (q (q (ReplayFast.packedGroup 6 0x4b644218845111221c433286ef0bad008e01183d481071844a0f40818c821162000c08300020202660c5bd018e3302ae6c5530e0555a6a208574aa931c64278550d8ac63012335c5630cd62b42a06c439281a10caa2cc5bd15a31c34ab441158b8648ec08a827a958b1434a864ab18b2a0f3a530c69b158a2b445678a610c362aa637a86fb0d05298634d8a75158a2b44544869d15621a2c18c833306622a745278aa904fe04c410f82fb0f8a1f243e887af21fe07141a3835d14c24ee630d90d9899a1b72562c69b15122b3c2de8ac5153a4894566869b0c4e1b7425184cd14c24ee42b28a74958b1a6cae68acf149e1c3454485bd0d3a2ac41b6868b2ba6573c86c8ac50c66119c427883f2ba207aca5d50d98d361c3452795d3151216f434e8ab106da1a2c8a18acd03d611b486c945915514366150954921b1573e34d8acf2ba60a8454485bd0d3a2ac41b6868b0df6573c53a85652baa18cc562948f82864a34869822f291d575638690baaba71344ae8d2251599573e15086510669573634d8a4f0d360cb453a411b8c4e1b7208ac80f0f61001608d80050229572e29485070b1644cc2bb53b98e224ee2ae4c3c30b761c242d484ab0d1e173c43a87e3101e120cae3c1c507dd558e07680eb1fbd54761fa90bea1af149c86b487f806a21fa8bdc25922f554163229504a9af0b64a8e53ad85ae4eb2a60c325298114c629894d6a9cf1914a7343f18b860fc2a1dc69f287547d634d91f4a9371934a4d54538b22514a96fc13d25bd49ee26b927aa7531c1c9d4524f86e2493a8aed56322b9571631382eeaad755aca5d4f6fa03a3c4411c8f6ea8670fe4a1955c3ab86090c11e8ee2ab873d1411a8f98ab831c3c2734ee5847a090c7724f719ee2408411c8f12ab7f113421355bd88da117c48448998e1a2262addc591079d56e67c18f2304724112a88d51121a517266208c3108ce2c022a3c5470b9156de1ca928ca933087ca4c55b5a60e183aad9c0572b0556c60eb849cab5f56040c795a8ab5b3de478d8239206956ae83c82391f2556a67448e9704723b32ac0ce391c5e08e47334f5d9f1a3cbc11c90729de73bcc7ae4dc19b82560412282371f35569e13582ee8aa3154411655a59ed6377c11b8f0cab4704c40998cd2a3a71c448e985d4986b30d4582845f15fd30d62368c34ab43049c023559f8a8e567629685789af3361411e8d789b8b567470e823d1b895676123823b1f3d566e29694f69bd337a478b959b1b6137a66f4959b046a37126f4cde9046e3dd2acdc24104763ba2accce151b7e08e46d54da39b463e7c7a782371c39368e6d18db1047237126d1c2451b45565e6ef95959ed608fc80255938a9e0fe42e45529aa5240c2ac8c5690ace2d9aac7c33926e556368d493969b8337046d682391c3538c671882371c7d3dde12082371eed562e11d8eeaab13013c8a755879af208e46c24e2b9c6208fc71555819e9608fc7724da39dd208fc7a74d9d9dba379c6d78d9d047a368a6f3cde7048608d46e14de7ab02379a76ecedd048e08ec1208ee69dbb3dcc76e823f1e293dce12282371ee55616290852520ed560e2a8910eab0308e46dc48498a7e08e4424557f8bc61832abecf312af73b8411f8da6aaf3374411c8db4aaef17843064df3aaee37cc6d282391b7555deabb8f21047e3b7aabbc237048a3e02abac5472ae714a42bc55719bc63c4411b8f6ea76f1c449db4f5d985230942368afc9de73bcc234846b16093bce580846f18813b66779823f048a3b62779cef3046e3d72ab7c0391b2155b629282128c4b189429a556b8e224ec2ab4c5630bad559e4ea89ff128a27ac50e8635095a53e2a8fc6332a3d52dea5b91d1a3a2174a909c711242555960a88eb0888b18cc222556387060efa90bc107086d437694b90dd242d52be2a794aea8970d64a258354a58b1c3c9625561896213a2a2ec70f08be5174a0a555f8b220fd41e747f38e02164c12f87f30146077a3ebc36d0c6a0c7c13f88570f9a1f5c8efd43f03860d1a8abc4c10da922460f691de820b455c082889107ba417a8efc0b70966477a925c46f2495057e237815ea957013c113415f80ea057a95ec13329564af2aaec12503714386383846d21c1556e195846d2929556625d8cc4aaaf074c2785555898e1b62aa9c75d10c555463d787c88ee70d8c3b94ce986c633a25d1cba307c954ee087953aaa9f16242d9554d9d623f0c1588f0caa9716c428c551590d21af29e5c70f0c66117c9e554a3851654541ab53a3809e528a1d0c3a100c948463878075242207249d15549a1aa434a553c633154d551e2308c7caa8b11b42338c78aa8703f42185541802a008c05f553f87320192992c00f26492eb61af8bacaa7b074c18a411d823a06c2a9dc27f24ed53a601b94e8a4c712d4931553984b202b2a9bc3eb2a6b435421b47f3814e549a1dbc7f3076d34c66989534a93f07aca4f5535a52634da698d2931a61460e1b69182a92304c417d4b3da9222cf4a9a8b60967b11b42338d208ed7117c5938b57167a1dac575553588be2d4aa99c54f075554c6857929caa5f16a48e2552d8bde0a6aa95c42108ad54a681a83b51bd9549e2c9825eaa4b4a345a44fcb855a3f2aa91d0091d620ad47e14cfd8dfa1be430a86d6969333f45a4466fa9e219baa89c5ef2a2545768ae854f077d) (ReplayFast.packedGroup 6 0x2d1c7ed840707ce024c1ed8fdd29e6013c2a1837d03f21c8c3f4838f01164fac6eb54f387ea558c242808b2ac603a41f3804f0a86354c6eb840b09c213b47f095e702a20ec4213838f08764fbeb0187eca7d70ec47f04b479fca354c1ee8fe307b63f741f993a1003201841e8848d03be13bc2014605814a0fdc1e84541846e53a2048c0911fc903662458ab08123354c1ee8fe307b63f740488dd7007a15042bc84ff01b115061ed8fdd1aa60f747f1850701b3508420584ef011102461ee8fe3085610bc7f483db1fba03640488fdb07e6152c1d194f30c8215d2048c3dd1fc610ac2178fe901b23f7c2f08fe1071210f41d880911df63f848968fc502ae19845a39637169902461d88d4f012208dc0778f6081b33f7c2f085231fc2353c1ed8fdd09fe14b49bf8efb1fb610f402683b101b2024443d823704823d847e290c308aa15f467d865127dd03be2a6857881b31c84409838d082a0f9c23c83ce812310f4026803703ee0f6ca7487810f121c8440980910e7a0e441c68419268601f42a080ef02aa036493d44f9887a14f41be865d0bc213e4005800707221fb439087e910b2216c3bf93eb0c094e562f0930089f3178429e8523087a197420c881510261c949ca411382a203b41c08035009a0ec421e966d09f213d41c887f10eba1cfc0068113016201eab36c15101da00d4026843d083259b440d566f87e60e9ab36c75d0e7e044c05b807aacd714ac7f4534d82624d34a60525b83ca02dc91150b98b7a42e48a046c586c6180c362419d895e0672240c1e7095244f492d8480a293452431556698a5216cab33c0a1017d4fa698982ab0f3a1e048de523f8a5a4fa226ec4dd247d599691c829ea24b1c2489256638a0216cab30c439288a10daaffc4510755039e01e95fe81c303840e080e6acbf0dbc0988752acbb18042d286bcacb712941e1965989d2496c24156578dd60d1ab2ac23b047e19b2a7ac6a129e9594e34e87a0ac9f16f410f964f04ed47468e891be80a30d7c028562d8e3658b2b28c177098a441413681b6ac9f554417e564d843e031c2de888b24120392a4dc32f29351c0637e87010df25104884564b866259263218686ac8f11ac27556458b7a4ec638893b125b1590e283850f053a5422b20c6ff2b660c52b1fd403279d56262c683d4a96752cc0ef5553840e57b47f482b11da151f62909014a7ef14a42d991df8a0e13fc2bb50f78a16140c2bb4d9b8a1a14142bb49438a2614142d948858a22140c2d94825a1a61cca3ebd28d045e526a3dfc64306250a36146830e8f0749340d845e7aa961b5a29cc53f05e608f42b7885b215e1ed41138007050d0d160fd80930e3d0b2e0fc958884ab149c9fb95768397178420d41c79fb63f7c1d88d9a82db2c0c5bf810f1809014618f827f0c6a1a44383860323be1efc4428895059a0b2ca3e86670d821afc085803903ee147425181cb0fa6427487b8347068a07140e181c702ca05ac0b68585287e1f5c3e487cd0b9614e43c18569048a08e412a81130eaa1d5c41284b108e6250c3be871f0bce10f4028425588da119c4a182550fda1fa439495530efd250e66289432c7b07bc0da425584aa206c3bd9553882e179a12ac7a7001a095402885c307151e0e01c82110f121e0c3ad8725022611bc2b641cb8c061a44383827f063e477c44a86bf0d82128c31a88850cce14743df82cd28fa0b2c01c87c705fa5304a1f82390a7e072c09a87d70b96554c6628b00aaa712d423481132aa615b28efc7c30f9e477a945c4b503ce4a2ab1dc6bf0dda1742b1cc17703e212fc0da52a7818e4a9ab1bc64108a505fe30f86130a3105ee0bf817aac1300ecb04563585b20d5ab19c69f2c32127ab18c263275558be29785b2ac5b0cc4a0d562b8d3e14641e3849eac530cbc8a1562783021a9c1ab56258c8243e2b0cc3850a5e58620bdc17b00550f3620e94e7256e115437d864903ae428428c83cd0941223e192888e8047008c28c562383b21282b10c69b0941480e0c092028d3f1a7c3518518ac3f206410a561d8b5235a2b0dc5490c8a146202ec05d075558662c68518ac2f00dc439561589ae134c04c85870789584e4148470ac2344ec6ab560f8f1220a46b084d509a24e72b06c5e10829582e2f084d309aa1052b04c0a10055581e26a84d102a211ccb0088131045581641387eca63f135c26a931eac07209c239560189a613540768416abff03f401555fd83a6115292fc04d0719025e3ce809704ae05ac38f4449a976497c22455fb8d6e148c2d6411581a20452afcc6110c325092afbc6430e05223e237888ea78f07a403993c6a72702ac9c955f380c657caaf6d5ed033f0b241598ea681bf07a408780b7033e1db43b78761214605640e480dea96b369ca5a8f30abeb29a403a8af896472c8c0398a96abe7155c1d355f180f201dc52155ef8c921162af6ce89056a3beaaf5d2390531366e21e8d9aa603149c98055e996ea01cc57455e78bea17c438155e58c8a1c0c2fa845aabc7153411954bda97a458aaf0c5eb0bd21c0a8e5c0d12395577e31f863d0a31552e2d7954aabbb1c6c199941aabb718cc233866cabb3190433f55d7aaa60462a5fc13308ce52fa94dc1e92535574e2b895d2a5b31c4496c55d587920ffaae9c573222557462b2870d018e44043d490fea45b0eec91655cf8e1a)) (q (ReplayFast.packedGroup 6 0x375c026802f1fc202441d68d5307ba3f8c1ed8fdd1f4607ec2c28097016e036c7b0854301ea1214aaf8605020210a47f4852303163f140aa87370e421df487485db19dd062e6a983752bce3f3421584270d6e3a9c21d82c707221f7c1b540f581120ee47ed8fa301b63d842a1809303f60df41de8dd7009a00bc7f083ad0b3a02bc7ef843d07221fc439f800d02aa558c7e28ea7080609ba06dc0911aa60f747f183db1fba15348b6910f0032017c02d93eb03be1234a10955f23be57dc33e87be812f161404981fb01120ee47ed837d077a375c026802f1fc20eb46a783dd1fc60f6c7ee84130e6e1cec3ce8721012e1c7c3a19447262203a405c8337030a03d47b081cb0a9a45b406d838d251a542421e864708223f7a07ad3cf21d209c4139923b088210f493d880b031603d206dc0911aa60f747f183db1fba153486195f301b6443a209c08907723f6c1de8dd7009a00bc7f08091075a354c1ee8fe307b63f7403e807b02ae05447e28ea708063bec11b8f612186104c8ef942103be016c8fc441381120ef46eb8fe107723f6c026802f075a01ec0ab8fc500fa054475384031df608dc7b0867d0a9a354c1ee8fe307b63f74af9916d27d657dc1fa9110880714b489640db80b6077c246818281233f841ed8fdd07ba3f8c277809101b63d84031805708120fd400c93eb01120efc0e3841308061adc7e644138122036c7b0805700c602241df83dd1fc613bc7ed840907ce006c02481d3075a0f6c7ee8721071a45b421d843d06e60c4c7ef85f108231214213440387b63f741ee8fe3012200649f580db1ec2015c6eb84ef08120fd40e385230bfa00bc0078d530f0221ec7e688731df614b46f8821b0ca244cc15082e90c0e17842158fde838f354c7f4966b219237c206dc3dd1fc613bc1ed8fdd01b63f6c1f9840881b70874048801907ba3f8c0ea81d301120eb41ed8fdd0712150c03283bd1fc23f9428e81c721d24f3c21e83e726ca3f7a048c08901b6375c1dd8fdb01223d8402783bd1fca14f428e8fe1075a100c1f3838f038f1c8442d9333038d100e1ee8fe309de1022048c0910455036e1ed8fdd07ba3f8c277840907e63f6c02683e7005e02241d680db279e1fc439f83ad1fc205540e3c3731f89055611d932281b73d841158f610123074c887855506e60c4a044c3dd1fc60224277840a81130f6c7ee81c7014a02a400c8d5307ba3f8c0ef80891fb60fcca19856d074e114428383cf09161c0c2768402811310447b080891bae0f6c7ee81c7015202946a981df02563f840558fa30122353c1ee8fe30712055432e8fe908523f7c21e80da82ab0df411f804b005e16140fd851d115a4e240aa885b0f3a1c8404b9447271e09c4139927a882302440448dd707b63f740e380a9014a354c0ef80190822091c7e28309045510460448dd707b63f749c38fdb009a3f8404883b5005e104428e84130f4a1e7c3f7873d0e4a4c2c9ed807e882702441ed8fdd038e02ac7d18fe10112375c9c38fdb009a0df410e83b5005e02a40528d5303be10442c281fb00420064047851d039657cc9c78c1f045614243f887e90792050c213800d08261dfa044c3db1fba071c0548d53002202222b6c3f32871104629f853d1ec24e1c7ed41c7812210447b0808b1bae08fc025802f07b63f741ee8fe3168e3e8c29f851d1a9e35447f083b5038e1cbc2b6856f0b9a172c331865708ce01fc39b879d215e4c4494e92810f8e21444b4869326711cbe0e3808b1bae02447f083b508223d8411f804b005e0f6c7ee83dd1fc62d1c7d1858503f2353c42d88610f3a42bc39e9447253a01fc138815702aa4aa44b48096838f022c6eb80911fc20ed42088f61047e012c01783db1fba14fc28e81c71fd219742b7885b10c2218c390873d0f164c2c03f90e51fb6055c0a88efb26fe3f148968ea6838f022c6eb80911fc210447b083db1fba0f747f18b471f46071c21480db07e610120e3c3dd1fc610a41ee8fe31fc2022c6eb83db1fba02442088f61168e3e8c06d83f309760f4206dcfdf07020ed411f804b005e024c0fc851d1a9e35447ed81c726164fc413887f10e42036c3d3872f0e7e003442d9311253a4d0c0b5934d271133be21d8426968f4fac5a3472384c23bea208c3db1fba0f747f193eb1aa610448bb84ed0815104604883db1fba4e1c7ed821d0e461e94208808b1bad10463f7853d06fa14741ee8fe307b63f74017804d271e4c2c1f38115217e0f447d1848503f6024c8628fdf08221caa391c21d07b63f741ee8fe327d6443c11691fb0092006c6eb81cb0e463e8c5a3c599284253ca391c3db1fba4e1c7ed8091271e1fc43c587e9005e0ecc29e837d040214741ee8fe303f6024c2c290e50e461dfc77d85db168e33bc209928d084d104e7ef92c70822104c67b4cef8bb60e1424283c71fbe14642f085331fd12d1e1e884851fbe4b1c2088cee83970f6c7ee83e7022a42fca238fa281230f747f183db1fba3f940488ea7168e3d842a6857909fe14b4b358efb10f21e0440995f307aa511423c956303963f7aaf9c019221d4fae2ca848b07a94e1e1f995f2968f0f6c7ee8b4707ee101a5a3c0911d4e0f747f183db1fba2d1c7ed8543009e101c1f393eb1f4616640559393288a11e4ab18fdf1fc210f49c38392a9e70d5c99d53eb87ba3f8c0488ea7006a) (q (ReplayFast.packedGroup 6 0x43de0ed87029c27190c18849afa15e4e5a4b6c0f30f6f0ce414487b7229525ae0ba8352844f0bc41134963858a0b0c76b495fa0de41641ed8e6292af41ac82c83d91cc522f690d874c88f745fc23d85030a160e0c45e857922b523b63ce914a917b11ec6ff896b119601cc48144d98a06005c10d447b87060efc00f802508f6136420080d703e61c7487b8c35130626bc709896d117a255c26b80c91e5a0dc41bc89710052007c199833112be23b40a2896303d204cc0ef816525520ac4a564e1387060efc23d90f7135e4684705cdff1e5a08dc7c549af8a06005c862821a93071c740f986e986320de223dc383077e11ec46e89af21ee46844c1871b123201cc6df821f13b20cc432186e7aa7a0de223dd39f070a0e1c46c93d727b61b9c3748709146626ac4bd80c71222496403993232146384c705877502ca11ec9b68a1ca7b74e7c46c8383077e156c4d585bd018e25ec2eb88750e9e496448853d783d224429cfc711273e4b6427581eb11694e7e3888383077e156c42290a310e2175c2e985b50b7a0e0c1c2840907fe230406081ed01c60f6c82c53978a8652aa9c5c6fb0dad4e1e25294e0a6ff02dc071536d870a0e1cb105365818e4aae0f680e290130f0c404880107c543860f692ab09d1354e6a990e1129d4d0e38691c8a683428c42284e8a39303242dd8565239127ee2368461140630d44fd477782620dbc3bb9298a667135c4824e31826611849074e2b9c560914718532387060e1c098813313aa4b1c50652d58b3a1752960c1d106f1490e9218a2f0e2228da921c70d0e1e28aa8d2cda31b821aec6f94cef8a2a140c1c3843319de10c289fc1ed242544b60f79172a1c3438451951118052005c1c384330862188409450e18952289a862c3332285421e23088e89fc71c347efc565278d3e8e8ff92969c7728744f5836129bd354e6a984af096a28726a9c945094e24fa6a7d1f3248621f2677c1250c5530d632094f0983f0d843614b47816e429a456c1d703a606d2452c2c51e05218e2d491d290b707ac87092cf29812096a2a8f3290232f841968af490171b4436587028fbf0fcc9cb47a582fa54e23cbc1e7095238ea1dbc4690ad20eda3bfcf29006e397a03fd5ed00fd1d162c4858b0e051d0e2368131064a4b0239fc3632ab51cf61cd864d2a211cee15f82b7207d1cde38986868e5f13fc9a04725827a0432391c0a3014a166a349c6412a55195e37f86f90d0d1866ac28f330a3a3cc2308c6110c321462303cf450cbe3d222e4d087210915b638d964a8ad731141958c048a832df45c0846d15c114e62108436890330d42e444798c82193419a44778e2e4e2a212c5530c820eaa20dc4f70511104e24284ce882319747c943d3899e121421b43919d1a0ab478341cb807e02120e3c383073604f422b84250a31062e78a865d1e3105562f69618822b0ce49b6825682271b4cb17410d8c82115a07ac169090103c60f384a909d1036e25991d2817307b4a6a40978d7a44fc2e840918bc60aa429c40898c9a534a03fd5531e6901f61af827f25224b54940400b81b601fc044800b1bae0eec7ed8fe101723f7c21e80971fca14f41d683db1fba0f4c1f3838b0fe21e2c03e8f61012200fc77d823929d101f60058dd707b63f741ee8fe30b3a02bc03e918504dd036e00880918122002c6eb8d5301b6499203fc3db1fba1664048800b1bae354c06d916900fd036e04483ad0016375c7f080971fca14741dd8fdb01723f7c27c8fe9087a14f41ee8fe307b63f742ce80af091a02a4a10939307a2141c27f83e707161c8442d91fb1ec24ccc7e293d704dd02e604b8fe50112002c6eb83bb1fb614f41be8fe10a3a02441d68d4f1aa60f747f183db1fba12149c986051f4604040fd809308523fa432e80db02ca075c054942107a2143c1f3842b084e3a9c21d928d006a0e2c45287f10fda1c847b087a70e8a209c42d804f288e11c423b856b001a09c4388810d254a02e206dc0910016375c6a9916907b63f741ee8fe3090a4e4c03fc59d015e021401f826e8017025c04880891aa60f747f183db1fba019c0058fdf090a181408083bf07e60f441e780a90a1e56fc0ef407d8b3202aca1093eb29e5002e04b806701120efc0058fe90702103401780971fca02241d683dd1fc60f6c7ee932107e63f847d1807d03f6024c7b0823f009601fc38f9563085e3a9a03fc7370f0201fc87281511df644ac753400b8702103404b8fe50a3a02241d683db1fba17840058fdb26420fcc7f08fa30cba01f47b0853f047e4ce43cb407d904a4692005c5e1012e3f94005804d0a7a0e04017851d07b63f7423c93931f4607ec04985850efe1de43f4872b081e4c2a005c0971fca013429e85e1070200bc28e8089075a353c6a883db1fba036c221800b271e0f9c85f8fa303f6024c2c29339218a1de439b811504e248ec395823f102203c49ee807c801717841c0851d0fe21fb43f7878b0e52106c00587790b0a43943918fa281b74e7c985409781120eb41ee8fe307b63f741de83b91bae3f847ed804d012e166405590bf272651141f384791fbe10f41c687ed0e52583404483bd1bae3f841dc8fdb07b63f741ee8fe3012e166405594451fbe044c75390bf07ce0eb4026843d071a1fc43c593eb2a3a3fa40e3912b1ec2150477d409781120ee47ed837d077a) (ReplayFast.packedGroup 6 0xe141c3843e84f30e0c1c39067087a414a067c0cf0992131c13c846513f227dc470899b0afe232a13cc91911d2248447a857f1169033e20084c9098e12ec44280cf106a24e2067c0cf11aa237447283c30b52272a067c0cf0786272c13c80b7129216a44a7427987060e141c38e6d087a39c2067c93f144e230451040cb870609e4a7886ff070a0e1c22a81dd07fe075c37d84a1118e0dbc0958c35258e007c251837b019e490c3e289c103c611fc5178a25140603c41e1883f0efe20b4065447f830a0e141c384a104fa11b44ff8a2b0b760d5cab340cf84f2033c26394f10dee0e0c1c384550dfe0e140ee83ff03ae1bec25088c706de18b487a893f127225244a788b909a60f0c38485bb0d1e0324429880f23e5033e2638279003e09f423f94f107060e1c22a81d7070a1bec250812b118e128c43e80cf144e288446a88c18afe269a43ec38329e21bfc1c2838708aa07741ff883594022814466857f133d033e0f1836f019d11fe1c194f10dfe0e141c3845503ba0ffc0eb86fb0942231c1b7862d186a128c48e890d120a246438685bb29f20d5c48040cf870a0f0c3bf816909a60dec0658831106a20343a9923b01922302065c16903fa21f423f86ed01e64c2493d881b0196033c00649c183fa0dec1c28911123a243448293330e1e079c0b483c301e21dfc41f882d0e5a11fc06580cf01e64f3498447c5870653c437f8385070e11540ee83ff03ae1bec25088c706de18b461a84a30f8a2444474891d121a2414999870f099a0f0c490868f243a214c4a6c5c311e91f161c1838708aa075ca7886fb118e09f43e2846d128a24dc4e3827f06ae27aa49bc1d303ae4ad23e2c38329e21bfc1c2838708aa07741ff81d70df6128461a84a3145e25345128a030f8a20fc416920706ae27c2470c4c9126d09e613c893d136e0fa625184c713c2283213cc01f04fa13342648a19141a1c2c13c8ea91382268cb1689cf04fe27940ba835306ae093c37d81ef0e3623440d8842f0cfe28442ad90b884f3283428a85030a22142c27b401f8a2a140c288850b04f20fa4470893d0992283400f84f789ee285200fcea90a2a00a400f850b134658b44e7829b046625c410f8f6093570de433d897ba2fe0efa470c3e9146e28ec50488d908c224741f48a371dfe28ec75488f91d52145401488e12c5a0a6a470ceab11c20b142178efc91b328bc4d5962d13aa244446c897b14563fae0f48fcf80e65932754c1250c42464a6aec4cd1477421c4a249cb87060e141c389ca946f0e0c1c283870992131c25d893f129e23a423289370802252444289390b520f0c4e5d07f087a41f21f4c3e91396119c220c441016e22d2504c45f13fb119c48849cb87d209e428a85030a22142c4e58a0d09ef11b448443e984f20fa427b89cb898e26de50c89a311a215fc50848e19d520b0c75544f79dfe0fa40c28279098e450c27b89cb136e28dc2bf88e09397061428a8029002e0ccc198812905363aa40c7844089ef1454014801714760ccc1988921139604a414d8fea87d309e42518385070e27f41f48a0d1412079c90184c113ca2864348909d0e160d8493b87cf021622548c985fd0d810fa64fe8fcf07d211061c38441087a3982220c3831cb90fa61c18385070e3bfc1f4843fa0ae10f482443e9831e0e0c1f4843d087e10bc761443f887a0e0c7939055058a46821f4c383070e43c4217904b0312079c26a843f08824aa43858363012a0e1c7958d5d20d200dc357887326021e0427b90b707d20f12954c3871e5641a416280370a4e56d443950f1831e0e1c7634eff87060e1c77f4fcf87060e141c38a1d240613044f58a3306c23bfe817843d205527f613c84d302d227f450689ab06e2244409981e311b2031c396874726fd27f613c84a313c2279e23088f5116a26ec48c49e19346234450889bb816e508a13cc383070e53c422a86f703a61ba413c89ba93b34bd44db49bb986a0e0c1c3845503ba0e14a7886ff07fe280c0eb86fb09422894316812b118e0bfc3e5880f247a26da3e2c1eb099a4b6c51d427987060e1c96394f10dee11540e986e903ba0e1437f83ff03ae1bec2508515005209e4236890d120a265447481b1256a10bc14d87c511f126562368383070e11540ee838529e21bfc1ff890503ae1bec250890d0c5a04ac46382ff0f96079c0b492f511e909e613c94f10c5a0e0c1c392c70dee11540e986e90256231c17f87cb03ba0e1437f83ff03ae1bec2508911143a27fc4ca894503c605a497a89aa932b1454014838503624ad4217829b138e1f161e18fed1f9e0b1477f4279a9e218b41c183870dee11540e986e90256231c17f87c706de07741c286ff07fe075c37d84a1098e09e4264893f1272253c269868f0e0e21442dd894884f353c437b8383070e11540e9862d0dd204ac46382ff0f921ebc3e287d10f96203c3f187c706de077437f81d70df6128c1c1838507fe0e1c250899513761c1c84e89d913fa09e44f349d989a648f434788510b7a28024ddca05247a289a4cac9bb133e269c497c3c321e1231e1c1838729e21bdc61a92c711fa277423689d521ea131c4ec88c7125e27842bf89949fe3190c3414feb929e28640878ea89e0302542c382569dfb0e0c1c38ff1087a3faa755c383070e3c0421e8efc9d530e0c1c38eab087a3aa28d0c0372729))))) (q (q (q (ReplayFast.packedGroup 6 0xabc3b4c8bf12a6081400e81ff002a23c404280731b41066e0cd8991040a0074100801512a61da41598f5f046e02146ea476992a622fc00e81ff002a23c404280731b49066e0cd89270bfa08140ff812505d9066e0cd82eb92a600740ff85050402143400a819f810a15dc6f9419b8bfa20d44c888e1033e26e491289a90966067c4dc92251352079c2fe883503b6265c0b3819b0ed21f3c3b687c71322076c4cb8167030a009c00a88f102520bac18c8331132604c413f965705fd20d610281ff1069067e0c285fd040a009c0ff801511ba23c443e81850bfa076c4cb82eb0666067a175c20503fe080470982eb1326264418e827f021e3a8a46ec5fd1366180c4c888f111ba239625184b5198a26a246ec95313660cb40f181db132e08140ff82e705da0cbc0858993070604c43b6876102b201cc45f41db840a080c4b5892703b60d4c0e883550dea0de4478820103ae1bec18b899311ba26e419989b303c61c1c4a988bf135a01cc2b294cf2392223c4d4899d080226620edc205040625ac493899103b6238608788f083b70814101896b1b260d4c0e881d903b623844dc892713220d8c75d48e1802a43020cfc92713220d8c102802703fe00544788129021e067c743435b83020d6a46ec2050406364a46cc32f2835235637d86f725820d5a468c70f28c5233631a81310ec21f1c444815d298219a408592d29197005c30d86fb2ba6507a463c23f048a3b8a460c0a123dd22e66858bbb095e340245ac4cf28190b2e2a182ca86b7081410186a706b522160f69222901f482444547c58dfa1b623bfc71b2835139e38584e68dd31c3c27145c38df61b6228ad0731cce0f6482e4511a0f641841ed8e6a89b30db438684d8804b135c012450ba85240da281c70d0ac6223a27bc131064a49d492544d98b7653e224ccf3b271111fe0ee83fe88f7204c43d957688830c9c1968aa287d307aca15438783da467a1c2c80f0fc60f0cae391f087070d848cd437b83a20d6209cc35306aa0744014c6f506f100962e19370803f5454420401788f600a400b8383070a0e1c00f802529e2115437b86fb03a613c424c8431086604e4094862705c2354c374901282730e1c00f8025086630d40928cef004a0e0c1c392c70a2a00a414d9107027209e618c912c827304e41c18387004a11540e9801f29e21bdc27886ff070a07741ff84d90df61264095862d186a4b1c13c891d13ba289455189f103d605bc13f82ff13b21f2a13cc13907060e1c012845503a6007ca7886f709e21bfc1c281dd07fe136426b86fb093204ac31692c708da1c3c47e890d11f224041b7869504fe50fc3e3894d10a104e61c18387004a11540e9801f29e21bdc27886fb0052005c2188433027228cc31381290db609b484b4139803e0e1c012838308aa074ca7886f709e2244461a8a2f08624b1c2199099021617f41c286fb0932075c355870719de354c4a281e306ae38ea067c31b0271009600f8025019e331450640cf803e033c8888441003e3312067c01f019e11042658cee819f007c1c392e1122210c4232837b13e9009600f83870862033c012847f07d209e223fc0cf004a007c1c384310a2a140c288850b121211b450a83e9a2220dee0f7871b070626aa067c5150a061444285845d08d62422012c37b13e5007e23f80cf003e00942308919015e128c45a942311e9009623f80cf07d2007c01280171222119c46c80be84f3117c13c44d993fe27ec48243e989920fa223fc3e909920e0c1c3845529e21bfc0ee8383070a10fe1ff8408819f033c1f4c01f004a005c05f40cf8992007c0d681af0a2a140c288850b141a464c27b85150a06144428583830e3624241bc846b0cf625ec4f940cb8bca25b200fc5150a06144428580cb019e56f406780cb003e285413cc4611239007e00f80cf019613842518ea904f2279c06584e1019e007c754827912e2284421f83e9143110fe38881e71346234490d929684f328ec49e401f89b2007a067c0cb094614540148383070a0e1c96394f108aa30d4463862d0dee1bec37f812b03ae074c0ee84a10dd20ffc067846d13f6289413c829b15460d5c4f8827f05fe1f2c3f1920684f353c437d8385070e0e0c22a81d70942032c37b81d309c2007c95a843f099d033e1c194f10dfe0e141c3845503ba0ffc61a86f703a61ba437d81d70942032c48e890d120a1c3c06792b511d2079c4ca816904fa596c1ab86951201033e61a891d07060e1c96394f10dee11540e986e903ae1bec46380cb0a2a00a414d88f906ae240413f8051132a248426688e88197032c0678a0d003e09ac13c40cf8196007c1c1838729e2115437b81d3019e28cc26c843f8c4e10dc16e8378819f1aac065838329e21bfc1c2838708aa07741ff89ff0df6075c2508a1d186a28bc96385150052140c26783c3030a24dc3e289c7053618ac3018fec8197033c26384c9003e14540148017019604a48c99147186a26dc49e40cb803e0e1c065843705ba450a065c01f05be450a00fc43f019611fc00f844193fa28ba00fc77f003e09f422084cd070e10dc014801710fb04a441ac33305cd110622080ca8eff032c13c86d30883221413c443f819609e423f85030a2216cc6ae80cb08c211021bdc461120509e61c1838704f20dec1ed843f1cc111fe06780ca887f10f472e437b8706) (ReplayFast.packedGroup 6 0xa14139827105ea066c10f8285004e0dc438b892312fe22ec0b38347026223aa17ac19b04e209cc2688371068209fc14182f4850b07b40f388b685071c3c3888a3512022722066c94513a624840cd82050406009c6c989e904a225044a4895304a622c4355801d03fe080400a826d12ee087c7af8edf1f060a14141827f126e14940cd821f03ea091401982150f021e1438f877d10ca033402685c10c7216b487f87b30a89254e0cd82011c6e087c4bb4949816e235a4a2c2050402022410180271b26066c1b8801d002a06840428d9b12122594491897712fe25bc47588bb02ce1c4449fc0c722e1247e013820503fe247a1a3c71109a21cb40e7883f10d61f548df85d5068e128c2ce868b0db52486013819b1242248c4bb897f0b7a1c4445d91410f624474423886b237e03c42ea84a312e6167434d87a09243081410180271b26007400a894513d22504514892106ba27144808085127e28b46cd85651ba12486100820312423d5a4a2c2050406009c6c9819b128a27b446485bd0e22450488e886b25aa24e24a2c01d002a02140cd81ff0a0a08042868203127e36d46cf8dcb043e08e411a88e11b9215dc1988901127924fe0cd820503fe1414100850d040624fc76c85771202068449e821f1eaa09fc461807311ed24f6496835d137924e60ff82031271249e1599302923f189c173491d895e4a62471c633026644ba45fc4d509a6281a175c2eb1c590d6e1eb8e0085ef179498b937283b709fc7af41a1840a08044a2402783360814100893d124e252401388e3147207b4388921b25b2247c03984612c9a285c04489de804f252445f893d124e07fc10082f711b607b40138a1f06b627b40d08d9b1212254c35d83610946368c4a3826d129906861028901122a2724039832706be375448e827f13ad009e0f6819b018e134410285050402143425389530aee240448a89c900e60c9c0138db91c26087c4eb40279392245428685050aee066c1b88205004e07fc00a9109066206844eb810b025204c495081db02de27b24a9c70b040a07fc1008203121236744a989c906be0d8c4f6896b128d254e18c81ff12020cbc51a891513ae11b4466950685ef24f449388bf12920bdc258819b0b7a22cc0f5886285ef066c2de870b03fe080406381ed243646fc94b92db0946253c057922301c616743a791a510ea0bda4a7c19b018e16f40ff820304de16742ea88750e9e496448588e7129b07bc8ce4949927a249c0cd81ff040622ec4bf898d03da16f4258942323a61674057826e928b0cc4709493f83fe08041018f57046e3bb249ec71d21ea07fc2828513040616cc49cd54104dd2386102820311c1249e46b8977121e01cc5188927127a27144808a2d12ee235c00e801514521c24042890f03d2366c49c493d840a080c1af836313d225ac4a0493983fe08046ce8319033608142b288a71b86282c10f808913a5249e46b801d040200544938921126f02146dd492191ae249c00e81ff002a24840428da4924f25dc039890e924325dc0cd801d002a087c11a823713a6021448ec5050a1a24246ef83310aed2466ae18f6e922308ec771490d8aca175a484c1ff040237ca480c20503fe0ccc48049058712545a0cfc01d03fe1414100850d002a57740cf4903840a080c4b591f52bba58b448588ff11f64a4447b42f78ab6175a17ac34305ea0bdc89749018c420b9a47ecf75204e08e478b488da4ba2232478ce2b2b0e35da45fc01d002a021243ec1e90e1a51ea41ac3c31a9d1da60a8930c85d708e472d42cda0863c7c1598fd283b70814101896a83370b3447e89930ed2066c0ed8997040a3f6413f8991106a0baa166c9ad059a26e447e89930c4e186c43e8990910f02146f942cd920223f44c987690336076c4cb8691110e249c0f789ad0e1216a435f889b112a1f043e788bf132209fc1669291068e042c4d28165098606d245fc769110e249c4d687090336076c4cb86910b521afc44d88f1117e07a448088fd132607fcaee89b3119a11b44d488e58e3a43d2443c1db132e1a4448087690336221c43489ad11ca4542480c8fd132623c41908952910f221c47e899311e21da40cd801d03fe080400a89011206264419989b312a61c1c95d80850ab637ca481c8f103c623f44c981db132e2394a9d490191e21da400e8015117e02144a980731bbd23f64788205040202244d088fd066226cc23389530ed2007400a88bf010a01cc6f748fd840a080447cc311061e23d637b88e983a60de243ec1db132e26cc13f89530ed208142b28d9b1fa91da64788953135a22fc43e83190336081410081e900e61da44c98089066226844d986330266119c386949c8ed3076c4cb88e91322007400a808512a622fc039887d0336081410082f104fe0cd46ee87691b6e19ec11c8dd891d321f44a988f1066626cc0ed8997040a00741018015117e02144d68d9b00e61594470cdd10672376243ec1db132e08140ff887d13220b9c172862713720d84474487d83b6265c1ae835f124e44b44dc419b840a07fc2fe819b054a0b9c4c8419b8632066c2fe820503fe21f44c882ed06660cbc08588e1132523a6092892691c323c409889b312a6076c4cb801d03fe14142868203002a22fc042807311ba1d7c3e194c1211a0ce46cf82390aee374246ec1e900e6056243ec19b058a)) (q (ReplayFast.packedGroup 6 0x1c243478385113e1af219fc35f25210cf66568aa285fb17d4243842685f7005c864859702fd0a361ed8f86850708dc70142739db255e46cf419b83ce066a09bc501026d094e384925284a312ac49741f583d6591a0edc69b22ad03360668de6839f154caff41bf82760a32041c63d0105067e387876a83371c2c93141378a12544a09ac1eb25d904760f593a881b70d8ca4a40cd84823dca013c1710239008e06a953e803b0caca4040158046033409a80db03360814100897f033e272400a825113ad0056011897f01b6033400e81ff04020054b168d9b110d008e0cd81f5018e033401381ef0e2e594409a80db06e2081400e8201002a16f401182f1011258b445f8d9b010a24244b981bf12de23ac0b786950e1a04cc31981e9225d008e01380cd033607d40f787172ca204d40e780170a2e143428280cd004e07bc38b96510a26066c01185bd03ea031c09a80db06e2076c269816f0d2a04dc0cf8901130e21f447541378336031c01380cd01b604dc4ad90ff0f621eacae8874f0fa22a8c92c8902826f04d406d80cd004e066c102820104fe4a447af87d5043e211ca0e813683b7033401381ef0e2e594409a80db033608141008973033e087c0ed89c283eb04d4066802703de1c5cb2888d30d2a236c06d819b040a080445d819f03ea230c4628251843e076a105cfe70413002c72241a1836e424c08240dd80e6037206dc0db026b066c1028203004e364c46480c713da259409a89cd21fe1ec43a7925911fd04d606682050406009c6c98201011258b44f189ef1fc623fa06dc027019a44b418c871703de594400e8015026a236448080851b36036c0d088c511f6258413989da8343066c2de8371034222ec4c3897311d6031c3868635068605bc34a81e928f106860cd85bd06e2087c0d088d31166237c2698695250906860cd821f0b7a031c44587b10f5e1d3c0d09259123506860cd85bd06e21c3431a834305060cec37940db803a0054042819b06e2236c4bf8a1f122a275c51a80c709a605bc0f4934d0672036a09ac027019a44b418c871703de59440cd8371040a08040d0813511b625fc50f80c709a605bc10489d7011258b45078a35122a119c09981e900e649f2104c19b040a00740ff82010a1a00541044135804e0334896871703de59440d0819b040a00740ff82010a1a005409a88bb11a61a540fa88c5041309fc10f8edb058a3da48848f65048a02146db41f5819a009c38b81ef2ca2234c269819b0b7a44b418c8371040a0804044962d119e237c45984670c661c342b293d4826b066c066802703de1c5cb2881a1026a07d43288d9b039e1c340cd80c70b7a0dc4102801d0402005404488bf010a08240f4827312e625bc0b7869511c508261028201011222fc386819b0b7a0dc4475890b120e159434a8633217507d606680270e2e07bcb28813503ea07a448d80cd2c5a23ea0fac0cd004e1c5c0f79651026a06fc0fa819b018e0dc410282011446276c269816f0112284c48d8133249249620fac0cd004e1c5c0f79651026a066cb1681cf93a21cc426589d2837f03344c3962d12c104d600b819b018e145c28685050a26008c01380cd225a0c6413f81bf026a25cc3988137899625da09ac27f03360dc410281ff03ea0804101821f21fe351c7aa8edb1ec61eb43d8825304a20cf4105820906fe1f1c0e782fd026e04d431c8637229d06fe0cd80c7004e03348968319037e07a4475821f21fe554417d4283833616f41b8870d0c6a0cfc1a1828310ae06fc3e6943e8687066c26995d112e50cfe0cd8695067e593c4b942838c6a1c340cd80c70b7a0dc41028857109e1d4443592f90016038a0d0c19b1186031c4e48027019a44b418c895b034226f487f87ad0f8e0a0a17cc71111090bd62369475064a233442142858e2a489a141c19b12b6087c00e8015010a23dc06d8339292106864ad89c9003a00540d0808511ee366c551827380e609ca066c027244a0332139c56511c1036e0cd82010406087c0398db4819b081410180271b26066c1b882011242033406d827313d225044bb88d7067a0ce40f2835d043e031c4e28d47120228b49a6890e84e709cc14284d101b6033449082050406009c6c9819b06e227b44a388db067a0ce41ae80c71392240451a934d122909ce49c8285033616f42ce91d3094609b438884b3094a22dc4a7892281b7036c06682050406009c6c989e91282274c1ae82831389036e06682050406009c6c980db04e627b44eb835d13920a0e197891e84e71c4406d8285019a24841028203004e364c0cd8273139a23144b0893d2436240496c89db08da23ea139c205003a07fc1008015011206840428d9b04e6232445d835d1b3a0cbc46142738e22066c1b880c704e625944b788eb067a45c2139c7110336486c25991be81b70814100892d128e068404487111246239c4a588b71fbe24ea066c945019a036c1028203004e364c4e6892d02ce23144eb87111121036e0668285040a080c0138d93033607fc10080db119227b44b2964d043e45ac1228ede81b7066c102820104e63d7c13f80db0b7a007400a89c9120225fc6cd80851211036e102820104e63d7c13f892106860d040cd80cd050a13441b880db04f60a0c3d887af039e0be437940db819a0a140cd80c71272167445b80db11b509ce490819b019a) (ReplayFast.packedGroup 6 0x3c4e17691af053d37966f29021048a3c4a7b9cb17043e2cd250bc9a9142d3dbe61b84ad16f93da625b8b7c9ecb2fec5ff8c0317c64e1c60049c9939257bc1a34f638c921562738c13d1ce13d5e1a38d538c92354a7aacf6d1e1e08e480a4f3b847a090c770485d90ba040421b4e3786aa060a175c2eb1c6d3c961ce802a9e3f01340258f7a85970df41654f179dfa395a77fcc2515fa11846104efd87b640b26facf831bea08fc8224eed9e8a091c6d54ee385fa10da76cc9bd13660bb2761c5f705cd3aae32081449d530cb41928a6a95ff33bc18949fd960227f457f4e77893e2bb2738c42108a9071ea2181c725bd108e21184ce9cdb1a9435088fe9cbb26dc8844e5b962e55146444e4d982e1a446214e3b8e1a19b269ac70f0e0e34d2716c0a107fd38ae4de89c1086d384e37f86f90d0538362a595ee9bcf04840154dd18df6166c6774dcb937a4a7a51dc01914751dce08787729b9339dc32f8e7a9b7326f48a349db8e36276a51ac395146928ce5198aa29b6f279c1154db599de1c0a119c8e10465364e0f381e514ed23160dd88c487c312b41f04d8f8b161a841a344dd89ba19241a34d778c6a0c7c9624d5da0e240447f0906d01223e2a6a9c39b0ab1126632f84988b9333e42e44d4f9c9a197472843a78a9e0e9a6a3cecd1b220ecc7614cef8c96191c1a3497ba66225ea598c635166130d62ca870295a319cc33c8702947700840a24a399e6a28de32e8f30946b33142044a33965632bc40e8cba945326cc84d4a279452055c5134a3187e6447a517d3bd02311a063e886808123197c28f8090945b0df41bf903a945742fc4af4a299b1e054c6f74a27829e3af2512cddf2aca4002511c7130dad28860ec81d50369287e37d86f50d0128760d681a703bd2866148802a942f05140ef4a15a0120b2475846398fa218e2509c6cd1379284600989f6941f0b047924a0d81f600aa36ac5450da9282e86692f2941302b40154a0784b6166a4f8c9f1263526be17889ae940b0a8414d4a038a261152500d60508e127fe0bf899e93fb11742308afc93f70d2c13749f9859240fa4fbc9b3053527d62328d24893f1a7c24f435186a2097a4f9d0d513e347b489149ef896a129c5dc417d82fa05e401549ed81520f524f5c8850cdd1a8e1e386a32c460ffa46ac28b11a927a637b84f08d5f1c1c37586af0ccd279e02f805b03bd279608385f92709278e28f90aa93c34b7409d842693bf0ad4a09476588da1c3ca5887650e85277605381de93b7190ca6649d98d220d8494549d783de46ba4eac1df10fa268a4e9c6410d0d24061dd845889bf137c48049d189be499249dc4df1275153e26f854e85f7137c17d49cf89be57aa3a2c4df0e89202e26f880a939b137ca5949cb89be59924e4c4df2bc9271e26f942c938b137cab449c389be546a4e0c4df2bcd26f626f95e09377137cae549b989be57da4dbc4df288126ce26f9238935b137c957410189be04024d5c4df24cd26a626f91688dbf137c36f49a789be44ca31cc4df0c71269626f90c89347137c860485d89be2172381c4df0e05077e26f81de9343137caf39466933f1f44341499d89be068c860499b8a1217c48fd831693330eb4045479782d21e5a4cbc5010aed265601993009327152c2bb49918bc24ce24c6d123086d261e919856e92e725cc10d4971876225c24bfc3af12e125ee5288a4d08be29524bbc00f24fd25ce007910e92e310f44b29235261104a601e812892df342c4a58b4e85ef0ce417b496d8cf615f24b2c43d21d12586891843092b7149c159957e92a70084213494f8ac6159c5c0494b88c211ac67f4949802650324a3c84521464aaa4a2c1252c7924e609992ee8fff07ac195945c8907310c3018c4087df013449c43e182d20f0c1f087ff100e20b41f786ed0905250612182411c1923a60b484d30192432c12848d5865e2354a5183130dea23a23dfc71b11d21efa49ec011223524ee01d9264927310f40a880ed08e6208c3908813266904562f185230d6e1614306887b0f3a1ed408a4499a616091c24c4937a7560a7a462c8c5027a1152497c52b0cf6502a496c4b1095632ca491c5bd10c5248638485a925f1247e3208682923b150c1c7491b82d2247248ac7110bad243e95b81dd12170f541ff4909818e2322483c4b31375240e20e845492030184a1848ff8ae615c41a34771816e1dc247dc1810d4e53fa47bc4b1227923ae38b93c091cf4c9c1ea85950db5238e14e82a491c3137c8bb47d38fa61f1ca4848df83de1c5cb2848db81aa00aa46bc8cb0fc9234e05e80bb0a25233e0b481e72cb123260f691c0918b114c946864505350e3e9a7838e918714342a6854b00ca00aa1c2c4ab0b760e1245fc7090b524a5245dc4bb09e2074c95148638962218a45bc1e900ea473c568461180624dba2a7c54f2b990ede38781eb00f20eda00bc0170c2122ce00b954a81cf005c073417f802e05fa458c0172c6522be00b96088bcf005c2f34887802e58aa34fc0170d3d0f3600b83cc910b005cb0d417b802e05ea3c1c0170f0521f600b924c8fab005cae947d1802e577a3e6c01724091ebe00b95f88f57005ca12476b802e50d238fc01725991b7e00b86de8c73005c89a45ad802e22ba2a2c0172225146600b909e8a27005c850402b802e00aa1a3c0170a310d0e25585bb0b52))) (q (q (ReplayFast.packedGroup 6 0x35e66bd8d79048e08ec71f49ef93de40524feceff13fa11ac2328c3091eb114c47a8454a77b45cc0e891668b1f1c0c2a7864e862333bc188437b8b1e1c6c1bc919306f6272a5a6cb4b0aca2d329d4c52b0aed394647f8e358b26165c4d24d7b9ca235ec11f8e34a73f03fc14f53958306137a9a1c07303d24d0a906c3231669395669b84671a49183e11b8f6a8c13183c279860891bb038490688dc9bcf049c6f34d4f9a9e39529c4c4a725b6232441f81c5105a471a608c2411c2907060e08862863f3044582831f15f530461958c109b7f2a8c601846d15f124466df8910a70f3ddc78c537393ce47e29b8d1f90036590a909c7d7045608bc11681412bdd3c362de9212922324446d5473b8e763c7415d8f48942b2854786501f9e224004162901ea6df03fc14e536da75643f29a7d2eb0376589a957c44106524aba89cc30b2b6647ec38185071e2a1a74363924499db0d741b18cec9caf56bcad64e279c4e40cc75d81911cad3fbe4e5829f0a02553a7eec437090a10e27d8c4cf08713eb607580ed1fdd220e28a88830a4244e272fd02d1d8a3eb472f934f1fb9220e4418e4107b23ec29a8d0311fc23ebc7318ec9269f024c3d1534d9e563b8477d8f2712fe3cc2158c2b11f994d2e7c58f2d047241b289cd139264d4c8e99183a885270a4c0c141ab807a06ac0d289d0a67319fc4e088fea66f08e47c85335858a0aac7f453339e6a0abc77d51b583d646d489e53319dde032c7944f219fc2418c82c80cb1f5d399675f8f209c4f4cc473281931c4d4cc60ca818f1d954c9e91d8214a64745142a753178d9a1b1c6da52c1847212028bbc1d722ed46c621c92c1086d374637f8dd09e2b13f48d84bf995463c545518bf9064a2be2986c29d2a16271a981c32119b9354e6a98544a6030b5429a527f84020c244ea527d8e3259227e4d27f02fd3c56196927c9d6f3adc78a82b11f914bd637f866ea5e7389c76783db1d894bb654f8a4308c22a6a96fccbb1656118465749878a42261a94ac74525294b5661a83cea5a710dc21c9661090a4f12968d52d01ff040c07f81dea59b2a8c9668bfd0aca3292966c5692a194b062448426a57730d41ea52af86362ce2608c441063a3042954d0ef10ee4afa950c1130da61cba94cc439098e47248e0499b9336109a2c8c5910b2a269c8ef4f998e2e3e6294ac61b2c5d4a46a8589bc986b164461a528b8e5e58ba119c9b90465485e07d9216a50b108c21b527f8b2e164c568527d86462c7a8c9c6430e89272627e934a8cf319e48c945d98bb2272284ad0951c9538e671c90149ecf1324aae46818b621a0271cc3af201538ce719800b1ecd0a367c8828d1c7149ee9249668a4ef3e1c7c683d91c7149d61f99337289d499e38c867ea4cb1c4c36c443f877610fa769d0150cba4062041c083116539d673a818f1da5498e386925aa4bb0d2c929d351053d493649e866ea4972d8c1908cd6a493141c27f8578a48700d4717523b806e00e4713523982ea415a91ac6fb0dea19fa919c3ff244f4e4cb13933aa41318d4098949ea40f1bfc37e85fb0f55265e2848996a40b3b8c4d3520399160d84633494f929e2f7c2b48b7ea3eb2dfc6238c3f033630628f9c18f23db1e1c3ee8364a3ab077470651cf99de1f328e4c50f2cc545f6009917ca38310e421b84bb084d2c9e5938aa29d7f3afc16182ab1d5d3afe7ea82b11d7d468677d8e89055a3c6a8ced3d30ea9466e7948f2f07b238ba8c9c6730e8a05fa8bfc43705da041c49b8426a2ef074c0d8493988c224e2467c4a9119d0456157811489f30ebc27c4783802a1e0a4cdc5f9133522fe25588bea2d317bc49b41378a1e04da8abc04527d90a4e35082929a6b1c3469a50eb83ce43aa351c5c50d453dee2f7940e8f7f0cc43df492f85aa24ba349c5f71ef5073e09e869280c301840e7514f802a0d1a8a3c5550e05067e236819e8eef078c3bb40978e12025a012c371004944d638692d0a2671634b30511f86de4d3227cc51f09f1446e38691d48ad711042b5473d8e7a4a324ddc70d2cb91b1638386c48c9b1934a4745898b1226ea38fd4fd0e3d444e16182c51d7144469d5912284b7096ca775107a63610da878c4370872130c213477383c61dca7bad4771ee93c1616282af1e092bfe57f8201061d43362678489086d432e250842b093d1f36a7e87cca19325dc21b50c19382115a85cc4810cde115c1ce948885270a4c1aa50ab8bc60b2a508ca11043501466068c43180631040288c16a14350bc75e8f1d05623f4284fc7070c06199a843caef08ca2f3a83fc69f0bf5123e24784cea0fb144c22b5057814e097a080c43302025032771cee30871121e2438436803f1c2c00f84e889bb1374381419b86c2066a825c0a907a141264f3910ea08b0f4c21c503b89624f227f6c22f1b393e6634d87029e8b1bf436d48c7ab32231c7cc82371e8936ee6dd824104763b7a6ddcda5046a36ea7c0cf811e1a3b7c11e8f209f033fb412182351f0140768948de09bc73c4480e82451bc536fe12082351b7d409e470822c9a0b40d46f6823f1ef127be7b6823f1bc122e645c89ef178212a468250059856309425a8b749fdb3dac11c90049fbf075c05685189f0712942598b7a9ed312c47b44f7b869e040c14f417986b205e44fb83549eeb146401581df02060c5a51dca3b03bd) (ReplayFast.packedGroup 6 0x224c8be893d094612ec21784292542044c4e491c927ee0eec20082a1065e0b54847874522f2060c32789d1087600b45d1841917062dfc5bd834316ed10669a695812b52558c08c8755102610649cc897e883313cc290841920c92e8e72b897f1cc638dc05b8ba29d2f0dc49534e6394fa0d845364e5f8ce633143a281129c6f02dc0704e27972e2a5c6538ca5193f15fc627499b8e12031c92746478b764492138ca6924b62f8a107c29304ca09ac136808b06e60dd48be90f5112647241dd820f2c524a3409491c0841f224c4e491fb127a331425d95890776517c8e490f522fa005432382a1066609c401e82d3135610ac5018183066e423c2d9851b13364d34107897f0f021e1c3ce90af0fba0d941b38a3927da522c05b857f294928e682c8faf1e02398a4cdd34b269a25fcac095ab006e26647f2905d1f66032c8324999847219744938f60926f3cf47788f3901963c0a138c2a121ea0eb42709299086e0bb421d827d26360cdc49b82711e5a3c6c79a8e891e6238bc32e818f170109c649b923b041a1e244148271206240e49ce903484e348ec10687870fba1e2441487810e420d944cc847308e209c4733865d1cd509c60f180b7031e06245358a671d3e350474b8271223d26666c190e9209924de49b934b1e3624dc4cc8a3908e1266641587e11cae0d9249bd5811cae56b4ad591ed2c2d191e87a8335025257648e04293926e0a4c197801504d609b48be893d06e60dd41989139133200f40949197085e14648b2805307d64b747ba86ff0c8e22cc6e549998a5e005420492a1229216bc30a87ab262d24de149832f002a022c8be893d06e60eec9468937007a04a44d58519035605dc4cd8430926f0a4c04583bb251a0cc449e917d065e0994135826d226610dc21c8999060624da4ccc07f067a327c796493786ea09941368307026e43543a289d72756109c26785b10e79220e85e93968527266414945158c2a1b1c2a788b2852709ac878833325660a84132826d01160dcc1ba83bb25f6102414982d505c214bc31386172c5e272498c954f0b021d1484783ff0c9e07640ee845512064ad4214919b0a2a397c93b88830472518c7138b7b16fa523c5bf429388124bec04583bb06e609ac8788333256624f48be82a104ca09b42ce8937024a0b4c8cb89ab00aa014c71b8293094610ac96083ff0b6a4d344bf949109023c82a48d5ab26965604b0b8b3d12f61e1c05b87dd06d61acc2ea887510d6211c88e91bf16b2396cae88ba8a5831634a10429388620a4c24992c1233538de22c89031c6d4b06149849312ae145496092769c6f1bec71b42938526109a49bc01504ca09ac13682ed086e10e409b931b22fe3c4c49b84cf1166459c0eb918ea91f1cc45b95427980a300c5348be3120e2dba2c4c5892cd143c6045833522fa24f41b9837507760ef48788129232e26ac02981771fea1024ac494d107fd4d369a68f2c92ff40c47bc902b206a3f344bf902ea1e30cd41ba83731fea43c25d7cbdd06be2eba878c08b077a0eec97d8651127a45f4033801504d620cc21c91331e9a576433f94d10106128c204863d07fe46c487880c113a200b47c592ed25be232462b8cbf22d715fc5cf4f8ba0da3e2c4248f2c9feb19cc94a4f4d886e06ec03f4f4998ba2a946618cbf22d63262782cf051e9a0aac7fa48a5a84e3d2415788a49e933fcc1558f48a84f40fc7e882b31e39327665f8b9f06c232729a8c6fb0dfe13724f6c58d13d9327e9a88faf0b0e41625acccd71912509c87f4b519742330c1b08c9e80fb2cd45a88b65167e01f45ac539595ae02dc5ed45958b2a4432991ce0507ba35fa7ecc241048e3d2a752ce0720aa0ecc83c44a18d3e128273ec4c12725006e991801900364e52160c6610cc639f2154cfd905820aa47524fd99d820a9c7ec537d8a8a1b5a4eec0a313b90e9607d89c687470e8c1d2850726f952267318d7f076a399aa40c01b01ae03fa18ecc0d18060c74580519f87ee077a0fac07503da467c0fa5029a94e40a435c90228d530d34354547b9c3e08f46e343a182820e827efc1dd1fbe085cad04ec39d864d22716c09b1c59518e5358a7d14f628fc53b870703d6518a0cdca7714b229f40cd8a6ca8f30b1480c5467835e47baa31c2f528c50e8606a83a0a8c7007453454558962007aa23c1dd1fbd510e5c0832516e151060cd8bf6a87f4a3c9d58ab09d470abc1638ea2a81f503c80b54398df61562a1ac11f0346137c015543383ca2942957c1ed03ce28f218fc31f255e2fe2a18cb5716ca117c5b54a19a2f628641aa4291a2f60d5414883590056075c0ec8064a85b00649f5542ba02a37841228f0ea8534d6ca8054258c2a188c1a3541f898e046aa09c0bd01761f32a07d01307ae40329f8c9c3017d4f2680b901307ba392a860c893279122167068347110a43029f6ca7b147e119c53950dd980630245b790dd17f54d26173934905dd0c7e18f8bf8a7bb010c8c553dba10e2eea9ebc25d00554f4e13482ee9b0f02dc6c353cd883a112c96a53c9897645129e2c4372382530c4d046a98b2e1aa29e0c8e1209147fe07f829aa03f131c36e4effa2ba3bfa39dc73b203d37e61da8df89dff163c1df42fb84060bea776c39d00c938fe11a8dbc9bc747fc8754d7b936e0d1a488c9112ae133be67783149823378c77682431821)) (q (ReplayFast.packedGroup 6 0x255e6888363177d22961628849848a08e46e3458f899210041df858f12ee10ac86983aa8ed3197420c46cba5663fdc15782931db608fc78346738106162417e86cb0ed219cc38c92948ed30bf436587190ca2083c132826b04da48d4a68867f2bb226e431e876922fe0b4c45247698d9648d417e871929a226e41328179139e1944107826b04da2292365c08327ee020c107826b23921b2c94f82d505c240d48188f1b12ae37b47e687691d751b2e13586cb054240d413680831392083c197822d20623c6c9bc8f79109240e24abc2451bd91b2e17e8083041e09ac136837521ea1b2c55190352072197481846cba39227244b28df312ae3c6c17886ca92cb08b4181910f12ee01fa365d379209a1b2a4abcf4d213643a217ed04f05f9236e843846b08ba2baa17ec2fd08151256117822b0aa2016c1ff42fd85fa0ccc24a48a59e364de445244958106162417e833106ea0dcc4ab8083041e0994135826d077e194400a8319239210247fa83fb072a0e6442e91ff028a077c8d8810b11b62754016911f284e12547c588f125da02dc5d28b9b20762b924abc2fd06622476115916d234d236e091811f10fa2822452cf1b2072249c7e64027824a009a419c44b07fd0bf617e840a8fcf25dc1d447c596d612d457945f58b7a214a17ec08327ee0bf22f8c4b515bd009e0138f128b1f01fc18191ec892b32fc54f8cbb22d6315a247cd350e161c4469c444b81a6236a17ec083041e0994135859d077e0dcc225848f0b16125408991c908120fec1f9839510ba0bf477184810b1e0a841698f208b1f0cd45d1858f11491256225820f077e09b42048a3507e612044ab448f88960dd410783bf010609ac2ce8587239210241cc83951dfe0cbc183929f090222945d1444b841e0efc117837506e6020c13588c70896472420483fb07320e5424a858b2c5e217477185f1065e049424789cc8be30cd419e92a70b1f0c141a74495a392231c1df85871dfe0cbc183929f0f89112e10783bf06ea020c22584950b1658ba24ac5870dfe17a46e5832f146a163a225c26b041e0efc11788c706e6099413684310872112c2fa80fd002a102451a83fb07e60e64213849503be05147ef833d060a4a9a225c375041e09ac2a785870be2112c327832f060e1f16953833c8b0f1d14ac9870281074894041840a841b4c1c30441f79ef208dc6f64083841a0054389861b1066020c45988cb075a16bc2d8820f04ca09ac1dc94e7066610241f385db0ab61f9426680150fa2186c3e28373066218e41fe83f510ba2664a138f4d085617ec14b833703ee161c1628f271e523cac7708eef22961e9c79687f112c9161e7c990611f6e41543f393ce83ef28b478d9039205a3de47d48ded205607dc293804b0b0e24724ccc5b50946266470592ed25be4ecc62b8b29173e32540f18fce933321747a6842b0bf60a5c19b89991c163bc41628f271e523cac7708eef12ca1f9e3f3914a93333de46f682371e351f16198916c8d9708443c090351ef254c46f6420d841a1b4c662820d0d9a1b1c00a85af284a083c4db8eeb0815083691287c50da21b2c20491330f8a1b44266820d041e0054132826b04da102c1df8eeb07f20fcc11788b31c5610ac4d9911f1546509c7908999146f28dc778511f9f1a4ccc78d47c5841a10c42e1843901fa1f1488f89970afa10247cc84272b6e0cd27c6d33521d11f1637c87c4841b3e34106904f875a102a7c6c4c70e2a224ca6384312aaa43c40e981210d361a5c213918f2bde0e7c203420d841a1b4436584c10d56083c132826b04da44cc204840b05420efc1ca8373065e08bc1fc83fb07e6163c4d089b31e4212044bd8df311e202dc1b587e1110226647788f310cba1822106c2a10b621aac107826504d609b42e184392aba0b4c88f910b226253dc2a5840907ce3e641068f6f1de245e47c68f271dc23bbc9e787f10fc23c6c19c83669f1b4de42938215260e256a106cf2f1f1a413c7009379046e58fc106511f841e102c38b911ea223444486a53ed802a06e484b8f0b02464b7411489d4a73b4e745be51eda3da37ca7b7cf831edd4e7653b8c3f17e2498c62045c38dee170a731ce6314b14e5eac691d69ec70e7c7b153518b7a16ec5f5534d9c0608dc7c7531791c222ca964cea5296a375c9bc8926a5833a9416294b4a56737cc7fb8418a33f50848cf52a7a1d23bc41579178a5333c1c76d823f1b4149de16182c51da147b677882c72b5145e66eb8f61046e3bea8a4cdbd0472380a7c4ca6f184e2dd4614926317d126667789379209a26641418f8899972eac66e8361199501961dc80649f2b08dc6e64e099c1208dc7ca513f93924c642505139816e253a424c65d10913c86790903094130e641fd83f3141110462088f8e9f133d847bc8f892b1e3d62899c9b72261447e77590f1802a16c42a286d8a1d33c6c7e682b3207117de2fb928e869f077c1a7936ea17b146418b504d8a4e148483c4d538dfa354a7fbc2ab058a37741228ff69eeb4b246234f3d8dee4d4279cc56522013c164968cbe9e07159489a4ef19e6a381c11b8f929dd70efc72fc39708110b3678282cc8d2708b46db869311c12e8e6028c0314d22f8c4bfc5bd227d10666d98f51047e3baa149cdb3055e3682107c20f0bfa0a4c033826504d609b42ce808b06e60dd466290f51cbe) (q (ReplayFast.packedGroup 6 0x5624218843f25ea448a2c3d3ab120612040cd445b802a0e641ca8481033645ec6f3419ba73a066c8fa897f156905e68b981d304ca4ef42d8826b05de05e437d8ec3062a37c48cc828f845e0efa0bcd17303aa074c0e881e104ca4ef438b826b04da27e400a817911664d2432588e1062905e636c82e71366542c2da8509051e08b42fc85f3094644cc177859d0b0e0fd422d80ad024e05e403389d51232282459e897b2c9a474c66b8b3508ce334a4eac015273a42e44ea4b4788122b2e1dc83fe946712cc5a342bf857a0adc15f8ec093f3006c8a149e19da64042154c2a92a45201637b955687570efc20083aa8ea3409480d865d2041173e38685ce8bb317646a994af09b9110e40288030ea221d407185d527290cf6551833d13c21c3c56580b910863c0c40f8a33195e2caca5f844300e6483a4b1c481174627e44b194ed1d153c06a6592ae93ab13944ea884110020f9405b8a391e1a2dfa670c4b719c11b2e3658df29dff0e6c2294ee18b7616f45884edb82e602b24fccebd13f23c7276bc4a509662e7246dc8db27b62edc2308ae8906720cc2044eada51e4f7a752d3850a124e3272dc7f307fd389e8268f350a3e3cc2711c0372679372e75d82c9207105ee0bd84a0915f00549ad88ae8a2b1b3428a4dbd88622f042134d8f9d76351e0a88dec99eb05446d34ced835250d2674c33d1e4133862568d2c9413396c6708a091635067e19e8aeb033e2b9a670ce5b2a8a551a64dce6d06ad234655189e10e1e13ac42191351112234464b49c58d8e1b344e24bc1aa8610e25d8c1d907fd2ebe37691d2959729a45508f0315952eb651b903f1dae0ab47f94acb94ba2b2c54f478383de1e0a575cced17c20d7c5d94ae7975e0d746744acb83ce13aa17ac1eb05e92ad65f3939d28822db251cc0b716d9251e4a384e2946f28dc16382b51fa128de75682af1d7928b6261894c93ab275453d45d58e1a175250cc0110435282622f846d162527865518c57173e32ec9318a9e93ab1c3c51f82f514d5273e387866892cb3e6426085c2926f10e407ec43101fa4552493cea726123b1a452c9371e392236284912313c11f9e8e489c90a5e5864aa783fe8f4b02ec05e802a81f30104a8093e501f20d4a3b4cb1700e62fc233cc4cd037103de9d6915501ee0c5a2c4d13f099d0bf60ec81d50361089e1fd83be841f06ec21b41798b0e0efa041d3ab26ee0f5200dc265041e020c17e8589044e09ac13694892a520dd466290f500360ccc197867905aa0b84b178429008e423c0bc84d90ce519e604182fd198a272400d832f045a0ccc150820f04ca162411383ad080e12ec1ba90f52a5209b4a44801504d619e41699217008e388c4c68fef08960e8419b8a190056363c3d2851b07e652d46a391f3042919e64e4822d2a5200541768127085605e4339918909b20d549bb86fb20fa02dc53d8acb08ca231a339caf3170229945ef8be1172207a43848cc089b302dc56f8361156905e64e4822d2a5200540bc835526ee1bec83e84d9118e41b44a78563016e29e226cc673016e1da20bcc17908de231c731913920d905e60bc8a3d15ce2bc457195d115c105e605b8a4706c2295a00dc08305fa33144e484bb06ea43d41b98265041e162411383ad002a09ac13684d90ca219e419895d9246a53440bc89cf003652d48ad8ea525924de449383b11fb51366107808305fa162411383ad080e47244e4837521ea54a4136948904d64a7c19a84d915464b34836846f15ca02dc52144d986ea0dcc4b284d88ed311bc2318aea8ce711bc2318a4c89b34b041fd83f909b20d3e1828307069e43dc0ef44d9875a01fc04487e6882322944ea43a998562af45a78cf52686343a138cc9b04e22eb45e0427186c60d74670422785fa089c38c8ff505fa089c3398083041e099413583330e3219fc321863d29a248d4aec92e302f2273c1b98cc50976447c64d8401077e4f144bb8424844f09ac136820f044e099404182fd0ce64a2c17082d51ece14bc2fe859d06322724b17954f0b16423c66284a309da12ec1978703045a18b413883a91cc613645fa427184e210043b48e6308222f9c5b98c190afe30723b4c58f2b5e2ec45c78bc929c22f4a2c7c70d0aca223433342719f1256bc52f8b89177a57445d342278106272417e859d04ca083c339822704da3d9c66284bb04d60cbc116827107523e22138c9c9045a128c20091d7075209c45fa8a7b09b33124622857f170109c620882711e624de4826821120ba3ecc73387810f3a3c02208c41106c2304c6178c47187a18d426c441196f62db4a708b7687530ea49a68f30875355ec141c245047236f2138ca0926f2413410887810f3a28e432e8fb71cd63c048304227844e2a8c17e859d198a13241418c0516de1c341384283841e020c17e89c9044e33141d48aa304d6231c51b95ab0822197414143a98992443c8d38e26844f020c8e489c90ce60bf4107826b04da331426483a90b1e1da41138f31058a41e2113c22714133cb432e8f348ed331241b18b80844f4de416282c327c63e347038ed11f261e0484d853f009642bc113458f899225921d4c2fd010619cc66284c91392083c135833512ca231c2c789570ed2275420c860307520b1c74643a992ee10ac86983a91e7e3cdc21e8cfe93ab0b144ccce1f046e3e823b4c8a50ed1) (ReplayFast.packedGroup 6 0x3aea670c70b09d52cc63198b30997f07a474b449389260f4265cc6d728724df2658cfb5012639a2657c12523dd2f8608a8dcc86b738141ad8dfa97af38146fd83db1afd1086010842120f9231694688c49757031c4a3495392a60f52569ce95056a3d7a566c2af058e3a4a54dc09b01ad28ee6588461197d116e22d8aa2916322c478249e189a2135426b8d14925b3b5c5cf46bd8e0e1af238fc2290e3d22c649684a51971108e7b484231705042621481088e6f32bc5eb8bdd09562f4236fcaef25722bca31cc22d0aa245148a345d9a4062e322d7c25f20ae028c51d433d867a2b342558ad88b3b133c21a4589a5262f842598d3688b72a7c22f8a9a887f1c0c2ac869e884712cc62143e3823e1b7a1bdc4cf084641fa19ec4b1094a2b4a0bdc0731651005e00d801682f3130caae4017802e0cf40bc86271392185c135826d04ca0dec1f182e50a5e4c644e4962f22860054204817b0866041c21f829f22d248a421381d9072a1f9a21fc9c922861f5c45a88b103a2075c0ec83790fce1bdc117831482f710a426786a307760e64023817a87c7189c9fb852f2a9e4c648a182a1002a049c09082db085a10bc204844b087e1f9c2c38a3509023c821bdc12505fa45dc4eb941b03de0b9407f86f7053e0c544f0910e867b005400b94190ae615c43108e13067a09ac177812115520b9c1bd85b2867b16bc31c42999fb2386c1218dac83371f44343857113fd005e0cd852f04d609b4132859d002a005c950928b0b5e1b1c3669173225a450c89981e103a60f8c22d8ce10c2a33bc18f8299067a553475b942f12f6282459e84810aca3b747b8964d12c22eaa1f1c015237614541df4017833614bc135826d002a1c6c8a1877f06f207440ea83e30b5e1b1c00b87d1136e1cda1f1c52f002a2724b1791c92a9e4c642c59193134a08b41f18589116210fc6ce909523363dbc15b90328b1314bc214858887c72724116852f2632553c1f19426833700540cd871b0bb216bc2d8899e8bb3066c38d837903aa450c8e486850ae64c642ec4ce18c2a1b1c366931699a70adca3c46d188864f7c15246818b5e1b4434048afa64a22ba657c4b319c11a863508356995b42fca1f4bf9814e49725d1c3bb24e92bfe38891cc956b016c1154a158c923bfa507c5c71ec5123e270848e941b1c644e94205840a283245ec7111179233619288cc93f31a7c86541c78a02071a1c7c37d071d26760e8899c91d3079447449ed88ce4af2473c0a111cd0bde15582f6916314bc45845e7802a179a2e4c3190b91278688591a6883f107c7ab49d588864f94152497f888651ac1524963a8862b824b0c8b3032a064c712487d90fa06da008c01127cd2346091811f0055233e0da817102ee109a459ceb12006064472445f781f651ac2fb82968c9731046068325160117ce38888ce8bb300543b58b4688a311440ef433d867a22ca189c1eb255d0a6614d82990206459a0bcc01b0626066c09281788627569c0cdc01b04d6176455185f30626066c8e489c902f21674132826d2286506c0f786f70dea1be49fb928f27be542411688b31b3a192c0d5894c8c97192c78581b713da10fa459cdbf1745192e76981ab182117ce189819b02f2176413291c91392506c37b86f517f23ab4a8445d982f2066c8e48313054a4f7c132928f0dea506a189c17904da06e426483128887110c2eac2bf0baa283c74345d585760ae47484443942a444c78c82c71d090c4e221852902f209b48bb82fd03364724a0d81ef13ae1bdc9b7807f06262a8c18f89e0888705e4132819b0b66162c947954f263209b417e91c9139216749fb941b03de1bdc82d936f2c8601fc18f822d15463b4c5d183e3887e36720cdc01b225a05e60bc826b04ca27e400d819b2392110c1f185d502724eaca3584cf0fae25822ead3df054a509a1f1c44303364fdc4e4801b02f209ac4bb91bb07c5110e0cd801b02f209ac13289f908861754a1395350549110e0cd93f71392006c0bc826b04ca27e42c3917d23f6110c2ead3ab1f61110e8e4829d00fe2a8c21c84cf07a64334243934b240232b21f1d10f1b39066e00d817904d609944fc859d0e2e16bc2d8917303a2074c8b3819b002a110c22d89630b0e45f41f18aff2c82271a1f1c31f052e0f8a22dd2130bb1110e2bb8df1132e1524706831512c60c7c14c83e380fe0cf20cdc59d13f209ac0bc801b0e2e16c48b981e103a609940e89167033646ec2d780151dd60efc20488b30a8a43c41fc83f308560e546da89b323fa33a20cdc55b0aee37c4a7b8549074a0c54152831f154623448c78cac82f3006c0bc826b04ca27e422186f506f2074c37d859d07c610249ce90f90902066c35384cf17ae41aa221c17904d609944fc845b07c74fdc8e482e705de03ec2ce80150812161c033803d233224f404283bb0896015448c83e30862110c33789030dfe562421f444385ce448c5048b3d12f64eac06385bd26920c5437b837903c203943a7887512424be42ea87111a6d0f8e177858723320eec48c803d010a015400a840905ce03ec22580670946133c9d5890326920c54b2086f7087e0de41e081e114122cf44bd80c70b7a232422183e3016e4e54577832d1da5161e7f683be88b705e49fb826b05ce0bbc07d826513f2167400a840908b60efc01e893d010a112c02a8587099e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc1829167052d1ede16380eb0bc61eda7fbc2d121a93f2e39290d3053536fe076803102a210f48ce81168d2b04944ce41c78a1e071a0b7c69502dd05f600a817c97f3164c2a343ef87620fba426c6ff1f951e7e1dd8ff680b7016c887439f8c920e7a3c7c0d32ba916860f38dbe892702a4249410382062fe223ed41d107e44748a084a528462114438871125f21cc498890ad0b4216f42eb851d111607e429f879f0f1e031c464929d06e2134442388530c6e0f6c416847d070221327a6d55d27d90a4600a8290917b07b445e4ced85423d324a1d37122d91f9e0208cec8a2f250c3f341c78a2e071a43ec01510f9326e00a8c9a9107220c9e74fcd89765522448c1c511213ad67e692b08c2345bc3084e4f8e1a1c2468849619b765692459c9611166393c0c78eb49fff039443b89149ffb187c2b986849ccb39947984ff98a5a03ba7fbc3f3289d221e87d88869feb00ec9164ff3809a4cb4985405fa64a016c02f8a1c9fe318cc8c14fefa286102a7e1c13f061d2d7e2588b5e9ed737c48ef831098273dac5838c13064a31227b5cf6b26062daa7b5c32d06462cea4b8d0011f86377c7b58fff12e23ff27f6c6b712b53f7e99280849fb73f6c895808b002e09bc7eec1a9034624ea7edc42f127a3f6c131923704bd3f6e13182650b3204121a4d0292012400c35a900682df05bc1a444f3876a13d4279824726b11e3611f878d2539271629789c49f2b46ac9824f3b894a12ac62145f782ea17dc1a94e359e763d5217dce3505f60fe42a3445188a21c0a7acc5e1071d3c067ca8f5893673c0476748d7802a235a1a7c9b3069d1d06049803501d6063c1a287409fb30fac221417d82fa459a185c6fb0dee23841854fd394d2300c602942317c53f2e37b830713ed3eee1e191e3222a446a7b8c71b06623fc232bc46f1c2911a6387846900ee4f82119d1530cae08ca7b2cf3d08a53d8e53d8a7708da28fa792d4471ba20c522c5c58b1349021e02b80869c8f09ac7fc82690016391a4cec97700a6003c4ce81a913513c2e2c285831f753ae641990d89d473a8c7e58eb89dcb0fcc1df4ecba3ca4502467c4cd119d3b163ce87d89bbb115c469c01511a645da467c11b1067132c3eac01708151ebe6ce8f648a5351d423694fa884319bc2108f2489b714a41368529017a005426590d90a561ebc0d78f450c36477c2bb854b023e10b426d90fd10651ebe86c84cb119e00543388713081610243ea87af0e05233e29490d90a5600548ef899729ee15dc4de85490a9602f400a80bb0cde07bc46784329af71bdc9c545c3802a3d8a294c5c30a5214ac86c45c3899a35ec30d90d90b86006c9744d7b899a557484b8f0b0aee37c44cb8549225a0cd40f783168a0b005c28249bd8d9e1b244de8d7a9b9749dc6e548c3823e112a0b8c1d902e2230a3edc36b00721f6c10a4ddb9d9e3b2c1eb8ec49bab376c6ea86b71bb93b7e7c28edf05663d7a659cf711dca32ca7e8c5bb0b7a31d20c5c18b0cc619847a8434f869e47fa27ec50109fa4fe24c8c38113213f3e1dd840a862f26b418b4eab83ae07bc755893b03613aae0eb81ef135526e64dc8eaa8a3f0f0c8f1446582663f3c385846d03d613ac421881f297e22243b0881d0c661194a2893cb12725054962806f0a3e4d4c07695d69f9f11b4039832d29b93f3642281c923c128be2f180eb145d11960998465253522de06385bd116d3ec638485a9257d3e6e19887d69f1b1c448ec911a9f17049419a4f899f121c44a434f89987e1c346204f69835e50a27b3c3b927413d8e3ea8a229eaf161412b41db8c4e076a7a5cf4b20d53d1637c8f449e97538c8374f3fa14a03825d8c54b077259ba45dc4bb083a22ec27886fb29910ad615a944c81af014c06b408381062ec41a9439f873e1162185c30b04590bd638782f49e6f079405b81988dc708fc3714f21905e21b278ecbd7048a209278cc5671a713af600a88d08cd716f43354e759d7a4b2c73a4ebd9d7a39640c8903c9e2f0f5c82c4dcb9b963c6a789cdaf02a23a32786d1a30dad3c1e2d492de9e0b10e421b885d098628742898426862f4dbc18b46a993661aa43814cb99972257a781cfdd27253c060c78e6899732f5c0a892f290173bfc65c45058afa492428285292aea49ec3e8880a994f329c2d48ca49dff1be437e86d69dd70b1c9794de58dd6199a5dfcd7d1c75253e12182411c051a061ff84978152125c87b43518da61a02053c0a721ee165c1a8450d929e2dd45df85651779141628685050af108069c190d08123400c7e98f7f2086024482040638402018c01542998532379224bc49707a93a2e07f8e8a9dbb0ad48234ed79d9e0b1c83d429385260aac1628ddc85630ac478d4e8ba3fe542c4fb4d09984a3a2c6844e65846a3e3a1c8cebf07223992769c48d2095232e4658a229d873adc28882c510493b0637b86fb2786301a75bcf17206d3ac67338eada0ee0f748394e958cf64812659ccb31ee13a4e3319082925b3b5c4964e918b0a0bda745c5690aca341a743cc270b5230aa742c0eb215532ce7a582351f3524b649684ad19651ab62e586ac954f18d45534e49987e16a46214e2594f216a453e45f18be22b5a6fdcf0129962c026dfc1e3286536d60d591ba834b10944bb81a509bd36b697982c70a21345687983072c4d33a681c8fcd056a) (ReplayFast.packedGroup 6 0xcdc94e87950f221fbc856914b20be32b41f383f3271e414a03dc00127ba01ec20182dd0372088413080b0844341d481b907b0dba3b5c35c8ba4816300047da93dd08060b740dc90371cd2476c702822100f6462c016800f23f202c47c88fe7009603ac1568b6f125629741a280730eaa044216ec20904c2000420190371dae41ec9ee8e69044201ec8c5802d0026003c29691db1f6a32c47e08fb503f640dc76b8e051d4a3e4402582df21aa0b74352906f251e054457242df856a419a16ed0d5037617e4a7793ab060a383421342b5870203b49b140b18002462c00980b107d6594c497422188063b3a104c52d000207fc33d91b30e02477c4de40b1925e1b3c3648e5c80f700049ee8403136640da000c2a105be40a4135820901d621fc000807b05ba02c40c78361056a1eec3ad88a304d238620b7c269136502c6058807b205221fc018820904d615ec829906f02a24e9c110816f1cd115ee134887f009a0df405890290062082407581fd04d60a849b1826119610b76058807b000240a4104826b05ba0a8413489b304c241847da40b184d20a848148209016201ea1bfc36f0c6a4f52165c6b720c10886000820904d60ce41338fb4840302bc85a416fa05200040c7807b10fe00c410480eb03fa09ac1508e7f1c8e04647da82f10eb24c84399905f1f220dfc04a804b0e4d02c6291887f0062000435b900302a2417408a82611c8501ee16f80b100f600041049029054209841348fbd207e39ea058d02910fe054403d80010062082416f82a104d203ac735818f02221d543ce931320ad01ee13582df20f5000616f903910fe000403d902b076240c203dc001075a0a8481482cb041221fc1358e79006254a4818854b02a22f842bd4001854240a4104887f04d639e4018860b206a14b4000854b206205445f09360800301ec1e08001054240a4104887f216209ac73c8d75006203ac0fe902b06fa01348188a2f26c6054435a8093274e40cc0b78fa905a2080203dd0b11dfa35d2000c2a12052082443f90b104d639e401880eb03fa35fc305903517c2479c3da89df0002228c81840018a5a00c43ab87590e720004058902d1be2152c8158f1f06fa1c9a000c2f1000201ec11080492bc63de2305c2a12052082443f860b20610806100902e9aff40a443f8151206135d6135903697c303ac3288f95022d117e22f95c090ff21fc1658dec90ff41cc10482cb05be21fc5f08d8890ff41cc16582df05ba21fc703904d04ce35d243fc2cb05be381c83982cb04d640a41338d7f10fe41946fe5073859609ac702506585a22f5a830c33920c1413635b852304120b2c13590290542413282ec035031e28ba6c4d02904120a841348d89207e4172168c48527250826168826b04123f9a782c1ad0142121498e86050a1e3c12104c2d104d20822830d367056941761308dd2a0b70ce404c8f568c1703ac305505784c23eda826ca2f0062381408a82611b993dd619c8fbe9cb33dd4615420181da0802723c5e3237138667238e589bdf37bc70c86b71c2d219e4338608a08707bc0d85041ac8a2b8a73cc523206d391e73d86b71cf10d969b483649c83123c27442cb84d2098472090b104d6390481b82d104d6391c72090411f52178c81480eb0a46024c2c29029006a0b2a820c00b1fad3906723902905a20a848208e41022a0822720ce410d6e148c01a818f145e002a820c26b1f6a391c135902905a20a8485a8fc19fce39fe0c7803501d6178c19c91370231391e168826b20520b7c1508e4701d640e48208fc11cfe0ce401a818f02321d543ce87b50836457a820cfb71cd640fe0758035031e4c4c93881188f6f04543db905e859740f48c2902b05963de281ec03f245940eeaf48a5ea05309ac81482dd1d9d40a681d902905be0b747688261022a3a7a81dc2dd05a23a9a816c52d0aed40a616e8ebaa04b0c246db50218c36232a804c5bd18a13a46a3a8843111211b4387922f0c6a59548ac48a990d61f0e88e87c31151379680c823d1f252436386890c859f0b3c08581b08dc31b846f24745868e15143a286da9acb0c0c7bd48658a4a587a3c2c5251d21196600993848bbf41741ed8e670bbb40940168f3120ba0104766903b201241e481a906d0a4a08543c288650b0657ec35b878710b2359c6b288970c12177c2ee865904c642ec8108fb2a0133cc48049025005a0104766903b0076380c29282150f121d6c81493f502a241b2812d0091e62409483c902d085e3b3481dc2c3206940b6804902d1fbe069c0d689d0a05b409483c9009205a10bc766502d9e62409483c900920da14947018033042a1e243ad815127ea40a6076842920c940968048f31204a3b3416490291c0640b40c2903522761adc3c387dd06d540b68128f31201240a47668e0310f21e043ce80bf011e027c7d98f57066e026c04e87890eb60b242fe820720da10dc45180eb1fca435498d902d03be0dcc177502d860a4f4a814cecd0bfa40a42f085e320ca3f9481694010d123ecc04788790f021e747ab83372636435419793d2a05b041c00a81a7035a26a48c8802aa05321e43c38859112e40d2812d0091e6206bc7ef842b20ca1784701803326be40d2810c5bd2809402682e83d720e5400e07585e3277d3cc682e83db20063cc2762d14b1d8a0d9a801c2691ccd40060eb81d303ba)) (q (ReplayFast.packedGroup 6 0x21e42158d4090c300dcb058865058a355a3f7c3db0565176e26b84d5274512661ed8d5a85671a346b4404d89aa13441d78940805f022c69e400d8d1a35a46b58523075a135c26a800d077a0ee46b08d3b1ab201341c687f10fda1e2c3948827005e135426884712c1611cc3308d5f02a235546a084031a8a0854a04823705420acc6a489e51aa100366b38d6b075a1354268800d1a760eec6ac89411ac100366b58499001a43946a24499875a583a006c02f1ad6148c1d684d709aa1fbc6ac837d263e14f424c804d0fe235543d382610002355c6a5931303f6161404993111aa20e3c00683370bb603a414e47ef9ad60eb46b0865d0fde1354268822f1a92278cb0988608fdf00bc291823f048e35246aa82610002352c0fd858501261fbc1178d588fdf13541be931f0a7a3fcc3f7877901d2176c2f193851aa126ce1dc8d66932b10744f049418cba280498f493f9a9621ceb0a8d5a8d1b09ac1368d3f1aae35ac1368873002e351401b8265127e102c00d82ef0d1a13b427782c50b1a50840d88d4109a613540c78b9b11762e7249fd6170f02204cb05842b1abd21ce1368d6b1ac621cc6ab81951a7d21ce6ab84d309a21ae425c883b0f163514b0b8d3e8d1b352c6ad8d570d1a21ca3fac40501b213b41d3468d8fea585211cc53d09ae135411c804f0422500c1c946599e2e41ba140c2810d1a4a1a23ed45f08fa1d6418c81ef06f21bdc49e893f0f9a0c54a098658927f45f418c8f810efe07bc896831f18261aec65981ab05ca0bbc2f7829f13ae05d449d447d863207bc1bc86f50dee1c143bf9143225a005401f8261251e3f3c49e89d10f9a19bc0b28177182611f41968323148a2cdc59a8b33165e1cc4585447d99ca11f41908aad18c6335466b8371127d11f652a8b6316362d7423e8b66925725045eb824710fd23864d6936e90ff3cc483b483584c648e40d847d9a2b61f641d883af1c051f666fc90508f7701d40f48843108a1d84851816103921c023dac6ef1c750fbe2c185851e163a846e783ef1f711e4634c92448ab3301c2ac87448f1b3d5471a8e648eb31d6411a82431f3d1d667a7823d1dd11b0e7f282391ec11b0600b826e8b974a8c20e95b08407080c72842f99a1230ac6138a6f03da0be460a84b10eb244f217cc6c11a1229bc0f68c2b091e0be405785cb1de633822e5cc291a122104434883f223a211c3488a6f03da309c26886c30f1a454400f835f0b962ff497b86330c6a3084605949b043a222c5f4478d8946129c4a68c228d871a44613865309122fa2360ca6f1852309c6158d09091e13442869005252e20fc42088690eb230541b6869106c21b0c36086530d591d664b48967117a2fa23abc27d0bfa042c17642f998562fa46138d090b520be45374741aa16270239cc2bd1d991c9e986802129011c7e4ee825e8e0307a490a46bf8aaa1c7a359c2ad055e3b42354c93d0d111a960f194b8874b1a941d28bf90d66098c132867b0ca2100c35485db07ea2f5c41285111d862652354c6a50cf63dc484d43a58cfa0b4c4d383a50d3a0b4c07d884d14520e9468a86a88d4b0b4c07d884d06e61a941828375132e477c9ef834d06961c0c0ef83fd0a8d1ace8cb833106e6040c4d446a5932e426a32cc03d22ed182e87a84088a37190495144f783d213da1d1c3f307450da699d8e5a84af146c2fa8e2680070ce415585250d7616141b487d90fba1e743c3825700060852303c2c300724dea2bdc52b02261b4c2bd42ed85da000417445f5800247a22eec017011515ee9fb954f0b150a8e15b82a305723a0a298c6e10d7d13f61959484895b12b441a448986e217d20c5c18b0c0e3c4220dc53f0f190d962ee8f4e80cb0ef40324345a6da09ba16fc5df20ed0ad632f8ed0844318d44e742018b1a044a0b7c1d902ee2682088c6c90d9e2382058c8c5222101b6058816f00da09a44eb406d800202c40368fe721aa088421b406d856a09847da903700020ce44df8bfb206e09847da833902de06140588ecf216a04441008e0500e601b43a0420181623b3c075903704c23ed419c816f030a4ffc83d85e306c9044607590b5012600d408887550f3a1ed420d825682df080415a816e8443000411042b581623b3c81b8001055a3b5c7f38221a80e004c1f5416f844238140009037016205bc17842218402000481b82611f6a02c476781fb27fe00fc76b837304d202148be893d13a242d465889b30092060c01a822109120b7a100c001206e09847da80b11d9e07ec9d5820127fe00fc83d8ed708ee0dcc134808513a242d465889b30092059401a8221173a2e145d28ba1056a128c35991c71e424be2100c0b11d9e098481b807b20ee0004702820113660d145728ae1055a3b5c11f8fe7280e453432c8f90868b02c47678e0502a241ba178cae516de01cc52e40b184c23ed481b807b20ee0004928912b0a620d1405893ad1fce0ce417883550df61bd433f930f20dd0bc65fd8b2123762a540398e0481630d1400092510a6244ac1308fb5206e06140588fe712d60ce417885e30856419c079836485e340dc83a86dd0d723282058c00124a2140402282611f6a01ec83b915709fa426c0ba8f9105e202c21a2c00124a214c4280804504c23ed481b807b20ee0abc7f3915709fa426c7c882f1275a05d4058c0b11c0a0b761b989d08163) (ReplayFast.packedGroup 6 0x434c68e8d13080233da01bc0371a7e02546b181911ace0e040478d6282ab002429583ad0aea19ec33b8671186a27fa047c009075a00540aa852b0b1a023c98c86770b5a1b1c4db4191812a00dc69f81911ad235841da8d3b1ac60eb41d78d59070216341f9879f074610141e785531176044e37a85ca812b34fc00484d709a606446b481ff1ab60254089801b0b0235541e287fb1ac2209c2bd8d670cc6002426a84d1085e11d40a98d4083ff080400441b387e601643fa4191806e06441d68406832300dc69f8d6107b6356c1f98d59075e0ec423d8d66806f064400b8d691a7e00dc0c881ff059206cc16584d309a2130c2668d2d0b5234aa165c1ff03220b2c00a8d3f006e0b240048d63286e43e41cf85e907b2356cb0c8154859710240d9cd3f006e06440ff82c909ae134c20084cb002e35a40d98d170b523462164cd410592100426b84d3071a2f145e480171ad20f742d48d63097a2f2a164c4d709a20b245e380b715810b2600a800909a613441c68bd117b2005c6b483dd093216a46b183f5078e122c5ee86cf0e0613746ab8533270235141618b9e83ff064469f84d509a207fc1648bcf016e2b1a164c4d709aa10045e180b7157d07fe0c884d709a613540ff82c9080212fc68942c989a613542688d1d098a349400b961d1a4107fe01b81ff1ac506ce25f817703e206ca0c8c0371a8234fc00484d709a6135416583c91ac606445da8bb912660f641ee8d5b1ad20f1c29793190d9a1a6c16443c9859634fc1e484d309762ee405b8ab687930b2c01b8d411a7e13445dd838d831e355a165c4d309a20b2c26484c31a010b2e69f84d709a2358c16583c9071a33ca1e4cd63006e34fc26b84d303e206cc0bb8cf1071b0fcc1c0c3d91ab50b2e6b180371a7e002426b84d30596132c0f881b303b205dc678851702a90b2e01b84d309a234040bb81ef036507fe25181b880930b0c8714037801210bc69f8d6300920554004852f006e358c1ec8d5b07e64c645628514809334fc01b804900120eec69d844f136501263c090b70596356c0ff8d63009205561ee8d6880930fcc004852f0fbe4c648eb842d235100de6ac8009006e14ac00687f10f160e046b483c91ab6163498c81130d8e1b3400a89b702aa58649cb83f51425003626b84d5001a0e3469d8049007a439a1c0c38108f7517c69d4381801244ac6a285252812090411b8d551a92153488440378012359c98f87f10f160e046b480371a76113e872912b1a890e066b3931f0fda20e41e483811ab50f2600483d9085e358a1c0c58d001214bc26984d12632044c3558d631aae065425c42c98816101c26583f509ba2eda01bcd670a3a0b246a28037047246646a442cbac2a0f6c6a582651ad10b26895800884cf10b400441ff885e0022083c5e501e64d72047c58d138a59a202fc0d909da1c0a026c4d509a205441d893ef001b135c26a925e8013003469f8d6b0d1a35a40048d6307ae356c35a84d309a2013425c81851182023a026cd6b0d1a35a40068d3f00be20ec3c582690099023e004843880bf0054004800d0d1a35ac26984d11a7e35a46b18d3b0d6a0f5c6ad80a1174622bc6ac818500be12e46a0883710761c843c585db10f235248c28d4480bf134c2688185034606a425c89a9106e42dc40982b32c16039c6af404dac223512004cd6b1ac207fc6a0810700be1a346b4804d001235140218267017e352c6ab808f01420acc3db86b7058e1ff43fd8d510f4e21647ab8609066e19847fb8d548013017c02693251ad635840ff8d410d1a35a426b84d309aa134416488790f021e2485b875b10520acc3448d3b02a2228c2398009076a0ec46b38d591762356c2c183c48567028404f893e83ff10ac083cd6b0d1a35a40268d5f0bc2582c409887b1aae225c1348d4480bf35ac3468d690a46013426981af1a82355c35b82c700be357c23d90d080bf35ac0268d57035e35043468d69058e06140ff8d4b0596354405e80bb002a069c0d68f05020e356c015961500be137c3fb8d491ab21fa42ed41ff858e1adc26b84d304ce351401c90df21ae1e043c487871abe42dc3ad885905a2046444b8d5b00124e42026cd3f001b1fbc6b582b30a46003426984d509a2356c0268d5f07021784b0588150e521fa4227840507e635642ed8d4903fe4e4c50d8d1d1a964b1c2c2935709f507fe3f78d5b089e00346b582b3009a10141f983f707ba358c430848d0792130426a84d103fe34942d48d2083ff35646af960b102a1fa496395fd0bb635240ff84d513ce077caf185131ace00fc9858d3a889f0acc1ee8d6309760acc6b5804d1abe582c40d87a70fde356c9c98d4b26220cdc30283dd1ac613bc27684d309aa1324263885d089e347c5e685a91281113e9c98d4b2abe434c4e58d51022a355a026c2b3009a0f746b1404d801a102c3f78d5b05a2352c04982b30b0a1214aaf860510c235ac291800d09da13bc6b089a10856350401a844f07e635640268d6709263fe46a88e851a91124e4628001123e15f2227c49325aa113c0ef48618fde356c159800d1ad635141ee8d6310c2357c16884851a9621943c0879d26220cdc4df8d512636448c94683f3080a13b49e649bf9ad6351415987ef1ab621846af83dd1ac621943c38859090a134c268895b0b5234ac27690f517a6250605b8ace90cb))) (q (q (ReplayFast.packedGroup 6 0x85440c930884bb0a8419a420b80c2005c75b413d81b2412cadd860508a101860c883bb198a10bc10591430e6610a438e81cb002e0e742008f670c3200541cd811309c210ec1d69291066a0a8431482d5068e160412e813d00c24b541c0826308c60bdc289c03928d9118e30c845708c6144c10a87810f3a160c0a890591fc241bc82d8fae8b0737f47028dcd0f0a375a289ccf51149118e30c82f79d4e3a2476382f71d3d115e22b8ec908e611664118813124d115e08b84731f5a231c50588a4822f20ac3ae9563022d0e06137804727ad097621d845908ae1bec37f859b04c628ac9798cb904b9082e2c690d28397072c97f82690702044c20080170e3a33148a18429085e434c23c833525aa184c7e58eb719724bcc036820b055a135a22cc83d20960f44add872303bd072e0009142832311640a0858d142a58dc0c881cb08c506462c680150b0618a47b2845903ae4a34a738e71032249a414f41918b1a044c200819107a22854b1b93a9127a0efa12ec3ad08e620ac3ae956327ea490c08b41918b1a00542c186291eca114c37f86fb032210bc2648459002e10ec2cd85ad077a114c37d80170dfe166c00a825d0a26098c02345ad85420efc30c9401104a4bcc9938eb70f02558c40993991c8a4c2473045838b1a58dc94685828b1b10a4662445988aa116421489e88b171bec37f8a068b070cd48a14463a7520efa1c0c38108c515ee9e49121281d0e061c08017283d0e0644981d3231e0054265801712ee0e0444981d3231e005426387150996100400b86d5232a116449b8f670a69118e44981d3231e005400b94c70703188c2a28380822712ec08943b383d6118c38784eb1086207ca5f87610c6647dc1d994648aeb45144db445d96ae11745b2400582a600122a9d5f12be9153e0a781512035105e79d841718790036150800d088514c617782ed01fe0c1414f452f9b8251c414c40ed81da4ca2290c48f09d5145e15088e28a2b26dc2a783be89ef2d946928fe31a6d13d6000918a89bb36dc0bb863889af2cac2d48b2c89ab2c1c2d48b0289a72cc459c863b16a913460f68ffe83670eec0d944c58b9a023e3d9808e897b07bc94144b9843e222c3778300893320cc60344938d921b3c381448d90664412244c1e3065651ca23dc70908f622242988667113a1bbca2b447b8e1221bc44d963a88eb07b40f28aee80fb2d7c03e43a3a8a60e8a227cf3f0171105e2588c36882b1adc43395fa87b310c44e08dbc87af0cbc32643c98352068c26f8015017623421e2d077076a38121d8d2131b390ebe02983fe87471c0c34f92ba821304241764033806655ba1cfc0bd008d035e1fb80d6872727e49d7438d83da1c3c039846d065a55ac9588cb70de207240e192a487031c54910429580420a5412f437fa646365214ec3d512bd0a0626685ef03de1c5c1bc965305aa32f414e4007800e0a0217dc00709110bce00384f68597001c1bf42c9800e32fa159c0070d590a1e0038e9684cf001c8974241800e1dda11cc00721750816003965e8403001c97b4155800e2142083c0070e6903ce003877481cf001c396409f800e1d4a04ac0070de5023e0038856810f001c42a4063800e214a021c007109d00de50f926480631964835400d869e01fa003c0071ac100260508ba2800f001c6ac803700123fd469d400980c600dc0048031001a359c2a582011a8a010c33d8d55057a090413682fb002a35a46a5956d0f02021c85b815510e5010e0178008801b018c0a8804309ae0ed40068d5b07e62d12043c06302a213542688789105211ca021c3ad00c60eec69d96071abe05444d9810b006e13542688087056600346ad83f3224211cc4ca882b0f1643946a280432c7202fa043c06302a2135426896030ff50036043800d1ad1021e00480632c0e357c1eb84291ac5018e6a0803700c602ec01b809f01420024216801105420b6c6af8d5b1a9635440658d5680c7023c004842d012a357c15082db05c235446aa8087006e010407985e5020e206c3de828705e64d6c0318d48812b50a401b408f810e00dc00a87e6810f001c6ac402f8a56264a003cd610012001c6af82051ac200bc6b383af263e1fac3fc80370566001c6af80150d12021c6a0869501cd021e6b0802f1ace0ebc98f87ed104e021c6a4800909aa134423981531aaa4ffc6a28521007208e2043d3fd006d01364e286c7134900be004808f0bda099c01780150ed601342838549139202543638702809b1dac2958e990b160d1a017c267010e00bc0438d71009a023a133c08f010e0ef400b8d711a7a0136133804d1a85023e0438007011d021e0038d5f059200dc1de8087001210a401b84d309a235246b185db0fda1fac41c87f905661a240c284b90d76355a164c0070012357c6b082059a7610b40268d40840309a401b408f806e09b46b6400d84da00da003cd61006e001c40a87e90bb600346a08d49009a023c69d931f0076015c8738d66801b20543f485db1a92023c98f800d1acd023e01b83ad0762021c69d400789ae134c26a9601020e105c20a800709ea0e4c3f587f9011e350401b8041076200246a882b3040234ea047cd410012354484c808f27b1080616d899d040907fe120939a822722ec37b81128323114c4028454812b14bc36685b2811f002426b84d309aa1344217842d25d6) (ReplayFast.packedGroup 6 0x17342b280c71686338c8b88ce682df1614838903920aa3e4c0cf837d0a8605bc27d46a5a2fa1a06278867d9b6a46c232cccc7165e118466445e5811617941de86848bcb022c8c283bd20f241c480c86631bca07fa2c1c90917cd13ee27d85e520d113ee0fe84fb0b061ca473d8e6f282239ca2c1cfb703fa1dec3d393132071145e5138a2489970a84368449da14638da244c4b70ee10fb69a08e3687870f0c1f6445f864a1a92211d16500fa4a0a20bd281259e117a1e4c36303510c06123823f06010aa634082a88747266420c41a18fa21a1a0afc4a302be065c89682cd03de1c5c265801b0f421b7434c861b0342160c4738658836b0b348a14197894633140af81970962128c20b8177128a300c0da831916020cac3bf81fe84db0cac0ff41b582ee07bc0da83a3129a01f4724826d200d0e8e0bb894518060d7c4a69631182d065e2518cc502be105c2518197059b07bc0bb894d00fa06d20cbc177128a30240f7943b129a0de40da8cbd04d2098c37a93ab093a10b428b415f82be1a84211415f87460b3435084a31ede29dc05b8b010b26300c24492eb182e0d742c98c030d36122424e867d03fe0cac0b2810f1b2629dc0cb876d0ec2057c1e48c248913164c601869b0fca2c0420e8c31026607fc38c848110421d9c2444719881a107496b8c308d43128c662467d8d361f921e4c0170f410e8e166922516f90b3625184b31f061a6c3d082cd002e2dd2166c4e1209d06a6385889125590556444815483473c6468840bba646380203ec1af198a01f47c581a3035202ec0208409002a14641d181de80fb01f40d481a312760f241df82cc8747005402088c2859b06bc970840a80fb01f438c80bb035e19f433a92e1002a102c00b85730ae20e8c018407d808202ec00a87190cea06bc970840b077219bc00b867b0b8615c42b9867d0ab609a40d481a3127602bc0858319024a32f421888d113ce10241d18023110e112c1c989f3025614644d086a10b6a01f41668fd31c021c8e97692df00e64ecc594407d9162105c19e807d00e6237238cc0bb002a068c0d4804106ea3e2c28c81df023e0054020844b0c151c5620495b708151bce13082ee886b27c421a46f1931a0bb228ec01b04dd01b6036851d1fc91b8e35b836a8dab56a416195ac8d9b1b347688ebb055e3aba366c6cd1faa0b1c7f446cd855a3b722e4ccf90b924042234c1ed08d11ad619292088d5b0d8c48d438d8aca0e320b7c1d102dd1a563868f3882830504776468d83ae40920b8c1d702e11a0609e8ea28c8b00548104497986a125a0e3c645038d0a0641982808c9f14b46f8463b97be29945ed91bf107e20b45d9917517a90dee284837a8107423c0414629802a202a30fcd9b1ed5183e4dc87028bdb091437145e983b21a02159c5cd056517860f693888bb71d6447e41738a5626f20b8c17302e1066e7fe819a8b8f0a844bf45b39d6616cc121823d1d0116ce74682351d3916b69cf82ec8b33074c0ee936e8b2f309c7438a6f16ea393c92d8be884a72484129886b015e447490c826e83ff2fd453d81ff1702165c624857f188907fe0ff88e51881165e0ff9225188107fe6228a7b03fe2e044838bf48b271a6c26088ea89cf129c27341ff83fe31246228a7b17ea07b4491458d896254ba0ffc4e103fe160e89688330902133408d84a1066907fe4c4898510661c5c6228a7b220a2fd40ff8c3b0e62306a0e1c70b2ac1057642188410ec2445c0ae81c3033116065818b050ac62bf22bdd5911699154e03c8a5289df154c5918bfc89db180c35e44df8bfa1c242ad82b30c5a19fa250d6530c9910162838c3509410e9e1f984051da6036427784ed09be0e9a279c74d237d11ce2c98597134d080e309820288e31b5c1e9446b8c8200543378059005505fea6885c50b8e05fa231d23b1c5e00d474444598a5a26dc2bb445781d60ab49b1445188d61eec9d2444d8e1e07540ec921125ca02bc16382ad05860b3a21dcbd710fe0ebe1da895e873b53942d49134873742fc2cc919e87030ccc197864e854f3aecaa682bd054e3be21b2c059075d0bde4ab8aa28577081c6dd860f1bbd084612f86c08417174c43b8e3683ff22f496c41cb8dee1bec37f928f138d06467ba9046827b0aec15c8ed0806f186c01b4117a62603ac93640ed802e3fba02fc40100bd01860898401002e138421d83ad03220e741cd81cb00c21944aa487190c42187c3098015085210bc09e834707763d9c8698fcb0b0228347e4873301da045ca178ec90a26118a08bc61908e21164289811708c60b0cabe411788e220ac3c588231026525c79593091df503b68188ebb0a26363c158845680c303b40308cc5085e3aea076c1910226100408580ed1562412cadd860508a2077c276844d086503b60c8839d08023d9c1dd81cb002e045c07681ff02a2054c6f040ed806210a48088f2d20c637fc076906c83ff045c0c881cb0776005c1ce84011ece186408984e108760eb423988231056209c409878b10be082c214857b28c207fc1ad420b822e082c0c881cb0776144c00b839d08023d9c30c843b05ee085410882bd28550bde78783651e56369c27994a0822f082c0c883bb0216072c2898061002e0e742008f6709c210ec1d6871d198a43d4214935b21a63dec17b8d4708e6097408b42f78c32428479690631fc2)) (q (ReplayFast.packedGroup 6 0x14aca7b93a9005a463c0ee8b4687df032c17084330cf64ea42a5854923be185c497896d07de463c0b892b703ae4e4c1a943ef92a612441f740cb8cf64ea42958df128be0b84016892f12da042421484cf142a032c24583ef86ea26da065cb3d0902128c00082a100361414057826312f6032c50485a9284613da016c92f12da0eb4084867b00360c6429585fd0ab6138466284010e3a07cc1dc945f085e10a425d8df1275208248ef806123660f3c29b857505420cbc19b93770a0a02bc13180bf005a0fbc0ff80250e1a4d442eb886f10ea22243a7866716622a9c26281e924a90fbe06583ef09f614947809179042a4dac3c088ed1c1113ee7938f291e563a246df8da68197498427d8ef5102e3c240658f4089f713ec78091790196419a282cbd719724bcc4129563141608dc14644fb9c1e08dc7cb41f183e2295a1a3c5bd22824ecc88e84f710d642ca0f8cad908da2b7a0b8c0150a56185c1a3854b0a92189c95b83750ae904260b881090cf613348d941718cf614ac2bb81ef021219ec2a68335013e32f41f592dd1e9a01f445641098cf615f41708109000219ec295945f008e15dc0b8904282130b8408481f12c7213240308a210201042633d91df0a5653dc1dc801505c20b5420482552c7a130c87e83ff03ba035408487a4898b18d43198cd0890f144c744446b971a2f645d48aef11322f6a22fc5bd0e1a175a22ec32f0b59113e06388470e9e4b640ab80e4867f09fc3e9833e889b12cc8704417818e495a1f4c13109710f4e31a8325139d037606380dc8797121c86683d324010f0e4b7845d129627d21bfc6a3099d0d56181869285eb296453b84b514f90bce18c91430efe1c6c1bc81e105e61c2417a8351096a0d548df921b16120c84625435595260c84521435196520c8464a42f595ca0c845ca42f396560c8464b404d802e288c2e18a1e806f1c4c01b95732aea18fc0268682806f00541a88036815720cc9dc40a3814602ac1ff425583b248c20d0c71b0341090638d899e842724aca544193807649320b6cf4b2792054c0ab837e82bb0dcc1a7411d819216ec268409f83de108a012c025187e027c0ff811d08da2c0a08ecb03004a30fc0ae8c47023a43ac42188890ec2027c0ff870b14f21cfc6028de318322354607863510b60c9422f87570cd104765bf809f03fe009461f815d188e1c2c53c81ef160611b408e8c05024a057c1f488430f8e22240b68c1906da064c60788d9065e1bdc5f980c7128e02bc8bb81b1062a05941179171251a30ca0c9c46d0c6a530419289cf04fa17f4176416d823a3014092815f004a30fc04f81ff160611b40ae8c470e1629e44eb8bf3015e2eaa08ec025187e027c0ff8b0308da07bc0ae8c4714f207b44c0897d0c060cac0b68c1902ea057c1f494d9023a35dc29487ff10861bac318862f181e30cc3e0801f0286168c2d581df0efa11349aa416d9606027c0ff832b02ba311c3018025187e0d7ca6c409f82ba311c53c8025187e07b40e188452146027c5bf80b714f24d945f9409f94f2009461f81ed02ba311c0e18845214620fc403884b0e161c6caee81ef180a2c0cb16941b181e0c645f9836f24d604c4063809f184e4aac0b280af036e06c4261810b085630e449c923d186630b423c950282bb00940b6815d11ae102a0b6c02502ba186c00a816d1196102a0b6c50500360d420aecb03004a102c01281ff187e0574602801d181e29e423680b9107e201c0b68c3324de4a34adb8c3907120f0c616416d82ba15ac53c8025187e07fc7c481ed127251740b685fd1d71057653c8025187e07fc23680b902be1aac0f682a10c4e090418c800108160bcc03784090036084c7a184cd09822dfc61c80b72232057408581931af60bd41768c3321f20c146074213804a30fc236907114f2009461f846d0172210c3e3852704aa084c40e87871866216438a895b2982303a179c31914f230fc23680b910861d840f6915928de303c38a8c328483009461f81ff08da404453c8025187e07fc23680b91082445c0af81ed04f22dfc2c980b71872113c0b4814f0331009666284c916fe07cc53c914317e6031c01290c5066230145818c0f244a311c1b19549094612ec1208169187100961aa8c052286009462384c70036046a012c355180a58a46078bf3004a556461c402583fe1c1c31a8b03026229e4063837103ca05a434782f3004a309c2008c2c86ab0a840f98b03112630140878c4714f207940ff856b0e0e180c3b993471872044c619419382da00045bf81e3021607fc23381330632064c0c3832f181e29e41aa8c470c4e0bb413e8417244a30fa1aac36f03c61c1c4668107018e2fca19dc3cb0811099e31e85fa81e7039485180f284af151438b86d6833f2bbc59f836116c906460b3869104cd05be64c8c95172a276464940f7807e461481e917d010a015402985e50bea000416e83730a0205bc7f4884d118a238414d80f7236105be81e85e5007e13d42fa850109fe0dcc1ba82dd04ae0004042805300aa45f449e918504c209a40b7833529a211ac0c8840907fe467c8498936832345f433e8cc482df09f48be907b0ada4a34a3b862d0df61bfc6bd835502de0644340819f067240e20cfc36d1f563ef419d8a09167a25ec2de84c5228105be0b2907b0d4a05bc6a68fbd1f7e12045048b3d12f6) (q (ReplayFast.packedGroup 6 0x2f5a032c06501de10ac0b74173ab164e1a0b8d0dd12223d241ad82f302e256920b7c77f228600bc38d80150816102402683b906fe066a0b6d467081610241dc8e2c80cb03bc1998f6900ca00bc00d945f066603bc7b8842b002a0dcc1378473074a05b40b7911f09dd05be1dc88ff2c6e099c73685ae82db489c5eb40ef81de0ccc0178bc1024e10c4662801b0cea1c6c00a840b081204140abcc3507ea4ce2093c07d2a0103be8a180ef0ae6102a090c553004903be38d837903a2450c0178015123e2aa47098683133e10c41ec89b70c7a0e4c1e3840880cb00bc38d80150a5a100c8a1877f06f24eb40e981d504d609843df925122da2aa4709899f2492166c032833b1bcd032e0bd8c02814700546f34099a17e209202fc073004900be05180cb02ae00b48a191b30a5615dc2a4857d002e477ca7b945f005e37c42ad840900be009404c80ef0902243c70640efa022304c3258197015316a4a5b409983fe00948a180150bfa1c5446a8311239e120404c94d7073e40c46fd8e632b9e2fc41298c4280bf028c01681572286032c8d9857d002e477c00a945f0a5637c42ad805f0e2a2354677831103a6535c1bc8211122237a438280af167a28244bd91010b5221d427b874f26c9017e01681572286102406591b323be14aca7b945f005e37c42ad805f20222444895826929ae0984077808302de0f0c1f7405f805a055c8a184090146032c8d980150afa477c295857729ee517c0178df10ab602a41348263195e0b9409080bd04aa506c4f5963d0e0a1bd459e897b0522017a090d35b22d20f5445a91d507fd02a601681572286102405180cb2366005429585770a9215f400b91df29ee517c017855b01de02a48958099024e0484137844b246503be12a81ef256902a605484a30852133c50a8b3d141225ec1a385bd049e4ecc9d584f70e12017a054d3c902da041460983d5256e2cf4504897b0afe03ba051c0cb02ae46cc150802d228614ac2be801729ee517c0178df10812034c3c78e2d07fe028c054826f2256535c821861f099e1cdc9e48f4b017605b46098173047638cc71e8e9b1f3a3dfc81f8f5a82e700947b185410afe2bda02fc4a30852285450485bd018e44049d9805f24b221ac27b84d304022cfa0b7d01112c611ac19c851706420cb46654157819614ac2bb802d22e6074c70689970a9253dc7cc914303aa00548ef81570042109c0b9857d002e00bc2048e2d014609bc895843282af032c8ef852b29ee00bc4858408821316a425891d081df1b7c19c8aee819700b42ad80cb2286080c077810916022cd47b98a5116c22c5c18d85bd06a2222c30e911d16ca21ac3849100821303bc101802d2286032c0848321064e4dd2084c02d2286188418e40ef805a450c2058109040619dc016837903aa07440f091430efe005406586710bfa156c0778621033630d493482db089e009417a815702dd113e190832705e6326217ad351122a4edc43a82f5089e04745f5416f89160c84193816e89174d44ab544058b7a031c26843efa25609a46c043c3805a244411d912b04d2360a19cca3d20822bc2084c02d002a19dc084819b005a3fba084c677005a0de40ea81d122861dfc338852b0ab6141c9248c3524d20b6c97480150212128c73b42db8b8a2b2a101c621040508265b2807315b1080e01690110cee0de40e991430efe032c8b686710a56080c04585791bc2152c70684ef11b64ba4016901113fa14aca87808b07860d8cad2912b04d22844459842912e1080e016877f002e080c1048eb3225650a413742098cee19c401680150ae2066c61a861b20220de40e891430efe14ac10484a3093e2bb40a883bd1bc10826065802d002a1dfc8a1867706f2074400b82030c36066c934931505b608241f78fc720463e9c1568339207e2d44626942315290fbe01680150efe450c33b837903a2186c0cd86710a5610a420284ce86b74b7c97693b3282e402216dc171041300b47fd417195ce3272084c3130212294c5788b691f462d02084cee1276d03be338802d25d1032e338802d29fa032c2b895090bde23fc3108671005a19dc37386710cee00b44a1837903a249a2065c671005a14ac077831503a619dc1bc409985b6502a02fc7470e9e447443a890d122a2d62018c70f0cce35f4274402d806200b41048cc4805b00c4016896d0cf6006c295857729ee152404c80cb00be257a065c01b1e9502660188cc5003625b4016852b0cf6477c018840104c64434a7b801502e610bc49784292142032a018c96d0cf614ac018912b0002501c19a800f00260dd48fc8e5d29ee477c10491b30e7a1bec7cc940c8063006c016809905aa00c4137922712bd00c604c82a10cf614ac2bb802d003604242a5854923be53dc1ba84090bd20cbc16a837326b64c94131835302e205140ef83f7019610a401840cba06222947f0906320de1e147d7409992da042433d801b0a560cd41ba8df1236615dc72e91df0e7a1a7434d86c9111a0264219402d805a1c5c4b68627021219ec00d852b1be20cd42bb8e5d23be1cf434e869b0d922234219840301330044a148790805b19ec8d980cb0cf6477c2958df128be0b84000802d125e042400d83ef0a16376c082848b090212440829461267e0d6c7809179046e45843d180991f0d1246b13935b2819122e1f7867b12da) (ReplayFast.packedGroup 6 0x191222bc0ed0f4101ee00d807a83fb07f422b40078c6e001a24fc6c70f21124615089d48917295c03b8b06875f0ebc5eb4487917a46fa1c3c38725b10b066a782c11b91120e3a88e9321161984840447191560714870446b8906300a232d4f524d2453a227c53103bd0886a3a884311121f1c236870f064a04c4a6082210eae4bba225c6e122c50556383863308ce055427e41e383c6079451f42b5856a3aca21fcb4f185601cc55e44318652159448686ef213d1086197822a87b33d141ec40338066121a11ac2ab1d4d005600a8234883f00542104193802a064a0d0c0150341095e00a825682ff00540bf43ef802a1e921ecc0150ab10f3e00a8744879b005485e43cb802a3c921e1c015240d0e9e00a841e8727005421f437f802a112a1bdc0151aa50d7600a8f3c86b700544424355802a280a1a9c0151ba10d1e00a869e867700541e64339802a19ba195c0150f550c7600a85448623005428c402b802a00aa166c4c305990c2e81a82471bd90bd66cd91df1be233ba11ac2190c9e33ba0b9cd9d005e05cc6f582351b6505ce7bb817285e70a84132c07d285106a600d826f014f0c2c197837306ea2ad42a880a68313512411540df80e602a675a9474811b1034a75405f8816017c04680de80bf023468192e3177a33142638d0f0312017a046c08d097606d404684bb03e65524054408d9a0e02346878265157206a41798bbc811b164c65288df177a1c5c34d84c10f421f9436c801b1a1a45cc0e88b4b011a043c195842d1d65099617a8d0f09821a6c46f85930f422ef4652801b06ba45cc66f81d104ca0d6217acab91a0e0bcc5de8c6b018e4ab2179cab91a0e06140bb84c3059a506c4a28b4b0efe1bd46528d0d287a0cac2328cfa815302a45de40ed803603b20d7c1af0d510bae03e88c085cb1c3411c42a79fb20a8a143c3cb099d0a169d5928f099d041e05b92548153037c0c480a881bf07cc06f88931a1d037e681871d01be43d45de40df9a1a309c55c81e501be0a14652962916963334635836f0262087c84680c7020d0a163b98b4a831302dc55c40a78d1a029c0ef40df83e61c740b2816702d2337c68186a7275602a41308189278215f4613808b1be502a60f9871d050a037c0b2816719be1a9c9d5914304c609849e08c2705d602a42be428583e61c748a1801b184e0a14687836306c2329466f83332756022c00096270afa098c1aa88f081bf2ae40f2811319f62d2c099828718d5017e8a18319169605a425b8ab9054e32941b1805f01bd0a9e55c9629199a31ac09882c885470a9c1518eb305860ab477b412f86c61e5a096c12d025e1caa083c7c7020d08d611a8dc685b72ebc00f429b93f6077a14bc5090a9a4eea148c30525a109ae1e783d109fe2862133c3ad074e1f6212dc5b10c49092e11f8bd6848316a470e4203a86234a472a41d9897603620e3c5630ace07fa0ddd27d0c8600bc973419b9e3a0b7a06cc0d91da60f44aaf860503be0064010860e832f01f48a141718aae016a0b7ca3b1659055e181837306ea1a4a09bc6550cb6197c11c40efa6361c9414b40d181da4f22032cb470815013602680a91fdd0136054801701a21efc8b6871b06f2074464d802f00ca0aa4176804d0ae607543bf9143002a156c5548e13123e10e412084a301de093c99d826105b6517c0b840ef88e2166a068c02f01a203bc7b8931a81df00bc032843681a302a401785730ae21c6c1bc81d100ca0054736835904b610da054c01b005e03bc2e185730cea0ccc19880650e3600540cb80a904de01ec2fa80d1086e06ec0ab81371972135a09bc065005e04da068c01b032e02a413784f5002603bc2b985f5040e01941988333005e170c18c80150ab6080c47f829b0b22034475b86b31dd63fa209bcce90d66066a068c1c701a232e457c40d181a21e643cd911d10de05bc09b8c9918ba3fac596416f98b232a40b791ca81a309241268073163e087c58440a980360ccc077802f00ca170c198855b015e4f7467680a9038e034457c8b1f16562c2459684d71335071e5528a6915422a4c53f8a99026e087c3d491ca81a30ccc198831903d2071c0128c0917fe4d445f180d12249071e0f4807301c21d2c3a7879b10ea092c0b781371932593462e416f98b2087c64b41378e1242cc88085bb18a102a60778015026e23fc2c8802f00ca0cc419993dd19da02bc00d83730872128c2e1855b08020b6c7e981d903ba3d2449d9625015e3f4c0b780a900e62cac5949423161102a654f8aa125da02a20b7cdef1e0e381209bc02f00ca0cc419980ef27ba33b4057801b032e24741b984390946170c38d86510ab6080c20092851fa6464405e945f038e143c25184371c5604dc0b785b50e46382a101c50f0e36151c7154197805e03bc00a847311fe019400d85c30ae619d41b98439106a1c6c00a8437026e1d04200837a81df0ccc1988065005e083c1998065005e1c6c1b980ef032d066e7f482c71d4d065e92480150872066c0cb807e833710e421b92490116006c328801509de05bc0cbc52d09ea5674acf8013136e3a5444281d706a64304205416fa24e09bc98e816f1c0e05ec6d28db11b4204546cf417b806608520b7c7810f0e1e7442c816f1c4237dc7f48dd320b638420b7d3051baa1822077c08b0666006c032802f04c2098c03f84ef1e06))))) (q (q (q (ReplayFast.packedGroup 6 0xd940c886dd0582120c04881ff1d62034411e8c130d6e3e72160c5890b920f741604191881204e4251842b06aa0c3c1ea919f12ca07841bb83930c5a06446ae430f8a0e0f1c0da84ce83232cf44bd84811412080c1b8964d0b7a031c4848709166a2ea432c95a303210c36000804d0d09020601f808500aa45f481e826923d2462c280830d01020c3c342430d84d209841868335063e47a427f893d002e0c54b3094a8862b36d4068430da3d2140401f808500aa46148be893d207a4a34186830f85ba46c46da9155129a36f2186c315061e02c40e590c885e31c5c07f85e6836f20cc6038f4511be1c5c0f788e7092e06da151c07315a90a6623991de834705f472c8569034505f65a782a31a16260c1788abd00be30ac14c82f1087e022c615801b157a017c688817d0afa3f8c2b28cff1c3a177c63783f31fd64a3466742f1811610fc6f042a389c2102a14cc331199e3fac63742298e2211420bec3a91a21050e0e3802481ff131c0a186d301fe4cec010826e81ff03fc73e9166828710240a1840a81ff1024205802f0da607440eb839b01fe09bc0a1c02f0c4e4bfc77240ff83ae10241fb840b143a22bc77240bf88ae1c5c2f583d8817b05441da8ae881430cdc98d409d8d6e40d2025c3b50a7e012c308856e813700ec35481a705b9022677d8f2b26623c6a010d2250faa102c010869b09821e82010c021017a010401d8013244a1f5401b8269015e0224ae2917304c607440ea91672a6e0a8c4968fd30b0e477c01790fd1dfe0192044c0210082004c04485010c4610dc21392250faa3bfc0108041002600dc38b8477032a0f5c07f833481130084020803b002648943ea803708120fb438b8089066a1c54a06809b1c564fea04dc7d5005a124c772826306a5022638b87d50c4e0bb437895b71e190086044826300421334992817d26b6599c2608317244a09a404d842f0c4e188c30a802f07d60a8c04e832b2b061eba04ec6cf0d921f5401b8493063a192428a80a08137022401084cd04c64c940be935b062e48943ea82691dfe35ec248809b285202746f08eb320220bc40a884f4813b00dc18f871722e6271ca3f409ba44a1f5477f8021099a02fc04d96670816102471683971596095c0da40898042133405f809d01364c9491287d501120994760842b06e60cbc4e684530816045e1ca8408811300842669325062e098c912803704d2022407f8373066a4fc438b830d0286045c017849322ba028208bc021099a4d6c91287d51dc61b5a07fc62705d9022605f809d01364c940be87d506e64fc48008627089e3bfc38b8ed880430c5c91287d5006e1b747a28c070236188c30a802f00420cd438b965306e60f3c11483d9022e02240ca80ff07f61c9a044c2690112397c0504229866a0dcc2688229138600ac65e80be81432d2485084ef259a3852010c317225a48943ea86dd005e046c1318269087a0064010809d014200440be91dd07d60a8c4968299284d10f689680be862f00dc38b8fdf099a3ae424c88cf1fba2884456941b03de18549fe83170669106631392fc87db33f4195431d863a166c8a7431196ca16a45b0430f86220c3a1edc2a10c550f4600c825e87470e8c6d143cd9e363cd435b8f3287471adc1c5c41910920e8a1bec35309250a4e1498dec86bb141c27f897285073f0c042421ba04e50b411541f989660fb20d9c2a11e2906be06280e4835b3b6422e419593960cbc4e3411780fa4f941e640e9aafa0a0c2ef404f965a2a940398c0880932b443974035807624f48be93d10d120dfc02a8fdd143a07bca0d893b0dee05dc0c9810080130a844bb40038006517c6f040039bc2000c0c286a91c960024759818f1ff500266f08035000606143548e4b0092002480940499e1e51f42ee90170d52392c7fd91990f1a50243c38859085e10ac80c8cd321b6403a004c1951ff5000e6f080351e1e51f40248e4b1ff6000c0d786a91d6606b40d382c313520fbc9fe80e90f1a433a001cffb04c63e942ee90171e1e51f480986bb00063f149fe8f6d0f1a503c004900b0d523f7475982c30c0e536ca4b8337201e1e044d7931a8093378401a80af01a202bc2ee826f009240442ee8f0f28fa405484881b3217e0b4471c900b07ce403c29e843d23320e2c3c68e230fe101268088eb31ff63c3c05785dd202e4054024826f0f021c841ed900d036642fc1688e3920160f9c807853d265500d61348de10116005c80b83bb20160df472591851eda07e4027821b04c23e94049912b27e63fec7598fc5006a045a10dc261011640441de9015002e0eec805803f127a45f480c901709f2403ca5480d127d61214a2283d10a0e13fc28784010436109c215850b036a0ba4142931a86730d7419c4513a6e61f32285d49b065e484a225c7070aca112c37786ed297a199a225c7070bae21bc436888910d2112a282c2451f1d12e62e2859a875f0ebc16f42058e961d1c3e3911d097104b610280e7253a04b43ca44fd8a7649ca0adc46102b64ed422344fba76252ec3778bbe898b032432343cd80220f32090c077024100de262840b0c36407c00d803689ef495c01244f594862cac5948907161101b6036861889af15ec2c044bf9472299a12dc7691515041e0f2810684af086412d41b581da095a06bc4bf0369029605280d689a3074c34644c5802e) (ReplayFast.packedGroup 6 0x1b6550804f244a2a942d485d310ea331425d8a9d08020e1454c404f821a0764027816f14ba01b404180ab154a248c53f41d9809e020c0f58a4282df013c036808303ce29fc2de816f006e218c552416f80da013c53f85bd14d2020c0f38aa30d2a1594435956b276e1f0c22d84a9152649bc54e410d9546013c036808314fe290ca3a884510e21a54534404f83c6043459681d9018e01b40418c09009e0e347f58405070e2a8c64c855b0e360cc40b741e383b2020c0f6806d0e221f5401b87171546078c90d838d2ba246fc96c8b1f0946128459341e380da020c4ae895915f251d445e8bfb284e1cc42468c0083b30434036808318ba00dc5518b09071a2f8a086c08300da07645f1810d15460e34584410d80da020c0ec810d170a2f8c58480731465043638d81d917c6020c03687110efe2c240268319059a01cc718845118aa17846298c4f094e103432095d9021a377450a912b1d5610bc29741d9810607b4491806c83770cc400141afa2a600bc5544119a45e18d41b791bf108221a442188890f8e1d8441f871108da0c94a608743236e0f4ca5885e301d601bc2af82250f2a1e4c3ad88590f72046430682890566307a0d2c06b035d037e31a83230aca38ea036c08300da2a8c55080df1655067605b844c80db2a8403680c718b101b6041803719861c2c5958aa103da07d427b805f2146211467084e925b64a5c96f84a3196a01b45d0418d826208120c5c69b0982115a06fc02503da15ac06f406d8c824a8c20e85cb00da425ca818594830f1ae4ae7416f81062cb40b7846d13a62a8a041cb2901060c6460183510882036638d8643009a1a1a041ccbb153e300c0418b2918ae031c7f59259192a1d3c19888750d2a2a8a065c0af018e16f470e826f1b5e093c8de91410f0e1ec488e87dd0e9e21ac07290b3031a0daa041c0811bc2032c54f406d883a146c0eb849a806700cc8a1406189de0d8c81d404ba1325344514403386620ccc00d865103e61c7404183ad08023314025826504d2026c0268033077e1ccc9718fcd04c64c9406c84251536499c745806108520eac29b806d01d2368a036c06d23420222036c98705bd012e0418cc508020ccc0f9804b1b6a01341df842f034a499a025c083198a10040f9871d03b2020c20083310666006c32881f30e3a257c979804d1d6e0b7c0c382c3055a0b1c4128511007e46b4a038bd7252254648ff806d1c6608fc025418780363adc979808308020cc4199818b1542325c5958ca903d203241b7813109ee1d1c0738165030e410c5d0418b80363adc979808308020ccc912818b104a00fc65c92e30339062e00d8eb725e6020c4af840106620ccc9719225033a05440c5419d94862c945728b2d03ca063c262418ba44a05340a5819d037629740c58aa48377032487787470e9e21d47d88c99174a0dbc0c380e6833b0b0c5cc8cab0317063c2d48e6881070a0c0f98fcd2a924b8c0458333003606ec9128083040e09a40c591ad011605f402f85a9033a37d40f184ef172e361c54b41e380be0d8c52f8ba715d23fac5c4419d80be16a43848a6f17fa2dd461181e3016e0d8c0ce408383764b8c0f99549080e3f340bf821b01160ccc00d871d244a099c9ad826513ee0a440418e171b32368c1e2948c852313bc8508391076a05f402f903b0b520d8c81b42678116006c28e939317ae0ebc75b84ef20760d8c0be421b8e3a086c24a408383e6101caa4804d02fe3f3497183330376022c6f6801b244a020c24a8bd704ca09a407484d5004a16a45c18c09021e3642041c1f30e3a48949c9860504ce0fcc1a7808304e106ee19881ba850701342be403f807e022a0eec3f92a65062e133843a828715a40a1413983ba0a42048c03f0102175401f81390316024209cc08102720a0c330866320f10a0e836865f20e104e6040803f057e024634282ef154502060338002807f020401f806727fe000a01fc08127fe0c34048803f230a0a0a048c09101024ffc0339143062a04e4331846d05c60c8c0128af7080a28fa171cb37148a1014585413981220c3c04093ff22860c54387830d04c204e4171826900ce0c740dc84a30dd20cac1968323062e07b4522432b81020c3c04893ff00ce005c186826102720c748968651182600942d4906e863b450c2fe8627062a0c4c3288c131a6a13ac18b802512c6276425a858314d90c5e1968323166e291490d8b0a862b1944325832d24190c3e97f8080861b4fcc040409181024fcc040803f25fa189c048419199b20c845b3409181024ffc8c2801701221dfc23e81fe812300fc04093ff0a6609a489592fd005e461447c903d0122450c033862103fe492c1898e41108a428c05f80e5018e323407bca33172102fe52a8321155902468a18017094606e405f8091283234c2048c62103fe304c19d809123022bca048c4a30be239d425a8b3d14122d8c7f58cd6810b3acc76882b50cc23b52040c26104d200fc00b903d127a45f48c2808500aa02040008219012210e421b82e90bf203dc14f928d25a60f2a07bc00105d217e410c826104d200fc00b93ab084e450c480833908ee275c209858a812309a4040821900020b5c0488017228610241fa83c308560412048c081000200fc042918505ae3f0c092903d04d224f418683bd04320154130801700ce0eb48a180f70812)) (q (ReplayFast.packedGroup 6 0x413c01c80dd03fe0a8491280eb1b0a032c07840eb9c3a02bc13b8747223a03c406390ff01d62ce2078c5a9192103ae0f48cc11fd61c2466e40dd83fe2b6c5b381e9228658a4646831900023364098821f040a370c06e80af035101e601c81ff00da0eb482781c70af6450c6468adb2c520c640638cd902620814380403982860eb42be808b00f2378400d8e1d0072387c036904f244a0cbc6f686b701f203ac07881e915ba29f4a4c8a9081f3010c59d8b69160e574458e40f1828611bc0758131298a0584372870d0ebe323c56e911d1116087c01240eb99b62abc45b8c648073413c4c1814300da0a841d6808b0afa378400d800105c20b5470e8daf1b2e3764292803901d608543c4875b0cae4fd2036c3ad011615f4083806d01e2050c32b40f180da041c1d6808b00f237846f6904f244a03b4027857d03fe03c469c81a315be324406392590e961d1c3cd911d049a450410382c505860aac1278e1f1b2e376413793d9032e03e2078c3ad011637b4027836306be0b9c0e3850d01e233aa173c04f06c60eb491280ed011615f470e86bb1c361324339406d820e0eb40458ded209e013c27082e700da0d8c4728af285cf0eb4083808b1bda013c827922505ce2da41b188e515e10b9e1d6857d209e022c0838ded09ae0b9c91280ed1c3a010c38e870d0b522c7466081e521ea2bd2173c04f244a2c1c1b188e515c1041e03b81ff024201e4027904f244a041c237807514ce29f4301866a820f1c7403b81ff244a010c2458cc521ea128c0838ae080f3260c827407780ee01e402141218242009215fd48316cd0af63ea8d33191a2b6c063807703da039485188450a42139438b84a30db61a6c2528d2e8567253ca1542a98d56070c1884291a1ea102a144c04308c22b2213bc07701c109b6000804e827f3b944af410d8e1216a425b810c827704ec09f83ef22ed00c62b293b30dde00c20fcc1ed03f1082e2d4820a84cf1bc402742259d964b620aec37502b9086e23b91730d3a0744b1a41f58eb200fc6e241438ca2050a0f9c2a90381079e17382a5009d078e15e8eba83b302fc7548042835b00340d6804e83830bb402741bd809e110413641bb809a5062014c02906b105be22182ef009d04de46a804e821b122443a889f23d503c6264809e812f01b4019803716c901b65b5922516c5010e0218a57012e28f408685a101e2294c528913d108a21c451f803714aa1a54520404394a6043452880970faa03c403686ab0b52133c6b981d9008504369128a57012e28f40868363009e04dc520410da44a295c0198a5514a616a40368a4f012e28f445088bf14962274200887125e22922078c06d149e025c51e84a9095e29449128a56808701b4527868f012e0c4c5298711147a03c407a883f081a010c316810d14aa013438d93b723a61a1c26f83332386013a086c6350c6629148698a4c80db29040868a5100da013c09bca5300662954b148a3f0d2a22a4522406d8316295c0868a51147e025c51e836314a600cc52a83290d4201b2086ca530316295c3848a410b7a025c51e8313252e210c41f88451112447443880ab148e06043538359049e04dc0278a3f021a10c457f91010ac209dc522841b14aa08f40dd41378316295c5298097147a0c4c0558a470d4e06041ac824f252e20fc88e88fb148a04365298a410b7a28fc10f827681574a5c4208869222e20fc3e784b50d220d84a49909d070645443ab804e812f025c0558a5714a6239452887112c5a290451f8a450b7a16a40e0924e812f043452988e514a21c4404b804f14aa04dc52b86030b5212c40b78a4f0d1e0d0ca2a86bd149606f444f88470fc6487427191c7078225ec20683952a06115437f847e82df2394528813714ae12c452985a90faa130c83a413794aa294c09b8565147d04de75c802f099a23943ea80211d610436472840a812f025c4678a56812f577452a810d14a212c452985a9024a079c0b78a3f148215941b885bd026e025a0b7c12503ce577452a810d14a212c452985a902de17f435e81e311362914444832f282a1f5c52641e78d1e1a445278a47098612f20f1c63506de12c452985a90e221af444a804303b316f4520416f824a577452a8a530b520434528871105da28fc2b2839d12f6234c2859505148a05bc29c829e82df07bc52989ad14820304927410d94a6489452b85a914a65774b148a55148a28fc52085650b7a1f0c43585ce820f00941b187710b52227c3624095820e21dc88d406d8c06112a027c095009e00cc551806d165607a40868ca90802017c2378075011637fa086c095021a013c38e806d07ce182c6628ba1097602dc65a82511062428c92a4095812a013c0b78401021a01b42bf8c5100da025405b810d03ca131204ac04f02de331425d871d21ea100400b803315460434383806d17322e742d485bb06861a3c28f95c90cba20343298d6f012905be027955902de0434036804f17c623942bf8b6e82df013c91280ed021a00cc551806d0aca15f40b78ca7194612ac84484c9193e2e5a0b7c06d009e00cc2be8aa30aca03b4086807701160902086c04f0e3a43d40279225174a01b40f2804f00662a8c9128cc318123174063869510ea1d3c9bf408380ce2412036c04f006629a4027914300362a8c5509225154a15940368a97050616a4842846f1485) (ReplayFast.packedGroup 6 0x9e04a84090ca202540358a09004e02a403981910aca096c084814f0232034c0c58b15237e20fc4168077161e03b438683952b6e0c5c01885fd08ee35ec586808d08a501ae01380a900e606442b2809504b604240a7811901a64edc377818b162a46fc421888923a2169c2dc85b70dda23bc479807100d61c34ae78e3b04f204d405b819d01ea11c406193b481a7128c25284570d362c5204ac02700ee02a40398b0f012a10045884095804e06440548073012a3eec57180d7162902a6076802703221c342b2807700862a0c19680a904b6489454885a901a61744437888901aa576c06f8a8715024a341dc908481ab48945488467150e10040898a852b922a22069c5bb08022a12054c11928ea11b4421956b11121ed201ac1851916071c08640278416194401380390499009e08e80a9041600d40138b1715160cb47f18c792b6e000c0168a8b162e07a432891df22da317c19a813101a60354085812502b22e3424e876281ab10dc21c80d505da1f5498d8477050d03561ca8e7103de09540d8945f07420fba069c02d0dfe43e40eb81d301a6234c0168b1728be10e43ea83f5050e008465c40d38dfa1f5409282d3135637b477f83570bb1009e328811d006a265c0548565041606041c681ed14120e54adb8e710236000c01683350002009c06080d301aa23240519102804f45b4a2f814114662b8c0f783ef004d07b60548181071a23bc08c83ad023a0f9c2b2820b25b2573c9d8838709f6210c42286ef0b6e16e40e480c50236207c43885d30a4656dc58984491eb2111a0c0c119023a02a4386856500860cb43b288a7150256dc543411d81521594105818102320474236838d1f1a2a1208ec043023a2c420c0cb1715164d0c638411b862a0cb419182e2806b02a42b2820b0faa19440f68395048200fc49e917d2b6e4bec507825904ee18b437b86fb0302098c344803b006a07bc7ee847d251e0dfc04d8335035a046c2fe82390b52163a0c0d2fb007e0b7c3c6833504de4e4c0c0933a84ef00fc229819305be3ac4168826e84b30fd416f4241872a0efa0f6c0a90aca082c3288a0920d902a61058a8d1632321c0f6832d0151082e32892250e3a0964105804f065209dc3018241151a2c640f489ed18f60a5c0018335251a0eec6f6836321ea2e3a14bc6510072017a120c2770ca2159414b808b0afa03b41204297841609dc38e90f50aca013c194829715c6296c9a1840117150a5e027860306c616a423d4277a44a2c749128c8f152219449a18c77080200e4637420ba44a450c197820b191e2a446328b1d2686140c63b840102f9082e8a1832f11ca0a5c13b8b190086082c5714277a2860cbc47282970036194413b82a5011615f470142a5998a128c2d485d310ea200c1ef83c105be0ef47024277a44a09645468b8f18c24f1c1b7888f026231ec02f8401022609da14bd2250ca215a40d18565151a2c646478b8f18c20dbc0988cc50976100413bcc8111d231ca12cc70d0e0e323a126cb0f18da2a0c02f838d18d108e66328c91163a1ad464541818302589c98084648357108c0d591ae83d7319c1b08b8c83cb1cec02741cba34a10bc06541c799160d8c5c641a398da159402f4197a8f6091c11d8fa083232a340398b18829f2a440398b1c826b296c0398ae2823307b40f58042803f007c5f8811911ca2db208cc01f17e200cc53381e5030a48945fb8025097e13145f5803908022fa200fca6703222db408c804f003e0f245fb401f95ee06445b6818b17de12a408c804f003e07fc25f81348233007c0ff819116da13843ea80250e22299c08c8bf702362bdc25f84a308da08840fc847117ca053c197901082330a8400f81ff03222db453381ed004a12d40558be711aa2f9408c8af683232bdc27087d5003e07fc2368191037a065c5fb8021099a3d2a0cbc04f003e07fc53381ed004a4b1437788628323299c0128af7003e07fca3a884110d213843ea81ed12a2255409288cf04422fdc5f2815f10c616a419786ed26a216dc2dc91d128aa3fbc4dd91c52b6e17f432f85ff17da4f4c15a8e530efa20743aa932e803f06443bf8af7059a007a0c8c03717ee00945b684b5252e210440084bf0b520f9200fcbef004a1c4453384e103d200dc5fb868f25b6129c42188410f8e445c00f8b6d02d21ab425f84cf0332013c0fc83330a9d007e01b8bf70e36299c01281e92bba506c027962d06322f9409888630b521634377801f055e0bfa068c5bd0ab62cd49d9840526ca08ec03dc0af094603441ee807b04dd050e06390ff16722d6403984048243031c2de87b1223a1d3c435925908be24545b1411f824a041e00b804d005e041c8c6802f023e013c4cb85c7054a09bc0e583e32825041e091918d009a079c4cb93df28d605d4a0d81ef0dee096428940f98a92166414b40f1804a03ae0c8832d06462cda06ec17d00be03742b282f881bb474404e95ce81970e8c6f940798aca2aea036ca6f0073413c1d6857d00da00e40908077038e07fc090870d00ee48948a190352c520c6403c804314fa29ac533846f0c6a16f416586b128b501e6090870d00ee01d42458af715f60dc4a2c85bd0c6a21bc11c88890d5d00e68279143075a022c03c857d00363874036904f0072037491280cb0b522b7a065c3ad011637b403c857d00363874036832f0002))) (q (q (ReplayFast.packedGroup 6 0x4401a87d51886021c5c1815f001629f401291bf107e4474425898b131e532c0558c1d06da007c2de80c7284624248a0888b276e024c037812c8017009453e898b131e02ac60e801f02ca46fc4228871107e4474388942322824be4057824f0682410c1379157001502ae279801e810f0044043803514fa00946218907003d021e01287090b5200d401394cb010e009453b80759246007a01ac01d0022009401981ff198a132425d80ed080200d403a8e250b5230f461780b701920f8203ac011006607fc66284c9003a12ec0768401006a128c012807514fa30f461780b71012147a03ac011006607fc66284c9003a12ec0768401006a009438680ab016a01d41a140b5804a021c53a40ab804a29c4043d25b003d01d6347870d0b760944ae484ad105e194c0e68086806b00943868b8316f62ddc2d4868f0b760e1401a95c880db094c00f401d80da00cc00e80110072165a036c02729960074008904f004a3094537817d16ea259c4b492970156031460a406986320ccc06d804e803b0074034904f14dd01a600e80272996022c0088025050601a46f6903500ea30940be896712d20be438886512bba1dfcb16801f009e0c6460583710b7a0b34098800718464b6c34792c3108e0bec2cf85a509f901a600e8011004e0094034877f003e0c642de806d016a08a462140b5818e0094380874f10ea2482036c027003a532c0088025184a218c0be40698506004401281ff1de600e4612817d05f2061c06e401d8022009c012803303fe00740f4803902fa450c06b80ed003e308c743892104a612ac347886d000221a4276804e803b00cc0364011816a01a40279225004e532c01b81ff00221504236810f0316057c53b8c37016e05a40cc876f2146487c00f4011804e01a401b81bd03fe02d40279225004a062c008810f16fa29645bd9475107e201c28f810f16fa51d4421881f003a2dc408594cb20221c545bc83b328ba52fc1638a3711060c0c7be40118042009c0348037037a07fc9128f89016a532c3ea9011066a034c2fe934701aa0044217912b2ca6127c3d040d59c521c545bc80b714e5034e01b8069004e06f48088717009e48943ea8eff08ee034c5d692170329034e0c58069004202d400880d2816b1c5c034912d03de00dc05a833481a748943ea829d12be3d2c283850f0d320bc205ad2250faa3ae42668021050218543118c071e9a0f3a034c8cf006e07fc9128f890e2e009ca6587d5004a034c2369475044220fc422884b2146007c2de806914b229ac46a8a6d03b6142c53a8ff114e501a60af80250b7a0dc488e8225018e4d94b22888b03f6024c0ce8387016a4a7449280690f2a13cc096872b02d62dca069d22516fa00849128a77016e057c01394cb0faa0094205801f018e038c3a38749223a445c8a0824f0d82000410d8c1702ce3cdc1648149028e000a062c8bd003d030e197804e81670d8c0308bbb1212297a054c71b00ae08ca04acd33065a2d82035c627009d009e01387d5003e2c040358025008600844838ae1099a06dc082406b804a009c5808119003e16f44318b0680c711d4021402780861c74912801f004a2c1c2bf90f515c1007e013801e806b0d0c329865d1ade018a018d01102a2000a013c031004e00cc01b8035191e053c6458b1d0e2228cc5c9877f06320cc42288e3118ca05f463f8131059a321425291b52152232408580af019245dcb128c76806b009c019806b006200d458c8b170b520464084886311ee12c4377884305b61f1c2fe89db161602545718a33255a0724180409580d6009c01a8b190b5200cc58b811909620b6c2fe89db10c61bb42c687d50efe577402780c306be2c3201ac027006e00cc3ea871b00d600c40398095015216a4059803503de1dfcaee8331009e030c63384dd06be37d401f95b8818707bc0ba809f1b6e03046d1893b1b6a275a060c26904c217dc4eb40358166009c019803100e602540548037171a043401a81eb009e23541998c5f0642000a059c031004e01cc04a80a90b5207a4035886311ee12c451990a711921bbc376884305b602d405981c9018a16343e385fd13b603044948b8706420bfc0fe91b481831dfcaee8319009e0b1c8da40a983d200cc643870b03f2070c5c78843108a1dfc3b090a3063213dc8778e31039231cc63d81592c4a042c4694095804e00cc20540278062009c6468b1b00e607a404a8c89244a324438485a9255231d4200803918d90256013809519221c5c0188c8d163601cc5198b91091a09e464184a5214e232405781c9236a042c33c40958062009c6468b1b03d201cc4da89b10212218c47b84b1146616a401c81a30aba158437785b50b6e3f44421883f214e23245c882db0ec2207c41680af016a02cc06081c5039203140ad8c7d072a0ffc1e091f1145a320a035c031004e156c0268c8d163601ac64480950212324204ac02700e6323426d80f680d7009c0269225192200c458d80730afa32342ad8017054900c60138a8f008600cc5458119006201aa046d419009d01ae0138a8f006e2a440198a8b151a16a443188f709620b6c37786ed108617f42c687c7009a276c540813106420bfc00182af0666013a018c027151e00dc0198a8b0232010c546814f0b52218c37788f709620b6c0268843108a17f43e3887113b6174c54081310601) (ReplayFast.packedGroup 6 0xbc30c803b00f60a8403393270f121d6c04390351d9a41dc8368e67031e024c0028002812700bc16a80a71fca4fa47d9408780f6022c01d8067040e090c0018083814e1b0203dc03b040e013c03d8dcb2332014ca2f878c80f745f403d8fdb025101ee017804f00ce01ec00182430e7101ee017804f22fa081c03a8d6500f60b0c158407b846a3aea036c34d06961c0c0ef83fd2a322742029c37306ea45f409491971b6a01540298059013e182c1b4851c803b022c00e803b80da019c00193fd007600bc00d82070d523f7404d81852b5a081c30c8f5d2b5201c403a86bb0fb501de00f8043005603845b0874f0b7a21d44868921012d01d610386d4807701b40338003127a00ec103917d06ea4f4416e837300aa014c02c86a91fba026c4d68177035a1bfc0c992bb00ea0cbc21a82ec80eb081c027953700fd01c699b907680db517c121831900ce40d415b804f228601b4a0c806f81e2007c08d924b080a02fa036c31927fa24f401d87cd0dee506c35440698e224902028c80f082d00ae18c801f002216f438884e10faa04640038043018e486c8df802b10ea21ac3a7911d26ca03944459141047e093c251807b1d5900ae0088043003e001c08c8711243646fc97c802b0f621d3c1ee9364805700440218007003e1c4488092f90232486c8df84a3018e16f427087d51116450487f823f049e00ac137803f017500ae01280110086007c00381190e22486c02880210055014608c84e1006e0cc41548b3a8057046427082a916d50046012800700562d9c008831900a2013c18d80d9166d014618c81ba802300940158b670022013c19981ba802300ac0128b67006e2da438d8011003e001c02880030efe2bc41b1804d0ada454c813959480a300dc5b4804316a60cc459b80cf0f96211c02883c915e1014608c82cd25b62d6a015c011004a007c08c800700562b6c1448ac9006e014456e901100d20ccc1988a63009e2aac06787cb059a211c2738ace8057007c08c800700e600ac01b805100060cc40374051800e0c6419381bb009d00ae00f8011004a046427080071a4e2cf4099802b063206f407888d519d601445ef912d091e482c20b4051818e0dc408c816701ce1d1c20b402b8022138459e8025000e349c099801f00e604640b087632146105a008c0510c8200ac00f8119000e00dc38d8f9b00da00d4199804f00de2b74555804d0e16087c33f81cf1ef600445319493021e04bc5599627159d0046199804f006e2b741668acf067e2acc008809e80df105c8518845031a070c66d406d863200d2028c01f004a00ac003811915b6105c3a587c70e8e4474028880709c24a341c483f11a360e5415f82bd00bd014656d800701e20fa466c40358c82013438d8686805700945b3864109c200d402f802b081100d600f8043018e00945b38119000e01dc07290a3108a00dc38d8b6925b64a5c0268b5b15e20b34343402b804a2d9c00f80072c4a0e54adb812b03a62cdc02180c702321c6c02683790632081493c40258016007c08c8007004a0cb47489475108a428c20b8aab00562b0c01a8ac9251a56dc1c483b700bd00d6a3a8843103e1c3c1d98e31279652fc041805e80573a445559475107e201c88e8843111211b4196870f23960fc41c4928d159218ccb2a8e30804b002c328801f09c2001c012802b167a1f5c90980f1166e087c7b6402b804a010c003801f018e11a40058913122e1c3c08c80b92022210c41f884506520c5c40f8889223a428c02787d7034a4aac0728b53015e01c411d82470c66472c13d82750cca16fc2e08093016e2bc48968b690c0217fc3bc838f02f21cac222840f16b5009627084090632002c0218007003e031c234805f0ca213843ea8119004a2cf41ca95b71ce22cdc19a821f000200d413783730352093c13a87ad0f621f1c3a78d2301ca04ac03389dd074200ac0518046806b007c02180c700161c3c08c8007015e008407190e116d20814253812b12062d6a012c3190016010c003801f018e11a402f870f09c21f5408c80b9108620fc4228889223a428c95580e5015e019c012827b0dde19b42ad813e804b046410f823f166e4f2cadb8b52803b081c360400b8232007c2de80070aca13843ea86952ad64edc43a886b08da1d3c88e80432282222c9b28405049e08ec03d84a30faa3ab2003c0070016009c01a94cb00ea0092008c71b009a190433f817524d207bc4b5842f1069001e012800b0e12021c013803529961f5400e801114ee2df40f780512bba1c6c3bf804d2c5a013c00f8319181a0dc42de8131000e01b4012801f0b7a3034027865112ea25e438487d5075a305c72684dd06be09fc9449035186203bc7eb8f5f0b3e1694111927280a3021c01a8b7d0016004401381ff00a201bc7268a77004a1c2400f80ab024a0cbc46c8e4902761bdc92393448157009400f85bd182e0db402781550c9a30c2037c1ef14ee009438494cb0faa05d446a8e49003e013c23581bd25f2488c129886f015e081c13087c1059e09f44b54051806a009c008800b010e2df40ff8a7729961f54012806f00a201b6060806c80df07bc53b80250e12532c0928e4900de46bc62d801e80df057c7248125181a00943848c171c9a01bc35e85fd05da09f4a6087c910e24be400f406f8c6a00943848895040216f400f400b804e)) (q (ReplayFast.packedGroup 6 0xa841b9803d005601148aa89a3044e530a01bc2df04960a32015c03d077e0004015828f00ce00cc1988037000e012c29984cf081205fc1cb834715a101d6682800680970a84107804a80cf00f41df837500560004150833500ce4bf4130800f00ea058c0ee40758a6636e407f837c80cf0004147803d000e0a84134837506e6012c130806700ea3bfc23b834f044e1c9a03ac2a1066a01d49d58437224656dc150826b1b5901d6150802508021c9a033c007051e3412025c6cd00961acc7f482c7159a08fc6c6404b9bda08fc5698f84807b0dd4015828f000200f4033804b000e10bc3654067807a0dd41b9802b051e0004150800712ee0cd4215842f21a61b2c8ae93e5069e089ca8c403d86e60a3c00082a1007a00cc198800700ae47b4968805d844e102201ec37506e600ac14780010542001c19a8da300ae47b41df803d01fe03a201ec72f1e2a564c214834f21a60fec02e402b80020a84038806700e200041508269051e001c03a8331006e0984682843925fa14cc009802b2a5a423c9a784330c26512c01e940c8057331401584091dca32e203ac001051e01c403a86dd180e3d143d08f990832188c1bd894880eb001c1508cc504c234140129521126d01c6002828f2afa001a02bc0051be60e4494c82ad00ad0096573802515d5019e89580fc80af362c11f8e8080772d842b28b62803b00147a7809d1ea10006003804f0076015c1ba801d04ae0004170919700b218a2000c01d009e233c027803b00ae0dcc00e86a9009e0004137862700e90076002804f000200ec1b98071003a098c0d5933b10490076027801f00ce000413780af00fa24ec0d3816502ee331403b80051d123cb4797814b029a007419e4071809e000401d805706e601c4131808705a6020a043c04f000201d416a8083800a489c4124075809e0004197808b22fa24f417685350206020c002917d00ea10245078a17014a209203ac00508020262038c04f000200ec354826e805700ac0cf405ba20e0bb202bc057084100ee002804f0002016c002804f00760b84169800100e2368c6f98273253204541c540718076013c000826f008201f41b984d127e100ee002804f000200ec02dc0a72af900ee002804f065e0dd41b9800100760b54313805b12d61374abe405b800a013c000826f264a1084abe4055800a3c6a01dc03b00aa37b201dc04f000209bc027800105da0ccc197801f02ae00ea02ac005009e0bb40008db11b5e36ac6d98d9f0cba1adc2c284150c12157443d888113221f846d4832f01420d9a01dc8c701960e2c010803b000a3b9c789821f167500ee2f6865d16d500160768055040e001401d802f03cd01560038055000b01d4131800700b6027c016803b000a081c0439179012e3bc408a8f0080b701d4131805b009e00ec04d807d12d60bb43138070813701d402d804f264a108203ac05b000e013c103826f014e027c016800526f2449c10a80870f0e2164053803b000a081c8bc80971fda3bc2038c375065e0b3431c405b800e00ec0028207054201d4132826f013600b414c8071052608dc76f91f90a9a430c02d800f07a20dcc4d689a28137081c150807504ca09bc01d8005244e066a03ac03b2aa601d401682451d7d01d601d80051bda0b0c1558d8c80e300ec99a403d8dfa0e9a01dc0710076006c103803d01f601d41d2812704dd01d6038803b007a03ec426815706ea013c00d82070096026c03a93d92132049c003826f069a1c0c0028207118e10bc21681cb1e8a33148698202813f027c11b8504813f00148a44075800a1044003404b8ada012a01ec071009e01d4017803c80eb00ec0ab8071009e01d4003409b800a081c6f9800680e300ec00d82a105aa0b4c1978157000e0014103912702f61e1c3ee8ef1010e025c35b807106cd025e0028e05046e3e42043c00503ed01c619b9106807701c40438005040e00ec8a1877f000e026c04b8c108137041c1414097800a081c1d885871691021e0388125010d020e081846524a501c60028207010e450c0388097213200bc2b680070106304204bc08700e2450c0768005040e079404b804d132e51ac9ef87d708ee25dc003820323f237a40b986b70575025e10381e522861a14041c005040e25dc00380cd0b0e08bca92822a80e301c4041916d013501c646a80970106001c038932523f1025e076820704de4cec04b8283009a477c108801923f2026e0388006812f03b400380050425024e8b98d7b2a79021e103816f005e020a01dc04f00763acc1618ffa81070154003407b809a265a038c005040e40748948e3e80ab001410382b2807b081c6e5403b856e078a00ec371018e03ca002c007000a46641038093007600148cc808b002e0074a2f8070807700148cc803b040e517cac0401d840e00148cb805900aa00f48cc807b054245f449e91bd0f0e1f7400e945f0f1a0dd417082dd2b561adc1b3836b066e061412f922b2a4e060c283850f0e06240c1c0400580f6022c01d8207000a0bbc0418207010e024ea2f95ac810f00ec045801700f60a84002808728be081c89393270f0e1f7483c8e570dc601c2043c2070ab656acad6934b2b5201c432e86b7041a21e2002c03b040e118c03d82a10116005c01780050f1a395cad4807105aa1b0c01782072b0246f43c4875b21d900160458017040e) (q (ReplayFast.packedGroup 6 0x14b420191df005a097439e8ee2800b0014007800d005a005c179826f074a489c761400f800a003c03e804104c6003402580c306e6005c175935b27e24c940a2801d00c210240b6842b0dfe540a00eccc508560222007c01704de00140258082800b0014006802d00fe265c8ef837306ea09741828307001e098c03f843707720272007c00d002e09bc023803d052a1c7c1bf834d0a8e1c0a002c00d005a477c1b9800509b60e7c41a919101860dd4166843921ea013c13382850df6107a002c00f04c6003401681c10186265c8ef801726b60a7c19b834500aa01440028ec50061003e00b826f001a00b47818076801b003c00e8017001a4664003803f0f19007602d8007051e36741349143002e10247728036803308bc8f78409264a560c716400f802e016c007877f000e0064040809122fa11f4012801c8033016c007941b0df2001c0f7877f225a450c00b8019004606cc03c80271b3a09a482190930425009e117904904aa1022011c01900b6003ca0d86f9007605bc11780ab04d2410c0dc825528d10066007807104d200e43c1917703720a3c0119468801f016c0078081007e006401380a9006a001a013c05b001e0244040803f0032005c057802722fa009401ac5b305720152012c03f23f606cc0889653014d003e02d8019000e0a3c6ce803b0146003c2998261002e0efc012871b0d0e06840d780350c7e109486384b8804b006402d8007051e36741df803b0146004c1348d7922860984012917303a2459c02f88f90132045c05a4025800e367429983db00ce453447c80250132565a01dc00700b627bc09e830a803b010c09b92fa8033016c00f808d2286005c00c806b000e007401f8081002200ec09b87d7008616cc7c089190bb6054c10186df12f61aec0cf818f2845010e49e803f23f64ff42838210807700fc00392fb0f19007602d80070032007414788f900b2367200ec05b000e006400f9143123a367413480071af201ac04683bf022e00ac00380b50616304c0ec8709011e08f411d811b0242050a00cc01f00b602348a180170142021c045816f00a600e4003801900ba018c8b987170dba026c36b81b5012607840e881d50946029404f821d015a0f0400e8007002216f40218045111601a401d40438d16010c530832d0c7617cc56b4011800e004404a401da022007436f8b3d12f616f44458907007700ec090406380b6022c00c805d0122001c043808d2286005c03180751af2024405a81f50616065c35b881109b2063c042406380b60244147401980b605bc029808b2286005c00c871708ee1b5c0da86970312397c314401980b6450c046801f010e005c00c8007012235e405b80032b2a3acc0c7802b05820074021806300d22bba05bc00703ea0c2c60986b7032d02d60018eb320220074aca818f0dbd006602d914302de00e404580a1045608b400c85090aaa107c0c493ab22461672047c5bd06e24d14022888b0d62134c047402b800e03ac008802b0005016e00b800c807b0a8401e404f80b6013a059c2a1020d02c615080f8815f0a840de40ab85420d72002c005079902260028088814f0a8415340a58a16013a051c2a125f9005600a804e81431bcc027409f8d7e013a04ec2a10161026e0ed804e81330a8418f409785424632045c2e9009d021e9e9804e80f30a843974077800a209203ad49b009d01b60df804e80cf0a84a054061800a518202fc2a107d50176145804e80b30b64027405785ae013a029c219009d01460028eee80970b4c0274049800a3c3a01cc217009d00ce002824880630014794402b85462d8200ec0311d650006006808b000200e4019904e8003003400083750521000600092250055000600f801d00020a840248331235a00cc006817d00be012c25180b300e9012e00f8001054200740248331235a001c019800d02fa017c682827106c64d3c498893514be2eec45c8486809300340be801d00be00041308007009240d403c8dec8093001c02f82a104e20bdc03086030aca548470f401d803a0124264802a80930034662840a803b00342058005001a48940be803300be0dd41b98001054213c4024842f003a16a402a8f471ea6197417b404980be16a40028db11e9e3d1c7918e8f06c602f2015c40b001b00ac01f80010542012c8be800d024e014a006d17d059a0dcc150800d27a224ec02c81a7281a11e40c9400d927a00fc4eb917705fa06e4266837506e60a84137821124561fcc024800c809700ac00082a1237600ac354802b06ea0dcc01f8001054209bc025808322fa04e4a96830700da0faa025d17d007e0a8403f8ced060e54dc182806c808b07a4028402b80020a84015804511ca0dcc02e804b0bde04e4470404b800200ac025807d00ce09a402b800680cf0b3403e8373077e469c11881710612287451a8100808b00ac025807d04d2000403f81570089012e015837521ea012c1df800700ce410c518822f006d019e1df826108123b9411383991db63af2025c02b06ea43d41b9804b00ce021c091842f10fa425c03b4087a2ee011c3c1807780461022033c067024610bc8d3887c80cf011c8d38782809700ac1ba90f500020a8402583bf00ce102411383f902b9019e3658006809700ac1b980010542055c03f8123077e469c399817124fd01168f68006807b0a6c9b7402b8002) (ReplayFast.packedGroup 4 0x31fde000c00d82830001000e00683bd001a00bc0078003000a0034059809700f6013400b91430e76171c26580070fae11dc004820323f205cc4b086b71bd1000e00180052286003c006804d0ab6007c00380110016193c02b88f9002a01bc11d801c8017003c002800d023e450c00f804d0006004400391df0ab6005c009826f004200640b989611bd2244433086b71a6e002c20281f0803b16f4090888a802701342ad824f002605cc4888661003a02fc03a897a803b04848a040138a9a47e4116813707a1000e0028049001e007c1308005001a0134327805711f2450c01585bd000e0dc4816959b00a6000c8ef855b002e404408f8013001645cc38b86dd03c2074c22c835b09464edc34591872a3e0b92009d0110b7a152c001804d0ab60d24859886f10ea10ac3cd874f11ea00cc4bd821f00e60342005c00703e20824039811900161f14034400f801e0014006807b009a07cc0b7852d247e40b413080130162281417a81d703a600a200ac1d9000d003e00280a1001a0014026816f0c9e00e402982692b36477c03d9143002e0074052801500da024c1e5813b001d00760f984090872485c027843706fe11dc4eb841300c9003e8e09044800b00341de800d009a0034002826d247e004c327837508b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33219 : (runProg 6 (evenMask 217) (s33219,get4 s33219 0) p33219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6345 := (m.poolC false [20, 57] [30] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R Z7638 u94 94) u108 108),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4640 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2061 104),(R Z5230 u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2976,(R (R Z6844 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z166,Z3849,(R Z7843 u108 108),Z166⟩,⟨Z1239,(R (R Z4800 u72 72) u87 87),Z1239,Z1239⟩,⟨Z2318,(R (R Z5500 u87 87) u120 120),Z2318,Z2318⟩,⟨Z3119,Z7037,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z447 65),(R Z4076 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z4933 u76 76) u84 84),Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z5779,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z7221,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4243 u84 84) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6726 u108 108),Z2700,Z2700⟩,⟨Z3488,(R Z7350 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,Z7682,(R u65 Z28 65)⟩,⟨Z925,(R Z4700 u120 120),Z925,Z925⟩,⟨(R u106 Z2113 106),(R Z5271 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3007 106),Z6883,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1288,(R (R Z4823 u72 72) u120 120),Z1288,Z1288⟩,⟨Z2347,Z5531,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z7074,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4120 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1402,(R Z4967 u76 76),Z1402,Z1402⟩,⟨(R u49 Z2545 49),(R Z5857 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R Z7245 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z697,(R Z4346 u87 87),Z697,Z697⟩,⟨Z1809,(R Z5112 u120 120),Z1809,Z1809⟩,⟨(R u38 Z2756 38),Z6751,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3521,Z7396,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7727 u94 94),(R u65 Z66 65)⟩,⟨Z984,(R (R (R Z4736 u72 72) u76 76) u87 87),Z984,Z984⟩,⟨Z2198,(R Z5308 u84 84),Z2198,Z2198⟩,⟨(R u127 Z3050 127),(R (R Z6936 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,(R (R Z3992 u72 72) u87 87),Z300,Z300⟩,⟨Z1304,(R Z4879 u72 72),Z1304,Z1304⟩,⟨(R u106 Z2380 106),(R Z5584 u120 120),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3200,(R Z7127 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),Z4174,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R (R Z4999 u76 76) u120 120),Z1464,Z1464⟩,⟨(R u49 Z2606 49),(R (R Z6131 u34 34) u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3372,Z7281,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),Z4400,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z5156,Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z6775,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3566,Z7488,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R (R Z7747 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4763 u72 72),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2249,(R (R Z5440 u87 87) u120 120),Z2249,Z2249⟩,⟨Z3087,(R (R Z6995 u34 34) u98 98),Z3087,Z3087⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4044 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1330,(R (R Z4904 u76 76) u84 84),Z1330,Z1330⟩,⟨Z2454,Z5671,Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R (R Z7178 u34 34) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z590,(R Z4202 u84 84),Z590,Z590⟩,⟨Z1510,(R (R Z5051 u76 76) u120 120),Z1510,Z1510⟩,⟨Z2660,(R (R (R Z6551 u34 34) u98 98) u108 108),Z2660,Z2660⟩,⟨Z3434,(R (R Z7322 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z758,Z4468,Z758,Z758⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),Z5192,(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6819 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3604,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R Z7642 u94 94),(R u1 Z12 1)⟩,⟨Z878,Z4676,Z878,Z878⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5234 u84 84),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2988 u42 42),Z6857,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3860,Z7849,(R (R Z190 u72 72) u84 84)⟩,⟨Z1260,(R (R Z4808 u72 72) u87 87),Z1260,Z1260⟩,⟨Z2328,(R Z5504 u87 87),Z2328,Z2328⟩,⟨(R Z3123 u108 108),(R (R Z7043 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z455,(R Z4100 u76 76),Z455,Z455⟩,⟨Z1375,(R (R Z4952 u76 76) u87 87),Z1375,Z1375⟩,⟨(R u113 Z2531 113),Z5784,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z7225,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z679,(R Z4247 u84 84),Z679,Z679⟩,⟨Z1765,(R Z5092 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6730,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R (R Z7356 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,Z7687,(R u65 Z32 65)⟩,⟨Z963,(R Z4710 u120 120),Z963,Z963⟩,⟨(R u106 Z2168 106),(R Z5275 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3011 106),(R Z6896 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R Z4833 u72 72),Z1292,Z1292⟩,⟨Z2352,(R Z5563 u120 120),Z2352,Z2352⟩,⟨Z3175,Z7098,Z3175,Z3175⟩⟩,⟨⟨(R Z506 u76 76),(R Z4131 u87 87),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,(R Z4975 u76 76),Z1409,Z1409⟩,⟨(R u113 Z2568 113),Z5862,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R (R Z7249 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z708,(R Z4354 u87 87),Z708,Z708⟩,⟨Z1815,Z5123,Z1815,Z1815⟩,⟨(R u38 Z2767 38),Z6758,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3536,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R (R Z7733 u34 34) u98 98),Z88⟩,⟨(R Z992 u24 24),(R (R Z4741 u72 72) u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2214,(R Z5312 u84 84),Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R Z6971 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4002 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1308,(R (R Z4891 u72 72) u120 120),Z1308,Z1308⟩,⟨(R u106 Z2387 106),Z5594,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3209,(R (R (R Z7132 u34 34) u98 98) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z568,(R Z4180 u120 120),Z568,Z568⟩,⟨Z1471,(R Z5017 u76 76),Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R (R Z6255 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,(R Z7286 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R Z4410 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,(R Z5169 u120 120),Z1912,Z1912⟩,⟨(R (R Z2855 u87 87) u120 120),Z6781,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3577,Z7575,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R (R Z7758 u34 34) u98 98),Z146⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4770 u72 72) u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2259,(R Z5469 u87 87),Z2259,Z2259⟩,⟨Z3094,(R (R Z6999 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z406,(R Z4052 u76 76),Z406,Z406⟩,⟨(R Z1337 u94 94),(R Z4911 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2478 u40 40),Z5704,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3236 63),Z7186,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4215 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1525 u22 22),(R (R Z5055 u76 76) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2667,(R (R Z6563 u34 34) u98 98),Z2667,Z2667⟩,⟨Z3451,Z7331,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z763 15),Z4498,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,(R (R Z5212 u84 84) u87 87),Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z6827,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3644,(R (R Z7596 u34 34) u98 98),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R (R (R Z7647 u34 34) u98 98) u108 108),(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z4684 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2099,(R Z5245 u84 84),Z2099,Z2099⟩,⟨Z2992,Z6862,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z199 1),Z3866,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1267,(R (R Z4812 u72 72) u87 87),Z1267,Z1267⟩,⟨Z2338,(R Z5508 u87 87),Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z7052,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z480,(R Z4108 u76 76),Z480,Z480⟩,⟨(R Z1389 u95 95),(R (R Z4958 u76 76) u87 87),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2535 113),Z5788,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R Z7233 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,(R Z4314 u87 87),Z689,Z689⟩,⟨Z1789,(R Z5100 u87 87),Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3501,(R (R Z7360 u34 34) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R (R (R (R Z7692 u34 34) u94 94) u98 98) u108 108),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4718,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5299 u84 84),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3023 63),Z6914,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z249,Z3959,Z249,Z249⟩,⟨Z1296,(R Z4844 u72 72),Z1296,Z1296⟩,⟨(R u38 Z2362 38),Z5576,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3186,(R Z7107 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),Z4149,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1427 96),(R Z4985 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2574 113),Z5868,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3335,(R (R Z7254 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z718 u94 94),(R Z4361 u87 87),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1827,(R Z5135 u120 120),Z1827,Z1827⟩,⟨(R u86 Z2797 86),Z6762,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3542,(R (R Z7449 u34 34) u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z113,Z3769,(R (R Z7738 u34 34) u98 98),Z113⟩,⟨Z1037,(R (R Z4747 u72 72) u76 76),Z1037,Z1037⟩,⟨Z2235,(R Z5423 u87 87),Z2235,Z2235⟩,⟨Z3071,Z6979,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4028 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1316,(R Z4896 u72 72),Z1316,Z1316⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5626,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3217,(R (R Z7136 u34 34) u98 98),Z3217,Z3217⟩⟩,⟨⟨Z580,(R (R Z4193 u84 84) u87 87),Z580,Z580⟩,⟨Z1493,(R Z5043 u76 76),Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7291,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),Z4450,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5183,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u24 24),Z6790,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3591,(R (R Z7583 u94 94) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z153,Z3829,(R (R (R Z7762 u34 34) u98 98) u108 108),Z153⟩,⟨Z1141,(R (R Z4776 u72 72) u84 84),Z1141,Z1141⟩,⟨(R Z2263 u42 42),(R Z5484 u87 87),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3099,Z7010,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4062 u76 76) u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z4918 u76 76) u120 120),Z1341,Z1341⟩,⟨(R Z2503 u108 108),Z5763,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3245 63),(R Z7197 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4232 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5060 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2681,(R Z6683 u108 108),Z2681,Z2681⟩,⟨Z3456,Z7339,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z788 79),Z4508,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),(R (R Z5218 u84 84) u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6835 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3651,Z7622,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R (R Z7651 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u86 Z908 86),Z4692,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z2107 u42 42),(R (R Z5255 u84 84) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3002,(R Z6877 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,(R Z4818 u72 72),Z1283,Z1283⟩,⟨Z2342,Z5520,Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R Z7063 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4112 u76 76) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1394,(R (R (R Z4963 u76 76) u87 87) u120 120),Z1394,Z1394⟩,⟨(R u113 Z2540 113),Z5831,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z7237,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z693,(R Z4330 u87 87),Z693,Z693⟩,⟨Z1798,Z5107,Z1798,Z1798⟩,⟨(R u113 Z2745 113),Z6746,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3508,(R Z7389 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R (R (R Z7696 u34 34) u94 94) u98 98),(R u1 Z43 1)⟩,⟨Z974,(R Z4726 u120 120),Z974,Z974⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z5304 u84 84) u120 120),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z6922 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3980 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1300,(R (R Z4865 u72 72) u120 120),Z1300,Z1300⟩,⟨(R Z2371 u42 42),Z5580,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3196,Z7117,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),Z4160,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R Z4989 u76 76),Z1452,Z1452⟩,⟨(R u49 Z2595 49),(R Z5872 u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R Z7267 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z722 u94 94),(R Z4366 u87 87),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 Z1850 104),Z5152,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2811 63),Z6767,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3559,Z7453,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R (R Z4751 u72 72) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2240 u108 108),(R (R Z5428 u87 87) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3083,(R (R Z6987 u94 94) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z354,(R Z4036 u72 72),Z354,Z354⟩,⟨Z1323,(R Z4900 u72 72),Z1323,Z1323⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5650 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u94 94),Z7173,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z586,(R Z4197 u84 84),Z586,Z586⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5047 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2645,(R (R Z6535 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3417,(R (R Z7297 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R Z4460 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1933 38),(R Z5187 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6815,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3598,(R Z7587 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z161,Z3841,(R (R Z7767 u34 34) u98 98),Z161⟩,⟨(R Z1153 u24 24),(R (R (R Z4781 u72 72) u84 84) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2295,(R Z5495 u87 87),Z2295,Z2295⟩,⟨Z3110,(R Z7029 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),(R Z4068 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,(R (R Z4923 u76 76) u84 84),Z1357,Z1357⟩,⟨(R u49 Z2522 49),Z5775,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3250 127),(R Z7216 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4239 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5067 u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R (R Z2696 u84 84) u120 120),Z6715,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3463,(R (R (R Z7343 u34 34) u94 94) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4588,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),(R Z5222 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R (R Z6839 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3665,Z7632,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R Z7639 u94 94),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5231 u84 84),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z2978,(R (R Z6845 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z167,Z3854,(R Z7845 u108 108),Z167⟩,⟨Z1247,(R (R Z4803 u72 72) u87 87),Z1247,Z1247⟩,⟨Z2319,(R Z5501 u87 87),Z2319,Z2319⟩,⟨(R Z3120 u108 108),Z7040,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4084 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R Z5780 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7222 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z669,(R (R Z4244 u84 84) u120 120),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6727,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z7351 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,Z7683,(R u65 Z29 65)⟩,⟨Z935,Z4702,Z935,Z935⟩,⟨(R u106 Z2115 106),(R Z5272 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),Z6884,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1289,(R Z4824 u72 72),Z1289,Z1289⟩,⟨Z2348,Z5546,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z7095,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4122 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1403,(R Z4969 u76 76),Z1403,Z1403⟩,⟨(R u49 Z2546 49),Z5858,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,(R Z7246 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z702,(R Z4348 u87 87),Z702,Z702⟩,⟨Z1812,Z5113,Z1812,Z1812⟩,⟨(R u38 Z2761 38),Z6752,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3522,(R (R Z7413 u34 34) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7729 u94 94),(R u65 Z67 65)⟩,⟨Z985,(R (R Z4737 u72 72) u76 76),Z985,Z985⟩,⟨Z2204,(R Z5309 u84 84),Z2204,Z2204⟩,⟨(R u127 Z3051 127),(R Z6941 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3994 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1305,(R (R Z4880 u72 72) u120 120),Z1305,Z1305⟩,⟨(R u106 Z2381 106),(R Z5585 u120 120),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3201,(R (R Z7128 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),Z4175,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z5000 u76 76),Z1465,Z1465⟩,⟨(R u49 Z2610 49),Z6163,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z7283 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z731 15),Z4402,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1873 38),Z5166,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),Z6776,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3572,(R Z7567 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R (R (R Z7754 u34 34) u98 98) u108 108),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4765 u72 72) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2250,(R Z5441 u87 87),Z2250,Z2250⟩,⟨Z3091,(R (R (R Z6996 u34 34) u98 98) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4046 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1334,(R (R Z4906 u76 76) u87 87),Z1334,Z1334⟩,⟨(R Z2475 u40 40),Z5696,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3233 63),(R Z7183 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z591,(R Z4204 u84 84),Z591,Z591⟩,⟨Z1519,(R Z5052 u76 76),Z1519,Z1519⟩,⟨Z2664,(R (R Z6555 u34 34) u98 98),Z2664,Z2664⟩,⟨Z3436,Z7324,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z759 15),Z4490,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5208 u84 84) u87 87),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2921 49),(R Z6824 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3613,(R (R Z7593 u34 34) u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R (R Z7643 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z879,Z4678,Z879,Z879⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5237 u84 84),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2989 u42 42),(R Z6858 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3861,Z7850,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1262,(R (R Z4809 u72 72) u87 87),Z1262,Z1262⟩,⟨Z2329,(R Z5505 u87 87),Z2329,Z2329⟩,⟨Z3124,(R Z7048 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4102 u76 76),Z459,Z459⟩,⟨Z1376,(R (R Z4953 u76 76) u87 87),Z1376,Z1376⟩,⟨(R u113 Z2532 113),Z5785,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7226,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R Z4249 u84 84),Z682,Z682⟩,⟨Z1786,(R Z5094 u87 87),Z1786,Z1786⟩,⟨(R u113 Z2731 113),Z6731,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R (R (R Z7357 u34 34) u98 98) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R (R (R Z7688 u34 34) u94 94) u98 98),(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4712 u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u106 Z2169 106),(R Z5276 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,Z6901,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R (R Z4835 u72 72) u120 120),Z1293,Z1293⟩,⟨(R u38 Z2356 38),Z5565,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3177,Z7101,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,⟨Z1410,(R (R Z4976 u76 76) u120 120),Z1410,Z1410⟩,⟨(R u113 Z2569 113),(R Z5863 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R (R Z7251 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z710,(R Z4356 u87 87),Z710,Z710⟩,⟨Z1817,Z5125,Z1817,Z1817⟩,⟨(R u38 Z2770 38),(R Z6759 u108 108),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3538,(R Z7443 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R (R Z7735 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R Z995 u24 24),(R (R Z4743 u72 72) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2229,(R Z5418 u87 87),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R (R Z6972 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4012 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1310,(R Z4892 u72 72),Z1310,Z1310⟩,⟨Z2390,Z5596,Z2390,Z2390⟩,⟨Z3211,(R (R Z7133 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z569,Z4182,Z569,Z569⟩,⟨Z1490,(R (R Z5018 u76 76) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R (R Z6311 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,Z7287,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z737 15),Z4420,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1913,Z5171,Z1913,Z1913⟩,⟨Z2860,(R Z6782 u94 94),Z2860,Z2860⟩,⟨Z3578,Z7577,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z147,Z3826,(R (R (R Z7759 u34 34) u98 98) u108 108),Z147⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z4771 u72 72) u84 84),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2260,(R (R Z5470 u87 87) u120 120),Z2260,Z2260⟩,⟨Z3095,(R (R Z7000 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4054 u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,(R Z4915 u76 76),Z1338,Z1338⟩,⟨(R Z2479 u40 40),(R Z5705 u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3237 63),Z7187,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4216 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5056 u76 76),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2668,(R (R Z6567 u34 34) u98 98),Z2668,Z2668⟩,⟨Z3452,(R Z7332 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z765 15),Z4500,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1990,(R (R Z5214 u84 84) u87 87),Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3645,Z7604,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R (R Z7648 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z888,Z4686,Z888,Z888⟩,⟨Z2102,(R Z5246 u84 84),Z2102,Z2102⟩,⟨(R u106 Z2994 106),(R Z6869 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1268,(R Z4813 u72 72),Z1268,Z1268⟩,⟨Z2339,Z5509,Z2339,Z2339⟩,⟨(R u63 Z3137 63),Z7055,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4109 u76 76) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1390 u95 95),(R (R Z4960 u76 76) u87 87),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2536 113),Z5823,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),Z7234,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,(R Z4318 u87 87),Z690,Z690⟩,⟨Z1791,(R Z5101 u87 87),Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z6743 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3503,(R (R Z7361 u34 34) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R (R Z7693 u34 34) u94 94) u98 98),(R u1 Z38 1)⟩,⟨(R Z969 u87 87),Z4720,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z5300 u84 84) u120 120),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3024 63),Z6919,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z3974 u72 72) u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1297,(R (R Z4846 u72 72) u120 120),Z1297,Z1297⟩,⟨(R u38 Z2363 38),Z5577,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3190,(R (R Z7108 u34 34) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z519 15),Z4150,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1433 96),(R Z4986 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2576 113),(R Z5869 u120 120),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3341,(R (R Z7255 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z719,(R Z4362 u87 87),Z719,Z719⟩,⟨Z1828,Z5136,Z1828,Z1828⟩,⟨(R (R Z2800 u102 102) u120 120),Z6763,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3543,(R (R Z7450 u34 34) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R (R Z7739 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z1038,(R (R (R Z4748 u72 72) u76 76) u120 120),Z1038,Z1038⟩,⟨(R Z2236 u108 108),(R Z5425 u87 87),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3073,Z6980,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R Z4030 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1317,(R Z4897 u72 72),Z1317,Z1317⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5639,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,(R Z7163 u108 108),Z3220,Z3220⟩⟩,⟨⟨Z581,(R (R Z4194 u84 84) u87 87),Z581,Z581⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5044 u76 76) u120 120),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2634 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3405,Z7292,Z3405,Z3405⟩⟩,⟨⟨(R u79 Z743 79),Z4454,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R Z5184 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6792,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3593,(R Z7584 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z158,Z3830,(R (R Z7763 u34 34) u98 98),Z158⟩,⟨Z1142,(R (R Z4778 u72 72) u84 84),Z1142,Z1142⟩,⟨(R Z2264 u42 42),(R (R Z5485 u87 87) u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3101,Z7026,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4063 u76 76) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z4919 u76 76),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z5764,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z7199,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4234 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5061 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2687,Z6693,Z2687,Z2687⟩,⟨Z3458,Z7340,Z3458,Z3458⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4568,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2004 104),(R (R (R Z5219 u84 84) u87 87) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),(R Z6836 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3656,(R Z7626 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7678 u108 108),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),Z4693,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2108 u42 42),(R Z5256 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3003 106),Z6878,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1285,(R Z4820 u72 72),Z1285,Z1285⟩,⟨Z2343,Z5522,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z7064,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4114 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1396,(R (R Z4964 u76 76) u87 87),Z1396,Z1396⟩,⟨Z2541,(R Z5835 u120 120),Z2541,Z2541⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z694,(R Z4332 u87 87),Z694,Z694⟩,⟨Z1799,Z5109,Z1799,Z1799⟩,⟨Z2750,Z6747,Z2750,Z2750⟩,⟨Z3510,Z7392,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R Z7697 u94 94),(R u65 Z62 65)⟩,⟨Z978,Z4732,Z978,Z978⟩,⟨Z2189,(R Z5305 u84 84),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6927 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z3982 u72 72) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1301,(R Z4866 u72 72),Z1301,Z1301⟩,⟨(R u106 Z2375 106),(R Z5581 u120 120),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3197,(R (R (R Z7118 u34 34) u94 94) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4166,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,(R Z4990 u76 76),Z1454,Z1454⟩,⟨(R u49 Z2596 49),(R (R Z5991 u34 34) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩,⟨⟨(R Z723 u94 94),(R Z4368 u87 87),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 Z1851 104),Z5153,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2814 63),(R Z6768 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3560,Z7462,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7744 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R (R Z4753 u72 72) u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2241,(R Z5429 u87 87),Z2241,Z2241⟩,⟨Z3084,(R Z6989 u94 94),Z3084,Z3084⟩⟩,⟨⟨Z364,(R (R Z4038 u72 72) u120 120),Z364,Z364⟩,⟨Z1324,(R (R Z4901 u72 72) u120 120),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5651 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u94 94),Z7175,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z587,(R Z4198 u84 84),Z587,Z587⟩,⟨(R Z1499 u95 95),(R (R Z5048 u76 76) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2647,(R (R Z6539 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3418,Z7303,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),Z4462,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1934 38),Z5188,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2912,Z6816,Z2912,Z2912⟩,⟨Z3601,(R (R Z7588 u34 34) u98 98),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z163,Z3842,(R (R Z7768 u34 34) u98 98),Z163⟩,⟨(R Z1154 u24 24),(R (R Z4782 u72 72) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2313,(R (R Z5496 u87 87) u120 120),Z2313,Z2313⟩,⟨Z3112,(R Z7030 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z440 65),(R Z4070 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z4924 u76 76) u84 84),Z1362,Z1362⟩,⟨(R u49 Z2524 49),(R Z5776 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R (R Z7217 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4240 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,(R Z5068 u84 84),Z1659,Z1659⟩,⟨(R Z2697 u84 84),Z6719,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3464,(R Z7344 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2010 104),(R Z5223 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2961,(R (R Z6840 u34 34) u98 98),Z2961,Z2961⟩,⟨Z3666,(R (R (R Z7633 u34 34) u94 94) u98 98),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R Z7640 u94 94),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5232 u84 84) u120 120),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R Z2986 u42 42),(R (R Z6846 u34 34) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3858,(R Z7846 u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1248,(R (R Z4805 u72 72) u87 87),Z1248,Z1248⟩,⟨Z2326,(R Z5502 u87 87),Z2326,Z2326⟩,⟨(R Z3121 u108 108),Z7041,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4092 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z4935 u76 76) u84 84),Z1370,Z1370⟩,⟨(R u113 Z2529 113),Z5782,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z7223,Z3264,Z3264⟩⟩,⟨⟨Z671,(R Z4245 u84 84),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5088 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6728,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7352 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,Z7684,(R u65 Z30 65)⟩,⟨Z940,Z4704,Z940,Z940⟩,⟨Z2125,(R Z5273 u84 84),Z2125,Z2125⟩,⟨Z3009,Z6889,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,(R Z4825 u72 72),Z1290,Z1290⟩,⟨(R u38 Z2350 38),(R Z5548 u120 120),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),(R Z7096 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4123 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1404,(R Z4971 u76 76),Z1404,Z1404⟩,⟨(R u49 Z2548 49),Z5859,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z7247 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z704,(R Z4350 u87 87),Z704,Z704⟩,⟨Z1813,Z5114,Z1813,Z1813⟩,⟨Z2764,(R Z6753 u94 94),Z2764,Z2764⟩,⟨Z3524,(R (R Z7424 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R Z7730 u94 94),(R u65 Z69 65)⟩,⟨Z986,(R (R Z4738 u72 72) u76 76),Z986,Z986⟩,⟨Z2210,(R (R Z5310 u84 84) u120 120),Z2210,Z2210⟩,⟨(R u127 Z3056 127),(R (R Z6961 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3998 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1306,(R Z4889 u72 72),Z1306,Z1306⟩,⟨Z2384,Z5586,Z2384,Z2384⟩,⟨Z3203,(R (R Z7129 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R Z562 u76 76),Z4176,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1469,(R Z5013 u76 76),Z1469,Z1469⟩,⟨Z2619,(R (R Z6195 u34 34) u98 98),Z2619,Z2619⟩,⟨Z3380,(R Z7284 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4406,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z5167,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6777,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3574,(R (R Z7568 u34 34) u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R (R Z7756 u34 34) u98 98),Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4766 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2251,(R Z5442 u87 87),Z2251,Z2251⟩,⟨Z3092,(R (R Z6997 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4048 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1335 u94 94),(R Z4907 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2476 u40 40),Z5700,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3234 63),Z7184,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,(R Z4206 u84 84),Z618,Z618⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5053 u76 76),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2665,(R (R Z6557 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3437,Z7329,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),Z4492,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R Z5209 u84 84) u87 87),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3620,(R (R Z7594 u34 34) u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R (R Z7644 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R Z885 u22 22),Z4680,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2083,(R Z5243 u84 84),Z2083,Z2083⟩,⟨(R Z2990 u42 42),Z6860,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3862,Z7852,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1264,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1264,Z1264⟩,⟨Z2330,(R (R Z5506 u87 87) u120 120),Z2330,Z2330⟩,⟨(R u63 Z3125 63),Z7050,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z460,(R Z4104 u76 76),Z460,Z460⟩,⟨Z1377,(R (R Z4954 u76 76) u87 87),Z1377,Z1377⟩,⟨(R u113 Z2533 113),(R Z5786 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z7227 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z685,(R Z4250 u84 84),Z685,Z685⟩,⟨Z1787,(R Z5098 u87 87),Z1787,Z1787⟩,⟨(R u113 Z2732 113),Z6735,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R (R Z7358 u34 34) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R (R Z7689 u34 34) u94 94) u98 98),Z35⟩,⟨(R (R Z965 u84 84) u87 87),Z4714,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R u106 Z2172 106),(R (R Z5289 u84 84) u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3018,(R Z6906 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1294,(R Z4836 u72 72),Z1294,Z1294⟩,⟨(R u38 Z2357 38),Z5573,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3182,(R Z7102 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),Z4138,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,(R Z4978 u76 76),Z1414,Z1414⟩,⟨(R u113 Z2571 113),Z5865,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3327,(R (R (R Z7252 u34 34) u98 98) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z712,(R (R Z4358 u87 87) u120 120),Z712,Z712⟩,⟨Z1818,Z5128,Z1818,Z1818⟩,⟨(R Z2775 u22 22),Z6760,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3539,(R (R Z7445 u34 34) u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R (R (R Z7736 u34 34) u98 98) u108 108),(R u1 Z92 1)⟩,⟨(R Z996 u24 24),(R (R Z4745 u72 72) u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2230,(R Z5419 u87 87),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R Z6977 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4020 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1311,(R Z4894 u72 72),Z1311,Z1311⟩,⟨(R u106 Z2393 106),(R Z5614 u120 120),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3214,(R (R Z7134 u34 34) u98 98),Z3214,Z3214⟩⟩,⟨⟨Z578,Z4184,Z578,Z578⟩,⟨Z1491,(R Z5019 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2624 113),Z6345,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z7289,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z738 15),Z4422,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1917,Z5178,Z1917,Z1917⟩,⟨Z2870,(R (R Z6783 u34 34) u98 98),Z2870,Z2870⟩,⟨Z3579,(R (R (R Z7578 u34 34) u94 94) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z149,Z3827,(R (R (R Z7760 u34 34) u98 98) u108 108),Z149⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4772 u72 72) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2261,(R Z5471 u87 87),Z2261,Z2261⟩,⟨Z3096,Z7001,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4056 u76 76) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1339 u94 94),(R Z4916 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u104 Z2494 104),Z5707,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3238 63),(R Z7191 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4224 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5058 u84 84) u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2670,Z6667,Z2670,Z2670⟩,⟨Z3454,(R (R Z7333 u34 34) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z767 15),(R Z4502 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1999 u40 40),(R (R Z5216 u84 84) u87 87),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3647,Z7611,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R (R Z7649 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R Z889 u22 22),Z4688,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2104 u42 42),(R Z5248 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6875 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R Z4814 u72 72),Z1273,Z1273⟩,⟨Z2340,Z5517,Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R Z7057 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4110 u76 76) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1392 u95 95),(R (R Z4961 u76 76) u87 87),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2537 113),Z5824,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z7235,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,(R Z4320 u87 87),Z691,Z691⟩,⟨Z1796,Z5102,Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z6744,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,Z7371,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R (R Z7694 u34 34) u94 94) u98 98),(R u1 Z40 1)⟩,⟨Z972,(R Z4722 u120 120),Z972,Z972⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5301 u84 84),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6920,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z3976 u72 72) u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1298,(R Z4847 u72 72),Z1298,Z1298⟩,⟨Z2364,(R Z5578 u120 120),Z2364,Z2364⟩,⟨Z3194,Z7114,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),Z4151,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4987 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2593 u98 98),(R Z5870 u120 120),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3345,(R (R Z7256 u34 34) u98 98),Z3345,Z3345⟩⟩,⟨⟨(R Z720 u94 94),(R Z4363 u87 87),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1838,Z5149,Z1838,Z1838⟩,⟨Z2806,Z6764,Z2806,Z2806⟩,⟨Z3553,(R (R Z7451 u34 34) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R (R Z7740 u34 34) u98 98),(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R (R Z4749 u72 72) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2237 u108 108),(R Z5426 u87 87),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3075,Z6981,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z344 79),(R Z4032 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1318,(R (R Z4898 u72 72) u120 120),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5641,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,(R Z7164 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z583,(R (R Z4195 u84 84) u87 87),Z583,Z583⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5045 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2635 113),(R (R Z6455 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z7294,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),Z4456,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5185,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6807 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3595,(R Z7585 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z159,Z3831,(R (R Z7764 u34 34) u98 98),Z159⟩,⟨(R Z1150 u24 24),(R (R Z4779 u72 72) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2265 u42 42),(R Z5486 u87 87),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3106,(R Z7027 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z429,(R (R Z4064 u76 76) u87 87),Z429,Z429⟩,⟨Z1355,(R Z4920 u76 76),Z1355,Z1355⟩,⟨(R u49 Z2515 49),Z5767,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z7200,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4237 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5063 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2694 u120 120),Z6713,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3460,Z7341,Z3460,Z3460⟩⟩,⟨⟨Z811,Z4576,Z811,Z811⟩,⟨(R u104 Z2006 104),(R (R Z5220 u84 84) u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z6837 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3661,Z7629,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7679 u108 108),(R u65 Z26 65)⟩,⟨Z917,Z4696,Z917,Z917⟩,⟨(R u106 Z2110 106),(R Z5257 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3004,Z6881,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z225 65),Z3877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1286,(R Z4821 u72 72),Z1286,Z1286⟩,⟨Z2344,Z5528,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z7065,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,(R Z4116 u76 76),Z491,Z491⟩,⟨Z1397,(R (R Z4965 u76 76) u87 87),Z1397,Z1397⟩,⟨(R u49 Z2542 49),Z5853,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7243 u94 94) u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z695,(R Z4338 u87 87),Z695,Z695⟩,⟨Z1800,Z5110,Z1800,Z1800⟩,⟨Z2753,Z6748,Z2753,Z2753⟩,⟨Z3517,Z7393,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R (R Z7723 u94 94) u108 108),(R u65 Z63 65)⟩,⟨Z979,(R (R Z4733 u72 72) u76 76),Z979,Z979⟩,⟨Z2191,(R Z5306 u84 84),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z6928,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z3984 u72 72) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1302,(R Z4867 u72 72),Z1302,Z1302⟩,⟨Z2377,Z5582,Z2377,Z2377⟩,⟨Z3198,(R (R Z7123 u94 94) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,(R Z4996 u76 76),Z1455,Z1455⟩,⟨(R u49 Z2597 49),Z6023,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z7278 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),Z4370,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1863 104),(R Z5154 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),(R (R Z6769 u34 34) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3561,(R Z7482 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7745 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u86 Z1059 86),(R Z4754 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2247,(R Z5430 u87 87),Z2247,Z2247⟩,⟨Z3085,(R (R Z6992 u34 34) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4040 u72 72) u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1328,(R (R Z4902 u72 72) u120 120),Z1328,Z1328⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5652,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u94 94),Z7176,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z588,(R Z4199 u84 84),Z588,Z588⟩,⟨Z1506,(R Z5049 u76 76),Z1506,Z1506⟩,⟨Z2654,(R (R Z6545 u34 34) u98 98),Z2654,Z2654⟩,⟨Z3420,Z7304,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),Z4464,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),Z5189,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2914 49),Z6817,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3602,(R (R Z7589 u34 34) u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z164,Z3847,Z7774,Z164⟩,⟨Z1235,(R (R Z4783 u72 72) u84 84),Z1235,Z1235⟩,⟨Z2316,(R Z5497 u87 87),Z2316,Z2316⟩,⟨Z3115,Z7035,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z441 65),(R Z4072 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z4927 u76 76) u84 84),Z1363,Z1363⟩,⟨(R u113 Z2525 113),Z5777,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z7218,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4241 u84 84) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6720 u94 94),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,⟨Z3465,(R (R Z7348 u94 94) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4632,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2013 104),(R Z5225 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2965,(R (R Z6842 u34 34) u98 98),Z2965,Z2965⟩,⟨Z3670,(R Z7634 u94 94),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7641 u94 94),(R u1 Z9 1)⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5233 u84 84),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨Z2987,(R (R Z6847 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3859,(R Z7848 u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1259,(R (R Z4807 u72 72) u87 87),Z1259,Z1259⟩,⟨Z2327,(R (R Z5503 u87 87) u120 120),Z2327,Z2327⟩,⟨(R Z3122 u108 108),(R Z7042 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4098 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z4936 u76 76) u84 84),Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R Z5783 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z7224,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z677,(R Z4246 u84 84),Z677,Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5089 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6729,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,(R (R Z7354 u34 34) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7685,(R u65 Z31 65)⟩,⟨Z941,Z4708,Z941,Z941⟩,⟨Z2135,(R (R Z5274 u84 84) u120 120),Z2135,Z2135⟩,⟨(R u106 Z3010 106),(R (R Z6891 u34 34) u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R Z4832 u72 72),Z1291,Z1291⟩,⟨Z2351,Z5550,Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R (R Z7097 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4130 u87 87),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1408,(R Z4973 u76 76),Z1408,Z1408⟩,⟨(R u49 Z2550 49),(R Z5860 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3323,(R (R Z7248 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z706,(R Z4352 u87 87),Z706,Z706⟩,⟨Z1814,Z5117,Z1814,Z1814⟩,⟨(R u38 Z2765 38),(R (R Z6754 u34 34) u98 98),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3525,Z7430,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3762,(R Z7731 u94 94),(R Z87 u98 98)⟩,⟨Z990,(R (R Z4739 u72 72) u76 76),Z990,Z990⟩,⟨Z2212,(R (R Z5311 u84 84) u120 120),Z2212,Z2212⟩,⟨(R u127 Z3057 127),Z6970,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4000 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R Z4890 u72 72),Z1307,Z1307⟩,⟨(R u106 Z2386 106),Z5592,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3208,(R (R Z7131 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z567,(R Z4178 u120 120),Z567,Z567⟩,⟨Z1470,(R Z5015 u76 76),Z1470,Z1470⟩,⟨(R u113 Z2621 113),Z6243,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R Z7285 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),Z4408,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,Z5168,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6778,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3575,Z7574,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R (R Z7757 u34 34) u98 98),Z141⟩,⟨(R u86 Z1108 86),(R (R (R Z4769 u72 72) u84 84) u87 87),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2252,(R Z5450 u87 87),Z2252,Z2252⟩,⟨Z3093,(R (R Z6998 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4050 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1336 u94 94),(R Z4908 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2477,Z5703,Z2477,Z2477⟩,⟨(R u63 Z3235 63),Z7185,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4213 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z5054 u76 76) u120 120),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2666,(R (R Z6559 u34 34) u98 98),Z2666,Z2666⟩,⟨Z3439,Z7330,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z762 15),Z4496,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R (R Z5210 u84 84) u87 87),Z1977,Z1977⟩,⟨Z2935,Z6826,Z2935,Z2935⟩,⟨Z3642,(R (R Z7595 u34 34) u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R (R Z7646 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R Z886 u22 22),(R Z4682 u120 120),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2096,(R (R Z5244 u84 84) u120 120),Z2096,Z2096⟩,⟨(R Z2991 u42 42),Z6861,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1265,(R (R Z4811 u72 72) u87 87),Z1265,Z1265⟩,⟨Z2331,(R (R Z5507 u87 87) u120 120),Z2331,Z2331⟩,⟨(R u63 Z3127 63),Z7051,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R Z4106 u76 76),Z471,Z471⟩,⟨(R Z1388 u95 95),(R (R Z4956 u76 76) u87 87),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2534 113),(R Z5787 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R (R Z7228 u34 34) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,(R Z4251 u84 84),Z688,Z688⟩,⟨Z1788,(R (R Z5099 u87 87) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2733 113),(R Z6737 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R (R Z7359 u34 34) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R (R Z7691 u34 34) u94 94) u98 98),(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4716,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u106 Z2181 106),(R Z5291 u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3019 63),(R (R Z6907 u34 34) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1295,(R Z4837 u72 72),Z1295,Z1295⟩,⟨Z2358,(R Z5574 u120 120),Z2358,Z2358⟩,⟨Z3184,Z7104,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z517 15),Z4140,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1421 96),(R Z4979 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2572 113),(R Z5866 u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,(R (R Z7253 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z715,(R (R Z4360 u87 87) u120 120),Z715,Z715⟩,⟨Z1826,Z5134,Z1826,Z1826⟩,⟨(R u86 Z2788 86),Z6761,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3540,(R (R (R Z7448 u34 34) u98 98) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R (R Z7737 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z4746 u72 72) u76 76),Z1023,Z1023⟩,⟨Z2231,(R Z5421 u87 87),Z2231,Z2231⟩,⟨Z3068,Z6978,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),(R Z4026 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1312,(R (R Z4895 u72 72) u120 120),Z1312,Z1312⟩,⟨(R Z2398 u102 102),Z5616,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,(R (R Z7135 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨Z579,Z4188,Z579,Z579⟩,⟨Z1492,(R Z5020 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R (R Z6409 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7290,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),Z4448,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5179,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u40 40),Z6785,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3589,(R Z7580 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3828,(R (R (R Z7761 u34 34) u98 98) u108 108),Z152⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4774 u72 72) u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2262,(R Z5472 u87 87),Z2262,Z2262⟩,⟨Z3097,Z7008,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4061 u76 76) u87 87),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1340 u94 94),(R Z4917 u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2495 104),Z5762,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3241 63),(R (R Z7192 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4230 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5059 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2671,(R Z6681 u108 108),Z2671,Z2671⟩,⟨Z3455,(R Z7338 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4506,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2001 u40 40),(R (R Z5217 u84 84) u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3649,(R Z7618 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R (R Z7650 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u86 Z907 86),Z4690,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z2105 u42 42),(R Z5254 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3001 106),(R Z6876 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1282,(R Z4816 u72 72),Z1282,Z1282⟩,⟨Z2341,(R Z5518 u120 120),Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R (R Z7058 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4111 u76 76) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1393 u95 95),(R (R Z4962 u76 76) u87 87),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2538 113),(R Z5829 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7236,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z692,(R Z4322 u87 87),Z692,Z692⟩,⟨Z1797,Z5105,Z1797,Z1797⟩,⟨(R u113 Z2744 113),Z6745,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,Z7375,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,(R (R (R Z7695 u34 34) u94 94) u98 98),(R u1 Z41 1)⟩,⟨Z973,(R Z4724 u120 120),Z973,Z973⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5303 u84 84),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3031 63),(R Z6921 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3978 u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1299,(R Z4863 u72 72),Z1299,Z1299⟩,⟨(R u38 Z2368 38),Z5579,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3195,Z7115,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z529 15),Z4152,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1447,(R (R Z4988 u76 76) u120 120),Z1447,Z1447⟩,⟨Z2594,Z5871,Z2594,Z2594⟩,⟨Z3351,Z7262,Z3351,Z3351⟩⟩,⟨⟨(R Z721 u94 94),(R Z4364 u87 87),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1843 u40 40),Z5151,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 Z2808 63),Z6766,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3557,(R (R Z7452 u34 34) u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R (R Z7742 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R (R Z4750 u72 72) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2238 u108 108),(R Z5427 u87 87),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3079,(R (R (R Z6982 u34 34) u94 94) u98 98),Z3079,Z3079⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4034 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1322,(R Z4899 u72 72),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5648,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u94 94),(R Z7166 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z585,(R (R Z4196 u84 84) u87 87),Z585,Z585⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5046 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2636 113),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R Z7296 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z747 79),(R Z4458 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1932 38),Z5186,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6808 u34 34) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3596,(R Z7586 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z160,Z3832,(R (R Z7766 u34 34) u98 98),Z160⟩,⟨(R Z1151 u24 24),(R (R Z4780 u72 72) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2266 u42 42),(R Z5487 u87 87),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3108,(R Z7028 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z434 65),(R Z4066 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z4922 u76 76) u84 84) u87 87),Z1356,Z1356⟩,⟨(R u49 Z2518 49),Z5774,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z7215,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4238 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5065 u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6714,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3462,Z7342,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4580 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2007 104),(R (R Z5221 u84 84) u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z6838 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3663,Z7631,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7681 u108 108),(R u65 Z27 65)⟩,⟨Z922,(R Z4698 u120 120),Z922,Z922⟩,⟨(R u106 Z2112 106),(R Z5269 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3005 106),Z6882,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,(R Z4822 u72 72),Z1287,Z1287⟩,⟨Z2345,(R Z5529 u120 120),Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R (R Z7072 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4118 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,(R Z4966 u76 76),Z1398,Z1398⟩,⟨(R u49 Z2543 49),Z5856,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7244 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4340 u87 87),Z696,Z696⟩,⟨Z1808,Z5111,Z1808,Z1808⟩,⟨Z2755,Z6749,Z2755,Z2755⟩,⟨Z3519,Z7395,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R (R Z7726 u94 94) u108 108),(R u65 Z64 65)⟩,⟨Z980,(R (R (R Z4734 u72 72) u76 76) u84 84),Z980,Z980⟩,⟨Z2197,(R (R Z5307 u84 84) u120 120),Z2197,Z2197⟩,⟨(R u127 Z3049 127),Z6929,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3990 u72 72) u87 87),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1303,(R Z4877 u72 72),Z1303,Z1303⟩,⟨Z2378,Z5583,Z2378,Z2378⟩,⟨Z3199,(R Z7125 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,(R Z4998 u76 76),Z1456,Z1456⟩,⟨(R u49 Z2598 49),(R (R Z6063 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7280,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),Z4375,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5155,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z2821 63),(R Z6774 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3563,Z7487,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R (R Z7746 u34 34) u98 98),(R u65 Z128 65)⟩,⟨(R Z1075 u87 87),(R Z4758 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2248,(R Z5439 u87 87),Z2248,Z2248⟩,⟨Z3086,(R (R Z6993 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R Z375 u40 40),(R Z4042 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1329,(R Z4903 u72 72),Z1329,Z1329⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5669 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u94 94),(R Z7177 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z589,(R Z4200 u84 84),Z589,Z589⟩,⟨Z1507,(R Z5050 u76 76),Z1507,Z1507⟩,⟨Z2658,(R (R Z6547 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3432,(R Z7321 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4466,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R Z5190 u120 120),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨(R u49 Z2917 49),(R Z6818 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3603,(R (R Z7591 u34 34) u98 98),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z165,Z3848,Z7806,Z165⟩,⟨Z1236,(R (R Z4799 u72 72) u87 87),Z1236,Z1236⟩,⟨Z2317,(R Z5498 u87 87),Z2317,Z2317⟩,⟨(R Z3118 u108 108),Z7036,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4074 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z4931 u76 76) u84 84),Z1364,Z1364⟩,⟨(R u113 Z2526 113),Z5778,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7219,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4242 u84 84) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5070 u84 84) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2699 u84 84) u120 120),(R (R Z6721 u34 34) u98 98),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,⟨Z3467,(R Z7349 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4636,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,(R Z5227 u84 84),Z2029,Z2029⟩,⟨Z2966,(R (R (R Z6843 u34 34) u98 98) u108 108),Z2966,Z2966⟩,⟨Z3671,(R Z7637 u94 94),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33219 ok33219)
