import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s36661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 7748380189865518874644) (lf 57349)) (node (lf 303139) (lf 1135007169977434128) (lf 972878682367131704) (lf 303139)) (node (lf 5302214727) (lf 9298086856935755857978) (lf 5302214727) (lf 5302214727)) (node (lf 1126035163082014898) (lf 972888583004946506) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5033271307) (lf 138551552344080) (lf 828753594659684388) (lf 5033271307)) (node (lf 16308986035) (lf 9150404799263056248856) (lf 7969939304621831503942) (lf 16308986035)) (node (lf 1108004270019068102) (lf 1135026966556016730) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 1062930883167813640) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 981884785264377910) (lf 990907372917112868) (lf 15944596496403)) (node (lf 103916399648939) (lf 837755300114546716) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 1044943972181000200) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 13691805808) (lf 8117459198623085019178) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 138551887888430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 882810541465698342) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 7231925394598193938444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3375481) (lf 6936804515414115024916) (lf 1204359)) (node (lf 10847144907794593103878) (lf 119860189937680) (lf 8560181066288524214332) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 136353133035584) (lf 6107619411) (lf 6107619411)) (node (lf 16712130803) (lf 115456506216511) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559941) (lf 963877532842246168) (lf 1062942977795899428) (lf 15944059559941)) (node (lf 31339772796951) (lf 1134990677303099416) (lf 945866980207509578) (lf 31339772796951)) (node (lf 16711885001) (lf 9298276023513268551766) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 972868784883023880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 765703203903062054) (lf 5838921751)) (node (lf 1423172670715281436) (lf 1117002669220626460) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7315726437) (lf 105012756643852) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 118755041148936) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 1135024766928781398) (lf 1044928579823796266) (lf 85837127663781805736230924)) (node (lf 119310502125765) (lf 1135043453861691438) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 1044928579018416170) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 8560136003903971360780) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 846758101591228436) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 1135043453861691408) (lf 990895279899902012) (lf 10994736881380117200906)) (node (lf 6241804357) (lf 1135043453861691456) (lf 6241804357) (lf 6241804357)) (node (lf 66528305946681) (lf 1062977062656868447) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 1062950674377408548) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 927825093638864920) (lf 8707854113463434182744) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 105014500835336) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 974943) (lf 945853783786012680) (lf 974943) (lf 974943))) (node (node (lf 31337759285257) (lf 119857706909760) (lf 8707745999584586399782) (lf 31337759285257)) (node (lf 516143) (lf 1116978477548830748) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1044940126843371540) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 7969660049559096819724) (lf 3522847) (lf 3522847))) (node (node (lf 270363) (lf 109961363521552) (lf 909824989048946738) (lf 270363)) (node (lf 120410416455883) (lf 981894682144096310) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127590605) (lf 882810542942093372) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260753) (lf 909804098328018956) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355835527) (lf 107214597963792) (lf 7969939277134040809492) (lf 13355835527)) (node (lf 61026049810471) (lf 109961363701784) (lf 8707809066472044118084) (lf 61026049810471)) (node (lf 12544200349672228290580) (lf 119860190117978) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2056315) (lf 990868890009567240) (lf 2056315) (lf 2056315))) (node (node (lf 3422740499) (lf 113260637044782) (lf 1044942872669356068) (lf 3422740499)) (node (lf 12416639129) (lf 112160655392796) (lf 12416639129) (lf 12416639129)) (node (lf 1135028616763637916) (lf 120952655151112) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 945859281344233480) (lf 8658067569) (lf 8658067569))) (node (node (lf 972878685320454292) (lf 119860190797914) (lf 7231952432688632627242) (lf 972878685320454292)) (node (lf 1663171) (lf 102262098051118) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 111063492804644) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 1062926485121433612) (lf 3440943) (lf 3440943))) (node (node (lf 1564827) (lf 85769423388688) (lf 7748515317645549535288) (lf 1564827)) (node (lf 130305886871749) (lf 112162668806202) (lf 130305886871749) (lf 130305886871749)) (node (lf 70926084186217) (lf 990899676537126980) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391835) (lf 765693303332306964) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 90119) (lf 3244397) (lf 6789167512429386874900) (lf 90119)) (node (lf 1368227) (lf 981886979388424208) (lf 1044936276405190712) (lf 1368227)) (node (lf 131405532717199) (lf 9298276008120105762874) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389599349) (lf 1044946171204460618) (lf 8389599349) (lf 8389599349))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 945847186716147748) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 918836588765986840) (lf 945864781184254022) (lf 8929061901273685835922)) (node (lf 1108003719927611542) (lf 9150548944137946316878) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889558125) (lf 101158828146696) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 1135007172595253302) (lf 990910671452045348) (lf 10537312403)) (node (lf 102816351084699) (lf 112160655540252) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 909832137485139980) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 972888576092618760) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 138552156905596) (lf 8560199070791429079082) (lf 18143888187405)) (node (lf 113812943986823) (lf 136353133035566) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 990896932522786854) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 801717707270930444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3539321) (lf 7969822183543728963604) (lf 1335435)) (node (lf 15503515783) (lf 117661435084816) (lf 8707773033276978577468) (lf 15503515783)) (node (lf 102158438020456222074355730) (lf 113257214492736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 990910671653404760) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930122) (lf 1116999920173121560) (lf 945853783786012708) (lf 1206980094371930122)) (node (lf 65424767508503) (lf 981894680130830360) (lf 990902976481296458) (lf 65424767508503)) (node (lf 1794139) (lf 105013293342740) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 828755793682972680) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14429659287) (lf 1135009369000796218) (lf 6936804525309719674918) (lf 14429659287)) (node (lf 1548475) (lf 112160655933468) (lf 1548475) (lf 1548475)) (node (lf 7852630117) (lf 860278798225293332) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 1062977062656868360) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 1135026963804553306) (lf 8117414167024857743410) (lf 88521223348365)) (node (lf 118760746303684) (lf 7896044233139708969014) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 846774592856358962) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 7453367388276404027404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 10939293712) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 1053944578863022218) (lf 702645109048705048) (lf 7969885260326791331908) (lf 1053944578863022218)) (node (lf 5570600981) (lf 13691846768) (lf 5570600981) (lf 5570600981)) (node (lf 113643749955258445145505848) (lf 129755190820972) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 89620667564060) (lf 909830483788398628) (lf 13892706443)) (node (lf 1515577) (lf 963853890657894424) (lf 1062968267100749912) (lf 1515577)) (node (lf 8389369947) (lf 107756703440904) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 97864319909896) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846089) (lf 136350381572160) (lf 7969939287029645459494) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 109963377033262) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798631) (lf 1062930883168428052) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 666609718449569804) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 981868287690473488) (lf 8707908135768241799218) (lf 221199)) (node (lf 120410282221707) (lf 963882482657837110) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135037413930598604) (lf 1044940129527726140) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3277139) (lf 8707809035685718540300) (lf 3277139) (lf 3277139)))) (node (node (node (lf 891803995751956615) (lf 13423108112) (lf 945837293393559572) (lf 891803995751956615)) (node (lf 11142328850567594819598) (lf 981868287690653720) (lf 8707836088069808390212) (lf 11142328850567594819598)) (node (lf 65426780905495) (lf 138551887888496) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255266875) (lf 81366276538376) (lf 8255266875) (lf 8255266875))) (node (node (lf 82814444134824463330082835) (lf 138549404860462) (lf 972886377069330468) (lf 82814444134824463330082835)) (node (lf 16711622809) (lf 1116978477548290076) (lf 16711622809) (lf 16711622809)) (node (lf 17248788697) (lf 129749620613128) (lf 17248788697) (lf 17248788697)) (node (lf 8657969217) (lf 1062952873400696840) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644179) (lf 136352865214584) (lf 7231970447087142141994) (lf 3959644179)) (node (lf 125907840344261) (lf 13690732590) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621357445551800420) (lf 118760074313764) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162419) (lf 7231871351402665394188) (lf 3162419) (lf 3162419))) (node (node (lf 855771900466610318) (lf 102258474074128) (lf 8707746009480191049784) (lf 855771900466610318)) (node (lf 130305886871693) (lf 1116994970222854202) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132323242088) (lf 1062957271447494724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539291) (lf 882786895388770324) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7969759133148945661972) (lf 548883)) (node (lf 160535408844834) (lf 117653516058640) (lf 7748515319844572790844) (lf 160535408844834)) (node (lf 130855776862350) (lf 119860189937728) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121147507) (lf 111058459811914) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 107212584779800) (lf 91267250044964) (lf 11476787339)) (node (lf 12685090965) (lf 9297996766251510611992) (lf 990900777458040902) (lf 12685090965)) (node (lf 66526426882073) (lf 1117005965339525198) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366077) (lf 111055640756232) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 702645114753925252) (lf 109963646361658) (lf 1044956066809085988) (lf 702645114753925252)) (node (lf 9224227824150620029082) (lf 85769423683612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 972882532268441612) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 111058459639816) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 981897981551394894) (lf 8560235099588448108586) (lf 51129237020685)) (node (lf 127008023109831) (lf 981902372551442478) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266859) (lf 91267250511910) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 7969822179145682452492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 828743703081713684) (lf 7158066364012550996100)) (node (lf 1908921) (lf 963883575726948368) (lf 8560235109484052758588) (lf 1908921)) (node (lf 1089990970954113218) (lf 117655261069376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 1062968266563772504) (lf 16577650871) (lf 16577650871))) (node (node (lf 13758472331) (lf 878301993364799516) (lf 846777889042399268) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 927853683625541656) (lf 8117540285406610391122) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 127556167467103) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060608667254972) (lf 945849385739436040) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14429642887) (lf 13690732579) (lf 8117414160427787976742) (lf 14429642887)) (node (lf 16980091067) (lf 8043708243428550230044) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 882810540257738772) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 6124985642184786214924) (lf 3440925) (lf 3440925))) (node (node (lf 121506572181645) (lf 138549404860528) (lf 7969876243231931924530) (lf 121506572181645)) (node (lf 127557845983428) (lf 112162400370742) (lf 127557845983428) (lf 127557845983428)) (node (lf 13429788193594314408036) (lf 972882534818578482) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 8560172032700990390284) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 10939662403) (lf 882786898610257940) (lf 1105927)) (node (lf 12684976269) (lf 7895909108658213191704) (lf 891820486144081988) (lf 12684976269)) (node (lf 6241853461) (lf 981897981886939214) (lf 6241853461) (lf 6241853461)) (node (lf 141303956054201) (lf 747674506507681800) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1140973581) (lf 107214597963822) (lf 1044938474622779428) (lf 1140973581)) (node (lf 66524816023577) (lf 9298140881439586730008) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846287716380) (lf 108858027065352) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056431) (lf 945857082320945160) (lf 2056431) (lf 2056431))) (node (node (lf 119307280507029) (lf 138551552344128) (lf 8560280133385698639910) (lf 119307280507029)) (node (lf 11806492703664705568800) (lf 100063074762798) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 105014769303588) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 828739301008506892) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 85764994203664) (lf 7305757431078695960632) (lf 778263)) (node (lf 129206509461643) (lf 8043708257722201391158) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 891820491177246788) (lf 7584211023) (lf 7584211023)) (node (lf 3359063) (lf 972854493111320588) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188959098322862084) (lf 113260637044752) (lf 972858891157831700) (lf 1188959098322862084)) (node (lf 11289920815357227327522) (lf 6863008534118911098904) (lf 990899677946413124) (lf 11289920815357227327522)) (node (lf 103367511432038939215052822) (lf 1117005970976735310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 846758097832804360) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 107214598045750) (lf 108859436351524) (lf 14161191059)) (node (lf 67624059232299) (lf 918834390011133980) (lf 67624059232299) (lf 67624059232299)) (node (lf 140752254075040) (lf 666609717040283660) (lf 140752254075040) (lf 140752254075040)) (node (lf 3162371) (lf 972885277557686280) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 113263389204558) (lf 7305793452179133595690) (lf 10537361555)) (node (lf 1026932878649893058) (lf 7516717102) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835915977) (lf 127556167467044) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326259) (lf 8707610877302113878028) (lf 3326259) (lf 3326259))) (node (node (lf 4362346525) (lf 119852807602192) (lf 891813889074315320) (lf 4362346525)) (node (lf 130306960629901) (lf 1135017069743407162) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986896947) (lf 909835982755938374) (lf 7986896947) (lf 7986896947)) (node (lf 3162467) (lf 972858889278357524) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 6936777493816350752788) (lf 1204357)) (node (lf 1368103) (lf 138546787123216) (lf 8707746011679214305340) (lf 1368103)) (node (lf 22549217296) (lf 113263388508224) (lf 22549217296) (lf 22549217296)) (node (lf 7986896983) (lf 1044950575089516626) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624500363) (lf 112163273506840) (lf 945849385739436068) (lf 13624500363)) (node (lf 12617924756) (lf 963853888912883736) (lf 7969939306820854759498) (lf 12617924756)) (node (lf 16711885015) (lf 9150566962934502342742) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419772) (lf 127550328438792) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 927843788759089210) (lf 127551134302244) (lf 3691192343)) (node (lf 35738222026781) (lf 927851484870721564) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1044940126306500620) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 1062964968028782600) (lf 3293453) (lf 3293453))) (node (node (lf 85837127537679366701088780) (lf 1135020368882270286) (lf 972870985785737258) (lf 85837127537679366701088780)) (node (lf 7896134315035445444742) (lf 119854284357678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 891817740988891178) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 7231970430594467725324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7969840197942238478356) (lf 2483101701)) (node (lf 58827831894059) (lf 1135024762163740688) (lf 8707836083671761879100) (lf 58827831894059)) (node (lf 6241853523) (lf 1117012562409111616) (lf 6241853523) (lf 6241853523)) (node (lf 66528440393785) (lf 1044956066809110620) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13758603405) (lf 109964250284060) (lf 945857082320945188) (lf 13758603405)) (node (lf 101717107957911) (lf 1117004867975446552) (lf 990907374527807570) (lf 101717107957911)) (node (lf 138003542139083) (lf 105013292728328) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 93466273333256) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 113260637044800) (lf 7748515307749944885286) (lf 13745439023113)) (node (lf 1564735) (lf 963856089681149980) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 945837291984273428) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 7231790286609372577804) (lf 3408159) (lf 3408159))) (node (node (lf 8117414157133615939732) (lf 83565970915344) (lf 882803391284674610) (lf 8117414157133615939732)) (node (lf 12175256455500754599946) (lf 1116992771199598646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 882810542673657912) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342667) (lf 8560181039900245147660) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 107212852920336) (lf 7748542319452104507412) (lf 4764803079)) (node (lf 1941645) (lf 9297861658262689251352) (lf 909834884653596740) (lf 1941645)) (node (lf 7852499013) (lf 981902379933450326) (lf 7852499013) (lf 7852499013)) (node (lf 1153058410315055288) (lf 882782497342062600) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1204243) (lf 13086752814) (lf 909834881834975268) (lf 1204243)) (node (lf 1405189058732695576) (lf 819740897712652316) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510733389981) (lf 115455096930312) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958079) (lf 1062950674377408520) (lf 1958079) (lf 1958079))) (node (node (lf 972865490711134356) (lf 113263120769102) (lf 1062940779310055462) (lf 972865490711134356)) (node (lf 614467) (lf 109963645501486) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 107764957872164) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 945832893064970252) (lf 3244331) (lf 3244331))) (node (node (lf 1319055) (lf 109961631989776) (lf 8117414170323392626744) (lf 1319055)) (node (lf 8634004080183119200394) (lf 1116992771199991862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 945863686705791044) (lf 16040911055) (lf 16040911055)) (node (lf 3539287) (lf 8707908114877520871436) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1138699) (lf 13087146000) (lf 8707908119275567382548) (lf 1138699)) (node (lf 12550856883) (lf 7600878297068635340824) (lf 7748542346939895201862) (lf 12550856883)) (node (lf 135804250415303) (lf 1117010369023246422) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 945837291111350280) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 112163273752630) (lf 1044946171204288548) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 9297978754052024352796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 860280996711710732) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 107759924707336) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 119860458971226) (lf 8560172049193664806954) (lf 12550627475)) (node (lf 1026932878448541828) (lf 117661166649390) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016101) (lf 12818743332) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 8560054939110678544396) (lf 3506487) (lf 3506487))) (node (node (lf 10805813401) (lf 109963377033232) (lf 945857084602859576) (lf 10805813401)) (node (lf 1062970472097464460) (lf 112162669199418) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 1062958376529264710) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 81371645378580) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 7969741118750436147220) (lf 90117)) (node (lf 319523) (lf 102258876825616) (lf 8707854095871248138296) (lf 319523)) (node (lf 7449731147) (lf 9298122885732774887482) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867123) (lf 972888576562495562) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2885902347) (lf 878287699444989976) (lf 846767993437601828) (lf 2885902347)) (node (lf 16308920467) (lf 9297978751853001097240) (lf 8117513257211776352326) (lf 16308920467)) (node (lf 972895731106496662) (lf 136353133035632) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727732084845) (lf 81371645247496) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946361877) (lf 100066497790006) (lf 1044950569250865188) (lf 1946361877)) (node (lf 103916399648923) (lf 9150422815860589019164) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 882782499154460684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1062958370958917640) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 136353133387896) (lf 8707755008982864412714) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 113263388508206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 891817740720455718) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 7305712370893166362636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3424633) (lf 7231952420594004721684) (lf 1335431)) (node (lf 10847144912192639614982) (lf 13422690320) (lf 8707755018878469062716) (lf 10847144912192639614982)) (node (lf 5839151123) (lf 138552156323904) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 115461539659858) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 981874339165716504) (lf 93466273333284) (lf 9887580933094851559428)) (node (lf 65424767508531) (lf 112163609051160) (lf 8707836091368343273546) (lf 65424767508531)) (node (lf 14564270233) (lf 1117012562409291866) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180253) (lf 1044926379994693640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893331) (lf 102265521045562) (lf 6936777503711955402790) (lf 10268893331)) (node (lf 1423205656265465914) (lf 1135017067730141212) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852597349) (lf 76973599350796) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 1044956066809085960) (lf 3375385) (lf 3375385))) (node (node (lf 86322065875085) (lf 119857707090010) (lf 1062942978333311018) (lf 86322065875085)) (node (lf 128106595147973) (lf 837769590544482358) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 1062954526829281322) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 8707709956493916209164) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 12550758539) (lf 702645107840745496) (lf 8707908141265799938108) (lf 12550758539)) (node (lf 7852499027) (lf 113263389507662) (lf 7852499027) (lf 7852499027)) (node (lf 66527500640313) (lf 127551134302271) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301739535) (lf 963877533110681628) (lf 101162854842404) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 9150512885654113337368) (lf 990910673062690904) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 105014769303560) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 909407) (lf 990889780730806280) (lf 909407) (lf 909407))) (node (node (lf 48929945329673) (lf 119859854393408) (lf 882796794214907942) (lf 48929945329673)) (node (lf 1564859) (lf 1134992876326748188) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1044916484390510612) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 8117234002149041668108) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 112160386777104) (lf 8707836078174203740210) (lf 270351)) (node (lf 129206509478091) (lf 109963377508406) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980484325) (lf 882808887433527356) (lf 16980484325) (lf 16980484325)) (node (lf 3293521) (lf 7969939272735994298380) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208417415) (lf 102265520603152) (lf 8117513229723985657876) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 112160386957336) (lf 945863681672626244) (lf 11142112669538808283150)) (node (lf 12544308438262711205908) (lf 1117012567778066522) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389615707) (lf 1044912086343319560) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422773267) (lf 113262784528430) (lf 1062957271447273508) (lf 3422773267)) (node (lf 16711622839) (lf 927827290380156956) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 127556167467016) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 972880879511109640) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 13423370352) (lf 7748461266753439596586) (lf 1269787)) (node (lf 1728707) (lf 1116994970222805038) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 111057050353700) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 76973598867468) (lf 3457327) (lf 3457327))) (node (node (lf 1237135) (lf 1116978477548142608) (lf 7969876246530466807864) (lf 1237135)) (node (lf 112713566560397) (lf 927843783054721082) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194665) (lf 1044942878508122180) (lf 7584194665) (lf 7584194665)) (node (lf 3440987) (lf 801722100888141844) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3260781) (lf 6936741465019331723284) (lf 155655)) (node (lf 1400995) (lf 1135009369000722448) (lf 1062950674914705464) (lf 1400995)) (node (lf 130855776895174) (lf 13691846720) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121131109) (lf 1062960575552520266) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403029131) (lf 837759151089598488) (lf 972868784883023908) (lf 10403029131)) (node (lf 12685090995) (lf 7600896311467144855576) (lf 972886378948526150) (lf 12685090995)) (node (lf 1777753) (lf 9298122896727891165262) (lf 1777753) (lf 1777753)) (node (lf 70926889558077) (lf 103358119837704) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537345173) (lf 1135014320695902262) (lf 1044953867785797668) (lf 10537345173)) (node (lf 138001260109995) (lf 927827290380304412) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 909804096918732812) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 990902974870536200) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 963883580894396494) (lf 8707773023381373927466) (lf 33537319477269)) (node (lf 127008023060679) (lf 138552156323886) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960523) (lf 1044940128051331110) (lf 7449960523) (lf 7449960523)) (node (lf 3277117) (lf 6936804511016068513804) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8117396136133673811988) (lf 1597579)) (node (lf 1035927981061849222) (lf 119860458373136) (lf 909830486607085628) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 1117005965339246656) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 1044953873624399960) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 1135014318682636312) (lf 972875381952888868) (lf 1206980094170578948)) (node (lf 30239992635415) (lf 109961364242456) (lf 8707908148962381332554) (lf 30239992635415)) (node (lf 51133398278219) (lf 107764958093380) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 846770192460890120) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159251) (lf 1135014320964337722) (lf 7969822193439333613606) (lf 12282159251)) (node (lf 12685107357) (lf 1117004868243882012) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 860280997248581652) (lf 7315693637) (lf 7315693637)) (node (lf 3277083) (lf 127551134302216) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 8560136024794692288562) (lf 121506840682645)) (node (lf 127556839325892) (lf 9150422830154240180278) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930667) (lf 882810542271004722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 7748515293456293724172) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 89620667195420) (lf 8117450179329202356244) (lf 13221601413)) (node (lf 1548459) (lf 900805697581842456) (lf 8117459212916736180292) (lf 1548459)) (node (lf 7852417045) (lf 136353133691000) (lf 7852417045) (lf 7852417045)) (node (lf 136905775456473) (lf 129750157590623) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892706439) (lf 1116999920441557020) (lf 945859281344233508) (lf 13892706439)) (node (lf 35737953558553) (lf 9150548914451132366872) (lf 8707908158857985982556) (lf 35737953558553)) (node (lf 6241869853) (lf 107764957872136) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 846777889042399240) (lf 2105583) (lf 2105583))) (node (node (lf 84628054144109948558278664) (lf 136347495456832) (lf 945847188998209574) (lf 84628054144109948558278664)) (node (lf 11806492703664705601592) (lf 112162400288814) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 105013293514772) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 747674506507878412) (lf 3309861) (lf 3309861))) (node (node (lf 516123) (lf 83570400100368) (lf 1044932977870307378) (lf 516123)) (node (lf 129206375243915) (lf 1117004869988712502) (lf 129206375243915) (lf 129206375243915)) (node (lf 1957999) (lf 1044938474623066172) (lf 1957999) (lf 1957999)) (node (lf 3391829) (lf 945832895347048460) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13745036271623) (lf 13423370256) (lf 8117540251321749930004) (lf 13745036271623)) (node (lf 1466419) (lf 83570400280600) (lf 972885279436898372) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1135043458961997944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 747678904554258440) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 138551552344110) (lf 990900775847247908) (lf 10134659219)) (node (lf 1531963) (lf 1134992876326207516) (lf 1531963) (lf 1531963)) (node (lf 14832836769) (lf 12818743304) (lf 14832836769) (lf 14832836769)) (node (lf 17249050873) (lf 103361878130696) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644171) (lf 138551888207996) (lf 7453331375972059414570) (lf 3959644171)) (node (lf 112713432342661) (lf 113254932676654) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621361843598311524) (lf 118753631862820) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195187) (lf 7305658327697637818380) (lf 3195187) (lf 3195187))) (node (node (lf 1318945) (lf 4295344144) (lf 882806689819557944) (lf 1318945)) (node (lf 130306960629957) (lf 112163609329722) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 107764958265412) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 891794094777729044) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 8117333085738890510356) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 119852807749648) (lf 7969876248729490063420) (lf 1315106069256880132)) (node (lf 1071970524325265550) (lf 13422690368) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147495) (lf 972892981051457618) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624270987) (lf 109962102767640) (lf 828755793682972708) (lf 13624270987)) (node (lf 103366442500244) (lf 109961363849240) (lf 8707908146763358076998) (lf 103366442500244)) (node (lf 8120901657) (lf 1135020364117442638) (lf 8120901657) (lf 8120901657)) (node (lf 68727329235005) (lf 115454224138248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 109964250529850) (lf 1062970465587003428) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1116978477548437532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 972854491702034444) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 972892974139195400) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 113260637323342) (lf 8707809052178392956970) (lf 51131384569877)) (node (lf 118211393151111) (lf 117655261069358) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 860285396771553322) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 8560117989505461846028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7231970434992514236436) (lf 1089541)) (node (lf 15570763942) (lf 1117005965339246608) (lf 945859283626115132) (lf 15570763942)) (node (lf 981902380672499858) (lf 1117010363385823296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 118760074543192) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246853) (lf 837759151358033948) (lf 882806686598234148) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 963882480644571160) (lf 972892976018292818) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 129755190755423) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 972870983906312200) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 13691543616) (lf 8560136018197622521894) (lf 14429905047)) (node (lf 1548445) (lf 927827292662120476) (lf 1548445) (lf 1548445)) (node (lf 6778560549) (lf 882786897200971796) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 6272559594774731063308) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730829) (lf 138551552344176) (lf 8117450195821876772914) (lf 121508719730829)) (node (lf 1663051) (lf 927841584031465526) (lf 1663051) (lf 1663051)) (node (lf 1639371844329750628) (lf 1044940128856637490) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 8707745985290935238668) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 89620398407696) (lf 7748524305053594992660) (lf 1006706695)) (node (lf 15906201741) (lf 8043483061248158040088) (lf 7748542345840383574084) (lf 15906201741)) (node (lf 7852466245) (lf 113263120351310) (lf 7852466245) (lf 7852466245)) (node (lf 136904835801273) (lf 801717702841434120) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143082815497) (lf 102265520603182) (lf 1062952873400696868) (lf 18143082815497)) (node (lf 1405158271937331224) (lf 1116976278525575192) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14832853197) (lf 111063492804616) (lf 14832853197) (lf 14832853197)) (node (lf 2056383) (lf 972878680487821320) (lf 2056383) (lf 2056383))) (node (node (lf 119307817394325) (lf 13691846691) (lf 8707854085975643488294) (lf 119307817394325)) (node (lf 1597507) (lf 1116992771199516718) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 105015306240036) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 846753699786424332) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 819740897712504848) (lf 7453331383668640809016) (lf 86441664369572614215221262)) (node (lf 129207314768011) (lf 9150512902146787754038) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991)) (node (lf 3408215) (lf 8560280119092047478796) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188963496369373188) (lf 117658683621392) (lf 8560280123490093989908) (lf 1188963496369373188)) (node (lf 11289920813158002606098) (lf 819738699360550936) (lf 8707908145663846449220) (lf 11289920813158002606098)) (node (lf 119311441748167) (lf 1135020369486250062) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 882786895388639240) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 109963377926198) (lf 945866977925742628) (lf 12013723795)) (node (lf 67624059232283) (lf 7600878299267658596380) (lf 67624059232283) (lf 67624059232283)) (node (lf 17181671584) (lf 105012755988492) (lf 17181671584) (lf 17181671584)) (node (lf 3187075) (lf 990899676335603720) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 113263389466702) (lf 7453367404769078444074) (lf 10537361547)) (node (lf 918844288368394372) (lf 136347495432238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016103) (lf 127550328922148) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 747674511742386188) (lf 3359031) (lf 3359031))) (node (node (lf 2214797329) (lf 7516569616) (lf 7969903268128231079992) (lf 2214797329)) (node (lf 1062970472097464516) (lf 927853685907243066) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8255332403) (lf 945864779774967878) (lf 8255332403) (lf 8255332403)) (node (lf 3195235) (lf 990873288056274964) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 8560090972305744085012) (lf 1335429)) (node (lf 30239724199943) (lf 13691846672) (lf 882808888842813500) (lf 30239724199943)) (node (lf 184725470298128) (lf 117661435084864) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986896951) (lf 1044950569250971730) (lf 7986896951) (lf 7986896951))) (node (node (lf 7453250302387237781643) (lf 927831143637172248) (lf 972870983906312228) (lf 7453250302387237781643)) (node (lf 12617973908) (lf 981868287690801176) (lf 8117513259410799607882) (lf 12617973908)) (node (lf 14564384921) (lf 9298140915524447191126) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 129749620129800) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 927848738104918074) (lf 129750157590564) (lf 5838675991)) (node (lf 68723839311931) (lf 963880281889751068) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 1044912086343999500) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 115456506216456) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 981902379597906006) (lf 8560280135584721895466) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 1117012562409111598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 909832139498405930) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 7748479264659274694668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 8117414150532183326740) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 1117012562409111568) (lf 972880881390387260) (lf 10994520702000933650442)) (node (lf 5973368901) (lf 1135026961187029056) (lf 5973368901) (lf 5973368901)) (node (lf 70926621122665) (lf 1062970465587028060) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 918820095354028164) (lf 112161126055964) (lf 972878680487821348) (lf 918820095354028164)) (node (lf 100617327796375) (lf 1135019266484961304) (lf 8707908153360427843666) (lf 100617327796375)) (node (lf 121510733373595) (lf 81370235961352) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 846774590507466760) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301653) (lf 113262784528448) (lf 7969876236634862157862) (lf 31337759301653)) (node (lf 532543) (lf 9150548916650155622428) (lf 532543) (lf 532543)) (node (lf 129757943210180) (lf 972882532805312532) (lf 129757943210180) (lf 129757943210180)) (node (lf 3440927) (lf 7305577262904345001996) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615939724) (lf 819738698689216528) (lf 8707755013380910923826) (lf 8117414157133615939724)) (node (lf 12175328513094792527882) (lf 1135007169977516086) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127639757) (lf 972882535221231672) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178833) (lf 8707754992490189996044) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617434119) (lf 10939121680) (lf 7969903248337021779988) (lf 2617434119)) (node (lf 15906349197) (lf 819738698689396760) (lf 7969939303522319876164) (lf 15906349197)) (node (lf 6241689621) (lf 117661166862422) (lf 6241689621) (lf 6241689621)) (node (lf 1121531562716496056) (lf 891789696731021320) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1543675923) (lf 13423370286) (lf 945863679390810148) (lf 1543675923)) (node (lf 1515703) (lf 837755296490569756) (lf 1515703) (lf 1515703)) (node (lf 16980353229) (lf 118760074313736) (lf 16980353229) (lf 16980353229)) (node (lf 1153058960071049406) (lf 101162854842376) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 7969822190145161576596) (lf 113263121031246) (lf 6936777505910978658346) (lf 7969822190145161576596)) (node (lf 680003) (lf 112162668757038) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 107758515421220) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 972854491231846412) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 112160655245328) (lf 8560136028093227171896) (lf 1564833)) (node (lf 8634058123378647646346) (lf 1135007169977909302) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407344877774) (lf 945863680263340100) (lf 131407344877774) (lf 131407344877774)) (node (lf 3277145) (lf 1044912087149379596) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 136350381572112) (lf 1044916485195890708) (lf 1006739467)) (node (lf 12282388627) (lf 7896026202248525037592) (lf 8117477228414757322822) (lf 12282388627)) (node (lf 119311441649815) (lf 1135024767532761174) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 972858889278226440) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 927841589735833654) (lf 1062960569982205988) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 900822190524940316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 765688908842614796) (lf 942181) (lf 942181)) (node (lf 3252619) (lf 945864778902454280) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 119860459233370) (lf 8707746001783609655338) (lf 14698111123)) (node (lf 1630279) (lf 119860189937710) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 7785406500) (lf 15638241481) (lf 15638241481)) (node (lf 3522871) (lf 8707628891700623392780) (lf 3522871) (lf 3522871))) (node (node (lf 1319069) (lf 112162400288784) (lf 8117540271112959230008) (lf 1319069)) (node (lf 8707854107422429315212) (lf 1117004870257147962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315731) (lf 1062958370959122502) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 6789149498030877360148) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 8707610881700160389140) (lf 155653)) (node (lf 352291) (lf 109963645501456) (lf 990893080876646456) (lf 352291)) (node (lf 131405532717255) (lf 9150566947541339553850) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131123) (lf 990902975072010314) (lf 8121131123) (lf 8121131123))) (node (node (lf 5033385995) (lf 89620398587928) (lf 882796790993436708) (lf 5033385995)) (node (lf 133602945163411) (lf 837753097870065688) (lf 8560235114981610897478) (lf 133602945163411)) (node (lf 1108004270019068054) (lf 138552156323952) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727732084797) (lf 91262015537160) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182728842672787832836) (lf 1116992774085738550) (lf 1062964968028782628) (lf 10182728842672787832836)) (node (lf 138001394393267) (lf 9297996768450533867548) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 891817738975625228) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 108859436351496) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 136353133650040) (lf 891806192492920874) (lf 1286173)) (node (lf 118211393167559) (lf 117661435084846) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 909832139229970470) (lf 8255283307) (lf 8255283307)) (node (lf 3473723) (lf 8560090967907697573900) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3449251) (lf 7305739396888977145876) (lf 1597575)) (node (lf 12282290311) (lf 136352864600080) (lf 8117477222917199183932) (lf 12282290311)) (node (lf 6107586579) (lf 963883575726948416) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 115456506323026) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 981891931351760920) (lf 846774590507466788) (lf 9887580933094851559428)) (node (lf 31339772698647) (lf 927851484602286104) (lf 972888577971781706) (lf 31339772698647)) (node (lf 16711884953) (lf 9298276025712291807322) (lf 16711884953) (lf 16711884953)) (node (lf 141304224653533) (lf 1062940778772611080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893319) (lf 1116994973108994106) (lf 7231925408891845099558) (lf 10268893319)) (node (lf 1423205656064114716) (lf 927853683893977116) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258181) (lf 105013292859412) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 1062970465587003400) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230805) (lf 1117012565295038554) (lf 828760195756130354) (lf 121506572230805)) (node (lf 128107668906183) (lf 900822192269770806) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 1062942977796333610) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 846753703544717324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 15772115115) (lf 6715317487938654404632) (lf 1044938475428446268) (lf 15772115115)) (node (lf 6241804309) (lf 117661436018774) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445950943320) (lf 127556167565416) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154239499) (lf 981874339434151964) (lf 882808885621522468) (lf 3154239499)) (node (lf 9076653869361651826838) (lf 9298086838244058185752) (lf 8707908156658962727000) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 105015306240008) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457138689183988937637950) (lf 1044932977064558600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846101) (lf 10939662400) (lf 7969885243834116915238) (lf 48932092846101)) (node (lf 1564855) (lf 9298275991627431346204) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 1062930883168165908) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 8559955859918876213260) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 927825091356721168) (lf 972875383832248370) (lf 778273)) (node (lf 113813212455051) (lf 1117002670965456950) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906676941) (lf 972882535489667132) (lf 15906676941) (lf 15906676941)) (node (lf 3342673) (lf 8117513225325939146764) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355901063) (lf 10939269136) (lf 8560235087493820203028) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 927825091356901400) (lf 8117540277710028996676) (lf 11142328850567594852390)) (node (lf 12544308438262711091220) (lf 1135026966287581274) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8389615675) (lf 1062926485121237000) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 119857706909742) (lf 107759924707364) (lf 5570256915)) (node (lf 1515673) (lf 963856087935991836) (lf 1515673) (lf 1515673)) (node (lf 778327) (lf 127550328922120) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 990895278289027080) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 136352864952440) (lf 7969822195638356869162) (lf 3959660571)) (node (lf 1613893) (lf 1135009369000722478) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 115461539381284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506479) (lf 6567788564747913576460) (lf 3506479) (lf 3506479))) (node (node (lf 1564823) (lf 1134992876326060048) (lf 8117450199120411656248) (lf 1564823)) (node (lf 130306960629963) (lf 981886979388473402) (lf 130306960629963) (lf 130306960629963)) (node (lf 8657969261) (lf 1044942872669577284) (lf 8657969261) (lf 8657969261)) (node (lf 3473755) (lf 828743699055018004) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548871) (lf 3309933) (lf 7453250299084138692628) (lf 548871)) (node (lf 1466531) (lf 13422297104) (lf 7305793462074738245692) (lf 1466531)) (node (lf 113813011087502) (lf 113263120072768) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936103172250681444) (lf 1062960569982378058) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 878304192119652376) (lf 1044926379994693668) (lf 11476770955)) (node (lf 12416606357) (lf 837753101091291160) (lf 8560280150977884684358) (lf 12416606357)) (node (lf 8120901719) (lf 9150566958536455831630) (lf 8120901719) (lf 8120901719)) (node (lf 70926889492541) (lf 107756703219720) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10268876933) (lf 102265520652346) (lf 1062968266563715108) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 963856087936139292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 945860934504169484) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 1044946171204288520) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 963883583041880142) (lf 7969939289228668715050) (lf 33537319477261)) (node (lf 118210990497927) (lf 1117005965339246638) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960491) (lf 1062954526560845862) (lf 7449960491) (lf 7449960491)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8560117993903508357140) (lf 1335443)) (node (lf 1515687) (lf 136353133035536) (lf 7969939299124273365052) (lf 1515687)) (node (lf 120410953375891) (lf 1135020364117164096) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 1044953867785855064) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 89620667023388) (lf 1062947375842476068) (lf 1206980094371930116)) (node (lf 65424633258023) (lf 1117002668952191000) (lf 1044946172009840714) (lf 65424633258023)) (node (lf 67626206978131) (lf 115461539487826) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445872513899808129212) (lf 882798990016725000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 13423108160) (lf 7231970444888118886438) (lf 14429642899)) (node (lf 16980091067) (lf 1135019266753396764) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 860290892853379092) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 129750157590536) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 136350381572208) (lf 8707709977384637136946) (lf 121506840682637)) (node (lf 1044953874296258756) (lf 9297996782744185028662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930661) (lf 891817741525762098) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293511) (lf 7969876222341210996748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 10939293760) (lf 8560172037099036901396) (lf 13221666949)) (node (lf 1400973) (lf 918820096091324440) (lf 8560181070686570725444) (lf 1400973)) (node (lf 6241853509) (lf 138552156946556) (lf 6241853509) (lf 6241853509)) (node (lf 136905775325369) (lf 666609712007053320) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 113259295359110) (lf 1134996726765027356) (lf 972880879511109668) (lf 113259295359110)) (node (lf 66524816023607) (lf 9298122867041077215256) (lf 1044956067614490716) (lf 66524816023607)) (node (lf 68725718605853) (lf 107758515421192) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 882806686598234120) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210772) (lf 136352529055808) (lf 8707836071577133973542) (lf 84628054252200188107210772)) (node (lf 96718788228421268288241696) (lf 963870381587218478) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 81371645861908) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 765688905285795852) (lf 3326245) (lf 3326245))) (node (node (lf 778267) (lf 1116976278524854288) (lf 1062947376379822130) (lf 778267)) (node (lf 129207314800843) (lf 1135019268498227254) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 1062954528037240892) (lf 7584211051) (lf 7584211051)) (node (lf 3424597) (lf 8560262104693537964044) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13745036271621) (lf 13691543568) (lf 8560262109091584475156) (lf 13745036271621)) (node (lf 32439284424723) (lf 1116976278525034520) (lf 8560280149878373056580) (lf 32439284424723)) (node (lf 103366625961301253300994070) (lf 963883583645859918) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599027) (lf 765693303332175880) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 1044943972181000228) (lf 10403094675)) (node (lf 33539064487979) (lf 819740898383806492) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181671640) (lf 7785406472) (lf 17181671640) (lf 17181671640)) (node (lf 2105597) (lf 891820483057057800) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 138551887888451) (lf 8117414162626811232298) (lf 6107389979)) (node (lf 125907571875973) (lf 117653516058670) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361844068098150) (lf 120959097602084) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227955) (lf 7748380185467472363532) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 13422149648) (lf 7969885253729721565240) (lf 2214830105)) (node (lf 121509793800333) (lf 109963645943866) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679251) (lf 107759924928580) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 909808493555646484) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 8707628896098669903892) (lf 1106053)) (node (lf 1315106069256880132) (lf 7516717072) (lf 8117450201319434911804) (lf 1315106069256880132)) (node (lf 7583948817) (lf 136352864600128) (lf 7583948817) (lf 7583948817)) (node (lf 8121147479) (lf 972892974609006674) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 109964250251288) (lf 846770192460890148) (lf 11476885643)) (node (lf 12617973938) (lf 112160387104792) (lf 1044943972986585158) (lf 12617973938)) (node (lf 1549304248486510616) (lf 9298276019115222040654) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68726792364093) (lf 118753161674760) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910035) (lf 112162669617210) (lf 120954064437284) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 1134992876326354972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 990868890211549196) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 990907372917112840) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 1117005968225271886) (lf 945849388021465130) (lf 51131384569869)) (node (lf 127008023044231) (lf 1117010363385823278) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 882810541734133802) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 8707691942095406694412) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3441021) (lf 7305757411287486660628) (lf 872488965)) (node (lf 1400875) (lf 117655261069328) (lf 8117540273311982485564) (lf 1400875)) (node (lf 1089988771729391762) (lf 1135024762163740736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 118755041206360) (lf 2039929) (lf 2039929))) (node (node (lf 112710479093893) (lf 89620667170844) (lf 891813885987192868) (lf 112710479093893)) (node (lf 93696104730988573316399126) (lf 981896879154085912) (lf 8560280157574954451026) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 105012755791880) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 1044928579017981960) (lf 1056887) (lf 1056887))) (node (node (lf 7896026202252887867526) (lf 13690757184) (lf 8707709970787567370278) (lf 7896026202252887867526)) (node (lf 2072765) (lf 9150512887853136592924) (lf 2072765) (lf 2072765)) (node (lf 15906709733) (lf 909808494965243924) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 6789068428839538032652) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 1135043458626453624) (lf 8560172053591711318066) (lf 6936696433977169445004)) (node (lf 50033081278475) (lf 981884780365217846) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868458) (lf 1062954527366152242) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 882782500563746828) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1543577607) (lf 89620666875920) (lf 8707754996888236507156) (lf 1543577607)) (node (lf 1548429) (lf 702645112269930520) (lf 7969903274725300846660) (lf 1548429)) (node (lf 5973254165) (lf 1117005970708299854) (lf 5973254165) (lf 5973254165)) (node (lf 1153058410315186392) (lf 828739301008310280) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1140957193) (lf 107214866432046) (lf 103361878130724) (lf 1140957193)) (node (lf 1405189058732695606) (lf 1134990677303492632) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16980353243) (lf 111057050353672) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 990893079265738760) (lf 2023663) (lf 2023663))) (node (node (lf 119309428007061) (lf 13691846819) (lf 8707908129171172032550) (lf 119309428007061)) (node (lf 565315) (lf 1135007169977434158) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 105015708942372) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 882782497342259212) (lf 3326247) (lf 3326247))) (node (node (lf 1319067) (lf 837755296490422288) (lf 7748479288848530505784) (lf 1319067)) (node (lf 8634058124478226456770) (lf 963870383332311094) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 909834889686761540) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 8707854071681992327180) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188963496839159814) (lf 119857706909712) (lf 8707854076080038838292) (lf 1188963496839159814)) (node (lf 11289920815357025861650) (lf 900819991233216536) (lf 1044942873474957380) (lf 11289920815357025861650)) (node (lf 135804250415315) (lf 981902380201885782) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 891794094777597960) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 109964250497078) (lf 972888576092618788) (lf 14161207443)) (node (lf 32439015923739) (lf 7896026204447548293148) (lf 32439015923739) (lf 32439015923739)) (node (lf 17181638816) (lf 76972189581324) (lf 17181638816) (lf 17181638816)) (node (lf 3195139) (lf 1044942872669356040) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 117661435715670) (lf 7969876238833885413418) (lf 12550643867)) (node (lf 8412634141899923931268) (lf 138546787123246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 129755190755364) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 6789167508031340363788) (lf 3424567) (lf 3424567))) (node (node (lf 4362346521) (lf 136347495284752) (lf 7969939296925250109496) (lf 4362346521)) (node (lf 990904631520952460) (lf 963882482926272570) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 990900776048754758) (lf 7718199347) (lf 7718199347)) (node (lf 3228003) (lf 1044916484390027284) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 8707664924895688933396) (lf 1597573)) (node (lf 56628540203047) (lf 113263120072720) (lf 7453376421863937851452) (lf 56628540203047)) (node (lf 22549495824) (lf 119860458373184) (lf 22549495824) (lf 22549495824)) (node (lf 7986798679) (lf 1062964973599031378) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 927848735823216664) (lf 990885382684229668) (lf 1155085)) (node (lf 1499191) (lf 83570400428056) (lf 8560235117180634153034) (lf 1499191)) (node (lf 136903762043081) (lf 1117010363386036310) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672121417788) (lf 7784923144) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175955) (lf 963872585778118714) (lf 7231889380094826070054) (lf 3691175955)) (node (lf 68723570860061) (lf 981894680399265820) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 1062954524816015372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391763) (lf 1044953867785797640) (lf 3391763) (lf 3391763))) (node (node (lf 85837127663781805736280076) (lf 117658683834454) (lf 990885384295252010) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 136347495825454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 972882534281707562) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 7969840193544191967244) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 8560136008302017871892) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 1135026961187029008) (lf 8560280145480326545468) (lf 10994736881380318601250)) (node (lf 7852466259) (lf 136347495825472) (lf 7852466259) (lf 7852466259)) (node (lf 66528306077785) (lf 120954064461916) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 112163273539612) (lf 990893079265738788) (lf 1171471)) (node (lf 135801968418983) (lf 7896134288639582126104) (lf 1044950570056351826) (lf 135801968418983)) (node (lf 1126020867820241098) (lf 12818087944) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007711) (lf 882803388063301640) (lf 1007711) (lf 1007711))) (node (node (lf 31337759301641) (lf 117658683621440) (lf 8117450189224807006246) (lf 31337759301641)) (node (lf 516155) (lf 9298122869240100470812) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 972858889748545556) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 7453151215494289850380) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 837753097467133968) (lf 891810590539431986) (lf 8117414155484147122316)) (node (lf 12175328519691862294538) (lf 112163609296950) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 1044940129259290680) (lf 16980484331) (lf 16980484331)) (node (lf 3211601) (lf 891789699818504204) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 13086605328) (lf 8707773011286746021908) (lf 4765048839)) (node (lf 129754989936780) (lf 837753097467314200) (lf 8117513256112264724548) (lf 129754989936780)) (node (lf 7852498965) (lf 1117010368754810966) (lf 7852498965) (lf 7852498965)) (node (lf 9445854497302006923448) (lf 945832893064773640) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3422724115) (lf 13691543598) (lf 972885277557686308) (lf 3422724115)) (node (lf 12416639129) (lf 85766202310684) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 118753631862792) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 882808885621522440) (lf 2105473) (lf 2105473))) (node (node (lf 972878684850667668) (lf 117661167542358) (lf 8707664936990316838954) (lf 972878684850667668)) (node (lf 1614019) (lf 963872580610506798) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 108864469516324) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 990868890009763852) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 963856087935844368) (lf 8707709980683172020280) (lf 1269911)) (node (lf 8634058124478159274122) (lf 9298276005921082507318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 972885284470063172) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342681) (lf 1062926485658894348) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1812045835) (lf 136352529055760) (lf 1062930883705405460) (lf 1812045835)) (node (lf 16308953267) (lf 8043600154838469885976) (lf 8707773038774536716358) (lf 16308953267)) (node (lf 135804116164807) (lf 119860458553434) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 990873288056143880) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 927848737836482614) (lf 111058459639844) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 918836589034422300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 860285394758287372) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 972886377069330440) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 13691543664) (lf 882798993238163498) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 13422690350) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016073) (lf 860280998456541222) (lf 16712016073) (lf 16712016073)) (node (lf 3211577) (lf 765688910251900940) (lf 3211577) (lf 3211577))) (node (node (lf 1319065) (lf 963870381587218448) (lf 8560262128882793775160) (lf 1319065)) (node (lf 1062970472097415308) (lf 1135019268766662714) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315699) (lf 108864469893190) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 6936723450620822208532) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 548869) (lf 3195245) (lf 747678909788897300) (lf 548869)) (node (lf 417827) (lf 112162668757008) (lf 8707908139066776682552) (lf 417827)) (node (lf 113813078204559) (lf 1135009369001164858) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566579) (lf 1044946177043005514) (lf 8389566579) (lf 8389566579))) (node (node (lf 5033517067) (lf 819744752580083736) (lf 891803990382395428) (lf 5033517067)) (node (lf 133603213598867) (lf 900822190256504856) (lf 8707809067571555745862) (lf 133603213598867)) (node (lf 1108004270018969750) (lf 1135043459230433400) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727732019261) (lf 97859890610184) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10268876947) (lf 1116999922186387510) (lf 115456506216484) (lf 10268876947)) (node (lf 138001394393259) (lf 109961632284700) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 891789698409218060) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 945866977925742600) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 138552156643452) (lf 7748542331546732412970) (lf 15944730714125)) (node (lf 127007486189767) (lf 13691125806) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 972882534013272102) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 8707664920497642422284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7453313349478921994260) (lf 1204363)) (node (lf 15503646887) (lf 138551887888400) (lf 8560199080687033729084) (lf 15503646887)) (node (lf 63228026183699) (lf 981897974504865856) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130743) (lf 990910678095855704) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206973497100812292) (lf 89620399128600) (lf 882803388063301668) (lf 1206973497100812292)) (node (lf 65424767508519) (lf 963880281621315608) (lf 8560280153176907939914) (lf 65424767508519)) (node (lf 1117012018962432152) (lf 1135043453861691504) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609606910172) (lf 91267250044936) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282175639) (lf 1135009371618508858) (lf 801732000922091558) (lf 12282175639)) (node (lf 1423205656265465884) (lf 963882480913006620) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258149) (lf 81370236092436) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 120954064437256) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 1117012567442522202) (lf 7748479285549995622450) (lf 121506572230797)) (node (lf 128107668906181) (lf 918836590779252790) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 105014769909802) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 7305793435686459179020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 7748515297854340235284) (lf 4630814725)) (node (lf 15771984011) (lf 6862891440528599253016) (lf 1062952873937961020) (lf 15771984011)) (node (lf 7852417093) (lf 119860459274330) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955258445950812216) (lf 127551134302303) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 891816085010481188) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 8043744270026546003992) (lf 1044953868591235160) (lf 9076653868811560468630)) (node (lf 1810525) (lf 105015977410568) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 1062947375842476040) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188937) (lf 13087146048) (lf 8707755006783841157158) (lf 31338296188937)) (node (lf 70922862567481) (lf 100059853537326) (lf 70922862567481) (lf 70922862567481)) (node (lf 7986798663) (lf 1062954525352886292) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 8707529812508821061644) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 963853888912556048) (lf 8560280139982768406578) (lf 221207)) (node (lf 129207314784459) (lf 1135017069474971702) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980484301) (lf 990895278490615868) (lf 16980484301) (lf 16980484301)) (node (lf 3162451) (lf 8560235083095773691916) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 13086752784) (lf 8707809040083765051412) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 963853888912736280) (lf 8560262135479863541828) (lf 11142328850567594852366)) (node (lf 1761367) (lf 136352864600176) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 76973598670856) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570453523) (lf 10939662382) (lf 945864778902454308) (lf 5570453523)) (node (lf 2039993) (lf 85769423536156) (lf 2039993) (lf 2039993)) (node (lf 778319) (lf 129755190755336) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 1044938474622779400) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 136352864600131) (lf 828755797709619242) (lf 6107144219)) (node (lf 1459221259480481796) (lf 13422297134) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 115455096930340) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 6936723446222775697420) (lf 3522863) (lf 3522863))) (node (node (lf 1564815) (lf 100059182383120) (lf 8560172056890246201400) (lf 1564815)) (node (lf 121509793849485) (lf 102262098100282) (lf 121509793849485) (lf 121509793849485)) (node (lf 8657969257) (lf 1062957277017636932) (lf 8657969257) (lf 8657969257)) (node (lf 3490139) (lf 846758097832935444) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3342701) (lf 7748398204264028389396) (lf 155659)) (node (lf 160531180961796) (lf 13690732560) (lf 7453367414664683094076) (lf 160531180961796)) (node (lf 130855776895118) (lf 117661166649408) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023543) (lf 111063493148746) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 89620398735384) (lf 1062940778772611108) (lf 13624254603)) (node (lf 12685041813) (lf 9150422813661565763608) (lf 8707854103567829532742) (lf 12685041813)) (node (lf 5973401625) (lf 9298140911126400680014) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 108856349065224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 107214866481210) (lf 118755041148964) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 981870486714056732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 945832893937762316) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 1062960569982205960) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 981897979403911246) (lf 8117513241818613563434) (lf 33537050976269)) (node (lf 127007083520135) (lf 1135020364117164078) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255266891) (lf 105014501474342) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 7748461250260765179916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3375485) (lf 8707691946493453205524) (lf 1597587)) (node (lf 1908903) (lf 138552156323856) (lf 8117513251714218213436) (lf 1908903)) (node (lf 133605092909203) (lf 981902372551442496) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 1062968272133914712) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 819744752848519196) (lf 97864319909924) (lf 10537246859)) (node (lf 65424633159703) (lf 1135017067461705752) (lf 1062960570519355466) (lf 65424633159703)) (node (lf 104575551798932480008470554) (lf 118760074371160) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1139548160517701820) (lf 909820588183601160) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12282159239) (lf 13422321728) (lf 7305757421183091310630) (lf 12282159239)) (node (lf 12685107357) (lf 7896134290838605381660) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 846758100181942292) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 666609713080860684) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 136352529055856) (lf 7453367409167124955186) (lf 103914386137229)) (node (lf 127557845983430) (lf 109963377115190) (lf 127557845983430) (lf 127557845983430)) (node (lf 13429788193594314408036) (lf 945860937054306354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 8117450174931155845132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 107762072780933) (lf 13423370275) (lf 8707745989688981749780) (lf 107762072780933)) (node (lf 1941675) (lf 7600761203478323494936) (lf 8707755023276515573828) (lf 1941675)) (node (lf 7852499033) (lf 963883583377424462) (lf 7852499033) (lf 7852499033)) (node (lf 141303956185305) (lf 76968229961736) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9346855575561) (lf 1135014318951071772) (lf 990895278289027108) (lf 9346855575561)) (node (lf 66524279136281) (lf 981868289167409176) (lf 1062977063193772136) (lf 66524279136281)) (node (lf 8389369885) (lf 108864469516296) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 909828284765110280) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 138549404860480) (lf 972868786762481702) (lf 84628054252200188107210760)) (node (lf 11806492703664705601568) (lf 981884780365135918) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 105014500835364) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 801717702841630732) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 1134990677302771728) (lf 7231970454783723536440) (lf 188431)) (node (lf 120410416439435) (lf 7896134305132256542774) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 105015977869372) (lf 7584211047) (lf 7584211047)) (node (lf 3539285) (lf 8707836057283482812428) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 13691805712) (lf 8707836061681529323540) (lf 9739988966106397196292)) (node (lf 11289668611578869858322) (lf 1134990677302951960) (lf 8707854102468317904964) (lf 11289668611578869858322)) (node (lf 103367511432038939215151126) (lf 981897982155374670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 828743699054886920) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 100066497396790) (lf 1062958370958917668) (lf 12013707411)) (node (lf 33539064422427) (lf 900819991501651996) (lf 33539064422427) (lf 33539064422427)) (node (lf 14765719712) (lf 860268902083624972) (lf 14765719712) (lf 14765719712)) (node (lf 2105593) (lf 945863679390810120) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957988797898440714) (lf 138551888470140) (lf 8560136020396645777450) (lf 85232590957988797898440714)) (node (lf 125907840311429) (lf 119852807749678) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621361844068098148) (lf 120952655151140) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3277107) (lf 8560036924712169029644) (lf 3277107) (lf 3277107))) (node (node (lf 2214830097) (lf 13690585104) (lf 8560181064089500958776) (lf 2214830097)) (node (lf 130305886822541) (lf 1117002671233892410) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679219) (lf 909835989198389318) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 945837291111481364) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 765693308298412052) (lf 1138821)) (node (lf 1315106069256880132) (lf 136347495432208) (lf 8560172059089269456956) (lf 1315106069256880132)) (node (lf 22549495886) (lf 138551887888448) (lf 22549495886) (lf 22549495886)) (node (lf 8121147447) (lf 990907373118521426) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 112161126023192) (lf 882798990016725028) (lf 13624369291)) (node (lf 12349489300) (lf 927825091357048856) (lf 1062958371496099910) (lf 12349489300)) (node (lf 14564384969) (lf 981902374027870294) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419804) (lf 120952453365768) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910023) (lf 112163273785402) (lf 1062977062656868388) (lf 1677910023)) (node (lf 1548349) (lf 112163609083932) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1044912086343737356) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 1044950569250865160) (lf 3244301) (lf 3244301))) (node (node (lf 85835946946058649289785356) (lf 1135020366734786638) (lf 8707836073776157229098) (lf 85835946946058649289785356)) (node (lf 8486466157489772093634) (lf 1135024762163740718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 882798991828877354) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 828739305035202572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 7453331363877431509012) (lf 1409359877)) (node (lf 32438747488267) (lf 1117010363385823248) (lf 8560262131081817030716) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 119854284357696) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 1044956072647655516) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13758472325) (lf 107212853215260) (lf 909828284765110308) (lf 13758472325)) (node (lf 101717107957927) (lf 112160387498008) (lf 8707854110164899299410) (lf 101717107957927)) (node (lf 121510733439131) (lf 76972189384712) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 1062942977795899400) (lf 1056863) (lf 1056863))) (node (node (lf 1253401) (lf 13691805760) (lf 846767997195878438) (lf 1253401)) (node (lf 16980091037) (lf 8043744272225569259548) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 945860935041040404) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 6936642381429482881036) (lf 3359007) (lf 3359007))) (node (node (lf 8117288054694580748428) (lf 702645106632753168) (lf 8707746006181656166450) (lf 8117288054694580748428)) (node (lf 12175328519692063694914) (lf 100063074844726) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 105015306780722) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 7969885229540465754124) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 85766403489808) (lf 891794097865015316) (lf 2617319431)) (node (lf 1941693) (lf 9150287705672744402968) (lf 8117477227315245695044) (lf 1941693)) (node (lf 7852466197) (lf 1135020369217814606) (lf 7852466197) (lf 7852466197)) (node (lf 1153058410315186360) (lf 846753699786227720) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214731789) (lf 10939269166) (lf 891820483057057828) (lf 2214731789)) (node (lf 1405189058262908952) (lf 9298275989428408090648) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 14832853149) (lf 115461539381256) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 1044936275599491080) (lf 2023615) (lf 2023615))) (node (node (lf 828750302635278484) (lf 13691846851) (lf 1044926380800540710) (lf 828750302635278484)) (node (lf 581699) (lf 102258876825646) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 105015977410596) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 891789696731217932) (lf 3162411) (lf 3162411))) (node (node (lf 1319063) (lf 85766202163216) (lf 7969840217733447778360) (lf 1319063)) (node (lf 8043708269824413548682) (lf 9298122883533751631926) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823)) (node (lf 3490135) (lf 990868891620835340) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188963496839159812) (lf 10939662352) (lf 990873289667346452) (lf 1188963496839159812)) (node (lf 92487031319406406267060242) (lf 918834389742698520) (lf 1062957271984472132) (lf 92487031319406406267060242)) (node (lf 119311441748119) (lf 117661435297878) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 909808493555515400) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 112162401181750) (lf 990902974870536228) (lf 12013756563)) (node (lf 67623924949035) (lf 9150404801462079504412) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 860278797688422412) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 1062957271447273480) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 117661435977814) (lf 8117450191423830261802) (lf 14698127515)) (node (lf 1026930679425286276) (lf 13691846702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 129749620613156) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473719) (lf 7231889365801174908940) (lf 3473719) (lf 3473719))) (node (node (lf 4362346513) (lf 100059853537296) (lf 8117513249515194957880) (lf 4362346513)) (node (lf 1062962225558880396) (lf 981896881435787322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 1044943978019749958) (lf 16577880275) (lf 16577880275)) (node (lf 3309923) (lf 1062930883167944724) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 801722105317441556) (lf 1138823)) (node (lf 56628540137479) (lf 117661166649360) (lf 8117459208518689669180) (lf 56628540137479)) (node (lf 1728595) (lf 13691125824) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1062964968028889170) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 963859940656201752) (lf 1044928579017981988) (lf 15944059559947)) (node (lf 31339772796967) (lf 1116976278525181976) (lf 8707809069770579001418) (lf 31339772796967)) (node (lf 119311441666201) (lf 1135024762163953750) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852565098911132447113276) (lf 882796790993436680) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691175943) (lf 981886984287633466) (lf 7748398214159633039398) (lf 3691175943)) (node (lf 68723839311901) (lf 109961632677916) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1062926485121916940) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1062968266563715080) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 1135024764781297750) (lf 8707908131370195288106) (lf 85837127663780156267462668)) (node (lf 8486466157489704943750) (lf 138546787516462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 1044940128319766570) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 8117414146134136815628) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 8707709960891962720276) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 136347495825424) (lf 8707854098070271393852) (lf 10994736874783047434250)) (node (lf 5973368853) (lf 138546787516480) (lf 5973368853) (lf 5973368853)) (node (lf 66528306077753) (lf 1062977068226936936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 927831143905607708) (lf 1044936275599491108) (lf 1140973579)) (node (lf 7010591510958326464662) (lf 8043708241229526974488) (lf 1062964968565866578) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 6375637000) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 974959) (lf 909824986230177800) (lf 974959) (lf 974959))) (node (node (lf 48929945346057) (lf 117660831105088) (lf 8560172046994641551398) (lf 48929945346057)) (node (lf 516151) (lf 9150566931048665137180) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 990873288258060308) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 7748299120674179547148) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615890572) (lf 83567178874896) (lf 8560199075189475590194) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 963880283634581558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 101162855161912) (lf 15906726093) (lf 15906726093)) (node (lf 3244369) (lf 8560199054298754662412) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 909808496374530068) (lf 11208351879)) (node (lf 25841409253391) (lf 83567179055128) (lf 8560235113882099269700) (lf 25841409253391)) (node (lf 7852302357) (lf 1135024767264325718) (lf 7852302357) (lf 7852302357)) (node (lf 1153058409375531192) (lf 972854491231649800) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5570207763) (lf 13691805742) (lf 990899676335603748) (lf 5570207763)) (node (lf 16711622839) (lf 109961632137244) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 120959097602056) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 909830483788398600) (lf 8658067577) (lf 8658067577))) (node (node (lf 972878685320454294) (lf 119860190535770) (lf 6936804527508742930474) (lf 972878685320454294)) (node (lf 1630403) (lf 981886979388424238) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 108858027065380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 1044912086343516172) (lf 3408175) (lf 3408175))) (node (node (lf 1269903) (lf 981870486713761808) (lf 846777892800528440) (lf 1269903)) (node (lf 121509793849541) (lf 109963645550650) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211053) (lf 972885278027612228) (lf 7584211053) (lf 7584211053)) (node (lf 3359067) (lf 747678904554389524) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885787659) (lf 138549404860432) (lf 801731996492808228) (lf 2885787659)) (node (lf 12550824083) (lf 819738702581776408) (lf 909835984165224518) (lf 12550824083)) (node (lf 135804116066455) (lf 1117012568046501978) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 1044916484389896200) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 963870386754863158) (lf 972892974139195428) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 7600896313666168111132) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942183) (lf 860288693293219852) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 990900775847247880) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 13691125827) (lf 7748524317148222898218) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 136352864600110) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129425608) (lf 860290894061338662) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277113) (lf 6936777489418304241676) (lf 3277113) (lf 3277113))) (node (node (lf 1335331) (lf 1116992771199516688) (lf 8707836081472738623544) (lf 1335331)) (node (lf 1695823) (lf 927843785336537146) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 108859436556358) (lf 16309182643) (lf 16309182643)) (node (lf 3228009) (lf 7231871355800711905300) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p36661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6a21bc363086d452e1b092e4a0030d7c9f147b1868a1ec2392c8250e491ce639c81d29fff3ffc803914f08aa450a3ebc7ef0fad1dd641287748ab740048a545538ab6154c32b53038a724c0a9f2c1fd0946057a9f1c0670aba0e7a9f0c20d0ce619b414452df82fa4b7a89dd13b087a115c2299046a27744ec2258447209144ee830845f24b510d61b184349fff3ffc89d845f20053ffe22b84531ffd40069f0900108be44e29f0c44b088e3ffa9efc1f106324f760b2819aa7b7112c92e53d988be112c92f47358f321cd29ebc16d0cd6108425853d58ce60c3a9e9c345024e0afa411c82510454f466188421186d4f3e9e793d10326065472653d19cfa063c73053cf9ce2395c0c88ee4a79b4144935843f24c54f2e83b927108924ae221ac5ff08694f260b980af03694f1e316838b090d452e803914b0892450a9e2d0412466112490d443581f610d29e1c3610b4a14729e0c4a303fa1bb4278532580964c92188c34306214efe0ea81dd02ad4ef625181fd09e10de61ef8378a77703c421b53b9a772110421c90dca77343fc22690da8aaf156c2ab86da84e7081c13953b783f2055a9dac36301e210d29d9c67306214ec66108b2b06322fea9d7c36308694eb62a080590ad64eae03993a990021c463f68710a74f49442009258a74b030413447078a9217c4156850304461c1c3fc431386860c4a9d1c3430ce60c4a9d0c17503754e7e292856aa73b081403f823aa737081403f8240a7334e640a481431e694e667c881411e814e5e7549009028645929cac6e10d354bf61ac859325fa4e429c9c1d503ba05629c8c205010e09023d0c7ed0f414e3e0ea81dd02bd1c863f68720a71b07ec363938b89ba13ca78acf151e4e111c7795389a70e11742228f1aa70f3c542258f26a70b143c288867ea707174c1a080c104cd4e06371834c8d6302e405786b100be00c29bfc3550a560d9a9bec03904254dee03f9350a6f314a434885b6a6ef14b42c4820500fe4d1c11f930b0e854ce60a4814320451ede2c980870a6200fc99c83590e321edc1dd8415014d1da6415876882c30584298852d24ed0586871852921c905760ae81d702c10ac619f82b0a6eb1bdc3ce537380760d9a142c03125e20a14161537182ee05cc1eb536f8f1e1d7641e875c8e5f20cc39753598252057a337c66f0cda14729a7c59d0bb54d2604783d8a66b16841ec83d5005219d428e532d82ce12ca8fdc08f07b525fe335816d05f506fe1a1867d0db506f60de81d5037d202628193490b6d085629382148ffb152c02e83828e17084c381c0710df71d1437bc82d0e15197e37b865f23fa1d2c38187a10a6e478c1aa90bb008e4cd237bc65f23fa14dc8f1932d2175197e76987fd0dee47cc32f853923fe147c85d82130e8e1bec404858712fe3b4c85d87fd0a3e197c29c91ff04261d1c37d87170dee47cc900869123ae47ec12a8f90a3f702049a7497f8bc616c232fced321761ff428f82131da6478c3fe86f723e60d6428f874b0e061e841b3465b8cbe1b2432d47fd807242ea37bd2010a3e1bdc1aa91e30a7242ec8ff91fb0bc625fa37bc51f26b2478c29c90bb23fe084c2f1851f0e8a1d1c37b86fb0ffa20249b6c56909fa16ca9b5c6090b614d6e1ff82130e8a1bdc3de935aa3f70f7c8fd868f0bc64da610993678b6a4d9699e8746a6b34d6499a5363a5fe16ba9b0c14d26bf1f4441e8722a6bb01240d880baa6b703542f1841aa6b3147c3d087030e96084c85d535784264d563a386fb0e2e4d429a9c68f0b6d4d4601a934f81aa029a9a6c2591f214d2e2819349900a20ac3f84211840208429a3c201007e085a9a2c5870b654d0e2c485b2a6830d9c2db933f8f3e4cf640f8808a677178c2b4532d808e4cca3abd32d0ead4ce638193378e96084a99ac51f06cd4cce28f82128f6318c409982c28de71ec437993318e86084a997c7b1265b20ac3cd532b8bc616ca994c7b110561d0a993c5190a124c961f68378a64714c410b53218c6204cc242471f90221c7a98fc7b110561c5298ec04b06e94c6e0c880ac904f1c9c3f78826a63319c426053158c96193c36d45b986c24c522dac5b909f216d298bc5870b6d4c562d2809907b14c4e0a4864113990dde1ae83a706ed4bfe27e8568a5ab03b407581e886e70d741b946b1834606a405781e901d64b52357c6af0d8e1ac296ac209017600c40d181a925a9001e003800325fd1d5609382dd02ad1c1e3838754a6231d4c3d6c7ed0f594c3e41587b0a61b0d741bc47a58de61e92985c82b0ead4c263d387b28f9316242c391728dff1bfc3e45307800e0004982c54107014c0e1f58378a6031bdc3fe476f8dfe1dba3d3c6f70f4d4bfe2c383ba8ed70d741bb47518ea220b43b552fd87764bdc3ad52fb8f6220ac40252f9905a1d4297bc7030f6d1db67f490b3052243123a7c82b0e9d1d663b6881f0eb14bd62a1856aa5e704b40988030a5e304bc0958030a5df04940918030a5db05dc26052eb8f0220f4417434f86760d3a974c1d703ba06ea973c12702bd4b960b9817707b54b8e0ec81df03754b8622c844123f1084e1008212a5bf1b34363824306254b764bd92db884225da96cd1db0bc6477296bc05f25ab018c0f452d180964b42969d2d325aa00d401c8f2ea5ab4b4c734803f1c994b4e01b803d0086393a968c3e306f1) (ReplayFast.packedGroup 6 0x1ab2a5fc1fb09e152f630f8121056552ee08d861508dd52e61358298a96f4bc4018827b058552d616794b38232185c1595207a966481c32092cea96718f4321920aa96304cc24440f98c2a191a07ac0f901ea07a25e4c11902362f22a57c175065606d2a56c66309924e52a55c34302ea07a2a54c4d709e5529e0ba8312a94b2894633841518a9528e251876aa7db03249f654838242520aa50c2fd293a0d3aa4fc2fd293b1e0c3c85465a8ca0d9aa04c66b28110bfe9c1947705fd526e0fd93a0a93307dc9c186e90eba1e3c1a854978242187c0e987790561525602b8222a8f351e40cd54938d9e18ac31893b50981524609582bea91f02e419793a0a91b04cc243548b8252121a3bdc2b10ef61fe2a44c0c301822e32a43c36306c212faa42c1750371520e30f82b0a9030f04a3e547f8242187c97e547d8d8e1b2c26181df081d51ee3328663180951e63998786a8ef1e0c3af54758e4a1c72a39c0570a864c12a38d40b0d3551be19e87810e0a0bec089826b058551b60b384b0a8d7077c2614741a6021d02a34c0a728cf1c6c3d154658ad6518e980879ca8c302e49d0545f80964c0aa2ec67b048a0c4aa1dc3432875516e39294598f260d42a2bc559073951561c4840ca8a705dc26b81baa8a3125c218544f89b613ca0ccc1030331513628391faa8970d3c0ce86fd8e661e5208bc117022a09cc3b786fca8530594a14544982e205cc0185429863a50a2a23c119029d51162db94438e36203aa20c24904b950fe37686730d5950f631486daa87719dc18894398bf21b6aa1bc5d504cd50d62b59433a6021d1297bc3bb25ee1ceaa18c5a3049150be33d8312a85b19c426a86aca8571bc499853ff863e4ffaa14c66505f9509e3719425869e1a74a11c8110f21508624d9358a7fb1bb49fe541fa602201aa0ec04b06e5506e3a687a2a833078c0ab5417a5e20b12a0ac67d0989504e081814ca823187c0908470a81f049c161540d809202eaa05c735107150260b684b2a80f07640f18158a80b049c16254038a720dc2a00c11b029d4ffe371834ea7fb07ec26f84f2a71707ec9c553fb8aba0e729fcc167099a4fde33184b2a7eb1e3441b53f38a5a4fc69a493efa6ca16da9f6c3c501354fae0c0867d09854fa6081819aa7cf07c49ebc6e9069d4f3612b825507f94e963cb881aa70307f425184f4a6e71c9c3ca535382ce198c9a0c42109614cd62ea8268a65b198c258532383c6057a98dc11b02994c16380873aa5fb074c3fa4847870a121a422ce6908963a72421c69b0a521a72358c0490d610a161a2828490830d549a0470784061c1a41fc0390e1520f689d93cc907700f498d48338a524d4a418c4e327ad20b604392fc86f30d841bc482b86824e92412c33b2701207e1aa9372902f138c99647ef86ae4c123f6c04326451f9e2988212842b080410a479986c24cd2137c20704dd083e100820e86a30cec1a842678682099a11ec205047909061028240847f081411f43bf86b20efa1bec35706f90e0e1ab838285670cfc15942238406088a110c203044109a61a0826884c70d0413143bb86b20eea15ac33f056909961a082648477081411d4277840e09da13ac20704e909c61038270869b0cec1a6434b86760d2a1a4c33b06910d9e1aa836686ff0d5c1bf438186ae0e02214c35b085112be27184ae8967138c259472b8f321caa3cbc7990f2d1e263cc87888ef71e643bd47678f321d9a394c7990e51074e3f781d28e671fbc399478d8fde1f9a393c7ef0e4d004e3c680128e9b1e343a6471b8f1a1c6a389c78d0e251dc63c687708e031fb438047c38fda1f0a38cc7ed0e311d8e40b87628f9b20943e647d5904a1f52074c83301d1204641988308fc320cc3f047cb90661f2a3c1c8330f051fc641e87f08e0b20f438247df907a1f7a3e8c83d0fa11e0641e87808ee720f43b9416f902205ba40ec81110391fae40887ea8fb720443ed478b90221e2a3bfc8110efd1efe40f87be8f6b207c3da4717903e1c5a3dec82d0f791df6416877c8e7f20ac39f46f190561bc23e3c82b0f8d1b1642186c48ff3211c36247f7907e1b123fac8450d891fce42086c48fe320ec36245038fea140a3a0c7f30a051cfe3f885028e7b1fe4281473b8fee140a0e9c73f03a51cde39e81d28e571d040e9471d8e76074a382c73703a505be395816e81d31c7407440138e0a004a380c70100251bf637e80128df31be400946f58dea004a378c6f10025085e1008529042d4f8e026930c85ff0cf417f42f9867a0be217dc33d05f50bf619e82fc8963138c258446b89ca11aa237c4e508dd11b6272846c88e3139423843b986b20ee21dec35907790ede1ac83b6a6070d7498153d586864f52992c35d26494f0e10593c2a7670d0c9d953bb86c64eea9c8c59327214dc61b09370a3f70d848fd53498a5a4d1a4bfc33d12fd4c9e1b093488ffb0d5c3fe531d80964c9a972c35d26390dde29b8376a5a30d84968437586ba0dd21b8c35d06e10f761b083dc87af0d841eb43d586c20f52160c34505810b161a282c4858f0d14163443186c610c218ac34306290c3e1a1830e861b0d0c186422b841208aa219c36308650e761af839c857f0d1415f42c3868a0b0a144c20d051109261058248873f0d7c1cf439b86be0e6a1cbc35f072d0e661af839887b30d841ec43db86c2)) (q (ReplayFast.packedGroup 6 0x366cad5cd610b0e56a629085410bc615a4a0f85b2ab4b56941278d508fdf10043f755a7996a016468255a5ab3a55746628cc11afa35c46ae8d5919e60f8403f8d610802164c1dd87b30f4e1fbc02c8cbcab470f8c1f78d611aea161c20080870fde568698483baab3f00543b5559daaba35c42928cc11afa0d9c3ce93010f461c4c3cd87a51aba32f46d6c0590a8236b2acdc6fb29b9566602194eb19713316660822f198955fe023957eab2f2ebc1678c14ab2b1454124557b81ba037c6a9951d1ac9554603f80811b2a366c6ea473b8f5a1cea662ccc52aa255c6ab885270a4a3562ab8cde30a6635c2aa8ccc5198255ecaa895711bc51c763ba871caae3011cab8559384ae0a52ac8c50f0b91563e19a85c8ab170a6cac48294ab0b10041c0555199823314abd95852aa2200aac2ccc1198a55ec6be958b1ba215042b48ccb00723304662957b04221d2c38887430f4a35f46e885412b09563601c8ccaab17330466295472af556261a183452b0f03bc144558580b201c4ac1c4150701560608d80f92afb209c0a6557b9ab255f43d2879b2af555f66ac8d712afa55fc6be8d5d0a8255ec3d18713197a01646d6557f807632f2abec8010f4255ee40f8cbcaaf306c4088557780b201caabac04302825342ab9c059028201caab8d56f19c502360468248aadf084cab6c74b0f42207aab4c07f014d5596aa7873ca75b178c6244dfd8e961e849bf4db784261d0c3a587450f4a1c449808dad8fde01c420a85689b4700e43a182149b370d0c6c9c5a5013209226c0c7d70fe933166608d7d06860d149d685050a3e141c28485370a7208ac028801f004209241448cc51b0237f47228db71af239246d383570a82081c01c858904261d0c3d2873f070617d423393af1c4536061a18345051209246cd8dad1aa636cc6c98db506ae150410080390b12084c3a187a50e7e0e0c2f68d809b370d0c12486d903ce55a46cd8d711c7e367c01c85890822084c1ec87431c0e4c3c20080870775366e1ab85ef040e0d0c12485412ada1e9439f95650fde368c1ff858707b2366aab6c7430ff615a4ab585e31ae955ae01c8214aacb15041ab9564aad30d0c1248df71aba37e46cc85e30072162410a95678e8e4cf42d955658f4a1cfc3f785930b120ffc1ec8e0a998b33ac6738ccf19c632f46618cc50b120d5c2a082010bde1cfc3a18210aac717bc3a0c7410ad55586a198568aabf162439f555d845e3302aadc5930775552e55c9303a6062f2aa75c039006e3492a1ac6cd03b613d29d6ccc106860d149868015003201341158511051208b414b530385960b3c6104daf8a4e50d410a4d8f8a4618f49d64d8d89ce031c0e94d8b8f4e1bd26c4c9bb059a26fa6c2c5311c89360623393af1b5d35fe380874a9afb0d146a7c55d00ce08aa694c01f045533de2cc91fa99833304694954b1b0233dc026930d2a96360467b93030da61b3429b85391b16363435385e31b1e321267bcd4f29d6552c6c093031b1235f46c683ef07c233dc6c280812ab61d2c38c80ab032a35faaadc20f1a9d35f6aa58d811a9e35f467b83e31b0a363caacc52d04264d9498b4d8fa60636243478d8e9afb35f46a793031b124d243a3933d1066363aaabc01f0175553e3a68212a607353c98195491b014c0e6608d29009a4c0c6c6954f2a6e362c2f18d7d27c6147c6a795558b66554e40795518e9a0842aa7ccc11a52353caa58d81009a4c0c1ef83ed1b1a361467b852d1afa00fc9a480812a9b1d0c3a58747261e1c6499e83bb014e10542d9554b9a9e55262999547808e084caa2c74b2a871e841b35541a7fe54fe37e819aaa7b052403955378a6e4f8aa99c0812a471d2c38c80aa9b0f15041be4cc19b1e117c6c08cc10a7236346be845d1b1254cc3a587192a46362c3a3933d1a9e14c49954d83896a47ea660cd8f08ba362422f8d812a661d2c38884571b0e353c021932519ee3304a9b83710742360c02c953b81aa01c2a9bcd8f08be3604660845d1b124c9467b95330e961c64a9b5539810e164c1de553787be3614a9ac08126a154cea6e8d4eaa63084c3a3933d265554be1728a848e4f1de4393814caa5b1d2440e860caa572d1c1678a5eaa530fbc986471f8e3e1d24a6e55278d9a076c2795525874e0dc2a91c5372a464c941ef8cf71b0a02049a88cc0aa47115c22f8d871b0254861d3951f8a6e0dc2a8ec343068a546e07d85ff051154662cc85c8aa2f095414d55158a6e0e9c97255138a6e5406025930c86ef01341bb4d7d8b1254046be5511a67a16c2a87c20f29f753ec053550d87de0dd2a85c003000a09043ac8274aa1330f41678bb6aa0f174c13295058ece1fe2a81c07f015554061a185810b0e092404c8d84a9ff0bb4a7ec589273553ee38b8746a9f3103c1cf4d7f84ae35fa2b3c5b309fa159aa7bc53907d60dc2a7ac54100b20e0aa79c541273d53c623993b4a9df11cc1d294ed8aa20e72a75c039198152ee24894baa9d30cf433287f0a9cf1dcc3c754e5a7ae538e3cb87f8a9c310bc24454398bfa50e2a6fc6650d395376021820ea9b71b2c27a54d982520562a6bc615023611c2a6ac09301120fdaa69c0390a62534603994cf8df6084aa66c1810cfa1302a65c6ef0cb1532637794bea98f07f4a27c6ed289d53160b2866505f5530e19893a2a983136c37685c70662) (q (ReplayFast.packedGroup 6 0x1c44aeb9055073a119c21480d5001601c215bc081070641f47fb85ed04261d0c3b4895309fa162c2c78593202a0adc80e80e704ea0bac12442b7a0fa3fdc109874526021d0c3a782011a9235141ad826b056e015caea86f1053a0474144830105360b242b5863b0c6e1dea15bd07d0ad6401431f902f056e08aa4a9c2130e864c3c10085ed01020d6c39f854120aa0e6c1ff83ba884b1b9c97e4383a6ae0e0c98788052bbd0e0e2c3808106b6576c1de83ff084210941cd8feb0a8201641c189531b154d5e0409356a667141c28f85051e8e3cbc7a4843d2666110c7a087430e961d1c3a28f430f4a1c4499e93012bc236b479d55e199de0e6c1ce847b2bbe3cf41ed84bb080e13ac0f455df8b0e4caaaeec54300ae0882aedc0810b0e0eeaaecc18509c1575e2a0805907012ffe2a08bfeabab150ca4a55d38a8215aaae8c4ff2675573e0079350ab931b3c36486a8a96318c4a5855ab807e00e472c550b848605f4186476f81ce09d4ae4821289f71dbc27d82110e864c2c3b495aa8edf09c4a85876f0e92083a97cd2f90e89573625a93baab5709c41378501001e0902a97c6e7069a550c323416f82de54bcad555cb8a6217bc10982732b931da43a155ab84aa3402a97c16f04aa33bc22f8d20a8974ffc382878e9b9f07c4a254d2d8a66011c109416f82de3704696845f1b9d08f66c687f482df35940b795491a0105be6b2808d2a9205ba0c5c29f05ad05be69880431b5632ac14982591bce14b410987430e961d243a3930b0ed21c8499e95ab0f160b2406e87ef06720bb42c4818b04ea09bc11e82410d1a1a1c2f882ab04c2097c04187f52a5e074c0f6816e8be7050c039418b81ba1fbc19c82ed0b1208f4120827506460c9413785b104c2097c04185f10be61ba40c582ab25f9570e007827482df0bb43c5832103ea1b8c1a887950f1e074c3f880e30106198c0b7552f8686041418f952eab831d2c3d095798a66011c1b355438f2e20a26b2c08d1ab233ccae095c31aaa550c6928d790092111c22984591aca35a46b680f102aa55e2aa1c0ff05311d6e9c895430eb5360e1f38d82ab8f09d43b8873cab8b1b9c32388290f2e0d42ae1c25519e5570667982c92b7f095414a55bd8b1216daaddcaf117620c645d355b981b209ca046c08d1af20234a8e8d65088e3562ad9d51d088e35926a5c74f0441023604685330a6237aa046c08d2b66352ca8e844908be388aadbc333053556d628885090afd352ea8e8d37088e352aad9c08d2b6634c2037c057028201baad9d51d1bb256c62258deaab5709346ca408dab12145414795471a0202346ca82110e8e4cf46e08deb04b2379c2c49378ab4f0c6c30655858b1216c2aaec2cd05a2296a046c343011937be6f787eea6ab015c0394def843208ca67bc019004e02ea1f4c3e919ed36de2a1874526024cea6d1c74d042935f62c48832998b1d0c3a5874519831e9438893011b592ffe02c95848fdf2ffc9aa85272aba33041098745260234246db8cc50fde0f8c1f78da319cd33066db8cc50fde0f8c1f7955d17fe4d542938cc11afa37e46f795a58bc6161c6ccc5b319bf553c40747ef8fde55745ff93550a4e084c3a2930119be34262a0933a99bf2ffcaae93550a4e3304109874b0e321c446be8ccf1a0a331e9a880d5001201c23f7c7ef2aba2ffc9aa8527198235f468e8df92b4a339a3f7cdb7198a33041278d9907c20facaae8bff26aa149c6be825704261d0c3a587a50e32331c68295a70fde3422663d5692a06035466f8195198d3666aae8bff26aa149c6608d7d19f2366466195a580b21c2e06a870aab3b01c49d485689b474d545ff8cc11afa37e46d18e0b0a82016420087a50701551639587d9297536deaae954519964d546608d7d1ba215045ff852700b236daaa2d55d17fe4d54293821317fe4d542939544a837506c10a555d97fe011c01f8039196a332c66283ef17fe00e401f804726aa33146608d7d199632d46678ce707c6001c6695355aaba2ffc6628ce300724d54ad2959d1c7e0fbcad8559daaba338c9aa95a52b56378cace87a30e9a4df45ff55abaaba4c1c9aa95a5198235f46fb8ce317fe00e466283e31c0e1004ad98d9f010e56ac1dd55b3849a4d52ad5c6f317fd56965ff955d198a55c429683ef1c7d4d56aae8ce31a324d5471f95a509f256aaad2d55d26aa38fc5ff8ce300723314ad2824f1b3e164c70383e12b63378c109941b2b3956aeaae8cc11afa37dc02c8cc509ee55c41f08e0708020204ad08380ab4b55749aa8e3f1a322ffc6718039042655746608d7d1bee33143a1874b261e1e84ace8de307c2381c20095a381020eeaacecbff00720d9a9aad55d1a32338cace8e0701024d545ff852d26f95676aae8bff1a3214b467180391b36367c109807f26a94c2638c9350a60f16242c38d9f1b36381a5ffcbff2b49001e200800726124c1a5ffd5ab2b3a0004aae8cc5198235f41a186d903ce35c46ae957f1ab2568c1f18d510822358412885e3080202e46ab8bff18520c6459955abab3a3314ad2957f2b615696ace8cf3006a32f2aceccc52b3a5694ad595b19ab20fbc6ba55abab4a5674aae8cc5198235f46b88d5d1ab20f8cad555af99f2366c68455ad8a8215a2ad2d5a51aea55746b88cc11afa3574ad68d512b531624ad455adaaba35c46608d7d1aba) (ReplayFast.packedGroup 6 0xd32b24c6e703ea5922b2ac1f52ca70d34aa18648aca3046c08c8bd4ac9f019423d839cac9b1c24038564b8c2e046497e548b8936522ab24d4b529ce0d32b23c0371d1959169d48070ac8718fc96440ad8c2e1922054c0ad000602a2b20c03b00e24dd69ba881eac7f05d4188554daa9a1922b1ec8231029472617691c8ac6b1dccb1a55f9abf201c2b1dc5ef01ba09d2379c6f306cd180e301873eac730374b0356378fe258d641086468d63082435855558a5a55523b7c5f50edd56062489580a92f1394a4b42858a320a12420c52b108158963149624ac6700fc2c5563180fe518a309c0350c254cae290932aac2f1534b0b4d098a423422b17c52b262d577e29095de9b1b0d046c6535389964d4ab08c12f2c2156ae02395aaa9c318a4a7054c5863a5312a60c673298152a60fd94a8a7ff07c49ff545383f6514aa10c1fd28411fb610087ecac5b149440f562b80fe58a62c4823eac4f12d41ed56258a3614649798031071a121ab11c3c501921032a46c631291958862a6854f0db5587e29b92e4ac3b185c158561b83f613bab0cc0650731585e2ca85350a39585626c8436ac2701840f45611844a0b12450c1f50299227e44f88a10a39583e0f881f703ea26dab06c5d70a39520626983c12902582e27981d503b2130c368840eac13025c25d83daac0f17bc13956058fa22082b01c4012c0355acaeb95ff8f5a1d2aab9c0372ae5368e01c8da310055586ab08212abfb010c10955fb80a208aa998c2012b8e1cfc0029330abf31d3c38455f78e261ebaafac03900ae5342af9c5272a8d543629c804b2a1957c6025876a9013150440455ef87421daaaafc2050a42557aa31c19501554e7ea31939eabdb015c41f55eb8f461c6cab455e9880254a2a33d4670155579e3b48270a677148499d55e58a8615a2af1c03f1b45109e37884270e7d54ee02b803506ce1e8c389953aabc30dec1d755d18a4e4d1aae7c2ed2721553641187f2aa6300d406a861326b601c2a94c05d0a960e02a67c04b0a7254a2a5fc6f90f6a576aa1bc3eb284b14e49f145a5813216941ee4699a8461a629fdc2c3058a09f49d9c2270a394da60639436a6b71c5c38653578dd20d2a9a5d4230d354cdea678076a66703c421952098b320f528abc6ed09be52fa80ec67d03020c4a7f6c31f063a2a127f5c6e30cc650927dec06727f5390e19693b28de7518c2b4463781ea4eba281c033083e18dc28186f31d3a4e241f583df1e5a3c442968d8b8426351604085872a99254e2a8839a908b1c6499b477b84963ae2379c44b0a0718dc1b5804d006600541ad8e691d06080429885ed0ef639fc42283eb07be3a0473b85030de6576c1ff8401073639d2281c5870a7a15442818e750f6a1004aed4845809a2114741477b809a3a0c31b877b1d020fac422c4431cf91dee0268e830c6e013473485ed0a620804019835b0bc61dec6a285871cee0f7c73e868f26d11dee29884fd2a6118de15b804d06e218dc741877b1cea0e84422477b809a39a43bd8953006639fc2c58e809a8b4d2c9954953809a0adc1b883a7108b10f473d477b809a0adc1b8877b049e39b23bdc04d087a39ec1d08e75074e39fc2a085ed1cd214c4100803306b6559402680331cd210f473d83a71cfe0e8473a8541002e16042c98e7707b20ffc3f387430e8a1e94980838100ba39ac298856b0c7e08b47374637889618da385c671097918de31b80331d3a1c2c79582150e961c643bd824f1d711deea81818f04ae3baa390c59907b11c2e15b8371074e1c2a31bc2b706e218dc1d3844b0e1710fc7904637889618da346c5a507b518de15b837100663cb47958e9d087e3c841d08f050b171484684943304250ade025804d0066006400b80150a0a147c283853906de0db429b82b7088a10fc225858b0c6e3cb44228e6726921d1c99e868d0a024caa346d3490e8a4c043a3933d0e861f1c06f95df1e220f6c254842908ce0e746848f048c6f005400b801900660adc222843f0896162c31b8fdd0896147c7b1850704261d1498085052ba2084c3a187a50e961c443a293011b5a3ef41ce84670e8e4cf43e380df085212a41ed95df1f8118de00a8017003200cc15b8445087e112c2c58637275a446a31bc015002e006401982b70a3e084c3a587110e32035403b80710012040c03580a28c270354056458b8a0e147c28292cf22323f6c2c58f2a8c230204053458ba6921d243c5874b0e421d0c10080df00660d6c2c5915700ae0394378807f00f646847238e430066005c12482eb049649140c78321020a0c940fa813902821a340e9879506a1162e00a93490e921dfc3a587210e861f1c10080df00660d6c115829d045a48240a082d3020a0b5c0f886e7031e061c1a787930f2a208c3c686450d721854308861308521cfc2c384b2856f0adc83c8ff51cfe3d149a4874b0e221c646638f4481cb0d6c072807d0de10ade15b8e811cd23a0c726934906031d1c3a2933d260218da15bc5090a0e147c2829333056e0c042c58ff920be4d6c1ec458b8a0e147c2c58fed07b60f6425483ff0bda14143bd8637100a1c2c406477b87fe1fec400870b8f4a1f1c38c95d71fd60e7423395cf085118de28f85e30b6a18242b7458b84261d2c38c83838e1600249a84301a0fa3fdc82e85ed04260f6c1ec87430e9612a41ff87a50f8e)))) (q (q (ReplayFast.packedGroup 6 0x3b02bded7bd1ce639e42238e82af7b5ef422f84491e355ef677c844b1ddd5eee2249106af730124ba357b7a1b63fa422590e4af6b00b4106811105315e6618c9798af670b3453c57b18a5a20fabd7cff1028242eabd6c405269d4126824814123c55eae977815eaf5310ec2298f1aaf4f161c9f84f6b80b2015c7b557a580b2015c8a3576b8bfe5daaa87c07f2a1d5e8e0218e72af4314b41094d098ff63422bcfc52b02c15e76774924321a64864a0dc03b283658b29accaa30926312a24fc49f26b15e6e63382cd17855e660b28dceaf2f0b3c5d95785859e5bd2b9cd7392f095e560fa82d12f215d4607a8432ae730b44ba84907ae72124c2478c5c91132224483504ba0c6111c82557938a4e598abc8c6e906a15c0e16682d114ed222644482d12e055e3e0fa814aaf1b03bc088419983da0662b1ed63d0bd15dbe37485e8a043050c81054d78a8636baa41c6e90bd24e949eb53fb803600b4106976ea7670b6cb7393fa95ef0b6cb7381332ce65b1c9d94af595ee520c59d4a458eea2bd45228a510242587257ac7750faa5a2ca6b8af4af170d7c1ae83acaf130d7c1ae83a8ad6319940b296b0af0f198c0b384cd09615ac6b58869caf0b2bdc1658a56af070a2414c4bab951e0b2c5d54907920e22a2604cc0906360c7c5814c09968a0c64604569fad3e0a6a5eecad705962f72bc0c9d514315dfe0ee81e301364bbabbec6d90b3e0924ba5809103d14fa60e382fa80bb01741114a03899e4fa24eac9d513ae0c7450152eba5d650a2bbdc16306215de69e3851cae1f1d8c3bb5543ae1e308a4eac31b063e275207cd54301f1056e24d815aaeef07d40f689d6aeeb16542e4577386520c4abb8c66317c95dbe0888292aedb170c28e576b81f610dabb4c4d50d4d5a7e194969eae431b4436a832904f25c84188566dacda13d2b29c617059a594abb3c60923d55d9619982949b135d946c482d1059e27dabb2ca17139a0b2c4ff576394860c7c537576183aa13cabafc6e70dca2852baec39300d15d6e0fd84f4aeb3006c01480baaeaf0e240345557802a555abaac1d705895d4e199810903695c9e19f9726aea329241668a4494e32a141668a7091135c0c1668888920f25341658906ae9f0ca413c950aae9b09f414a574b812a5cdaba4c6e706992bf618d8afc98030c64600574781e20442ba2c31b15f55d0e23983aaaca71b9cb29569594fe0b3454e5509ad2a5422ba0c52d2ae9595637396548e0700e4381820ea28b016402b9144ae7f304c63382d115555cf630a861717a95ceeb0894b6addb1394b765739954e123455657378b3e0922b9ac555072d5cce011801f002a08949788068ae6330fc588831d17cd2efe08d8119177d0a16b088284ad7f5b34b5f572f8dce1ba4633572d981e123460a572b8a6a5b62602c16702ca3012b94c52b2c815c9e0b294968117022c04481e8ae4b01841cd56ffa5de5bfc018572392a224ec49f88b7121e1b7c30484e70c2a5b92721c2791c865c860ee82c2ae3f009c088570b859e5c2ab8ec20b041a2504b2c890cae375b9c47757058da21b542159704ae330b44b8c56fbadf61c8a975d2eb29bd5c6624996f6ae2f10843e5571582260b1ab89c363299a26aab88c1d7058555f6abe8648ae1f133460e570d82062c1ab85c6df03da124c08197098c125bd2b83c6d10d961aa41f886aaac7f0cac140963eae0b0a04300570391220b3c478570185ca0572b7fc10702ad5b0e16e96c2adfb07c418f88252a865b4ab7dc1670e095be628885150bb559860f6966106995bde08181f5063e133c41296618f261e5439287332cc15bd608c86172d555bce0eb8484ade31e1c17d56b3899e5acab77c27905855bb630a94e8add705d419596e984f20c42b73c209041a0b02b30d66102991f2e24994bb08c61f2c3e956e5a9d2199418e96e3905e1a6ab70c4e526a6198cb6fc7e10fed5b7626796dba98a0c740b29478adb315342bf56d780721c0cab5560d8bb25832b6ac28106215b4e36f86090c8d5b4617394ca904f209c45056cf80920442b66c36306be1202b65c20d06c617fc28e56c98afa1972029c05300e15b1e13e82c2ad8b0b3405656c384fa503ab60c66b02da12c2b5fd2f3090d5abeb578b74ad7b0c6c33296bb8c121a6ab5cc0cd03d15a46243969109015ade9d784c4ad6b198c0b396b38d365ac6a05819aad5f18245b9419f8206067ab56c2db2d4d5aaeabe8646ad53009c01080ccad4f09e43d856a582660b1ab51c12108dd5a4e36586d52d255a8602c94f52bef57dc038569f85120a5ab4ec27905315a6e0ea84c0ad33108423756978926319ab4ac2d105962f62b49c4a10ca95a460968436ad1f09e4721568d83ba0b1ab45c1192c395a2603886f58dee1bd2b43c61508e15a1608c814cad0713542615681a0020eaab3fc5411b5d591602c96452b5959f696a8134acf7185c1678648a66f00e499b5475a8ea0532b3cc6950d224812b3bc18102f210dab3ac0392ad60164381567382660b12b38c4990cb9352e6a58742acdf00e401f8e64aa2354443a3566d83ae121ab35c1d709e959a60f89667863e2092b32c7e10f21598e01f88452ad14ca601f88450151068699483bc833f067c0e081a0acc3071c0cd565f9546302c1688c4aacbb304c5e182cb1555596e1f68372acb3060418a5657aa86) (ReplayFast.packedGroup 6 0x1e6c987850709ce111c3cf83b708320354aa38cf51ace360c6b155478a3e551abbccd0f19e2341ca788d129b2317bc138479f8a0e139c2718d910f3e035468f8dbf0772021c6d2c24d1b495a6e28f881f19d232fc023937e9c8f391c725c45919c1391e3cd87a50a12139c272844708a6116422f8e291c2e34fca78985b1be937fe6728dff08b238e26ffc51f088e386c2848dff2776117c6a14dff89ce138c25a8e09103e1e6c98783b70772390404080871a36094c6d04d919b2235ca6f6d4f11ad536fe71d8d1f1c1a360c70f4d918a6a35da6bdc1b1089634ca6a6c5ed09c6139421480df26ba34ca691c5090a0a11cc1ce8ced80424eba614c0d530952b066768dff1b7e2b046a68c291c8e35ecacd8141006e01cc02b822f1b2130a66ff8dbf158235340a098551bda30a43e287130e9a000406a8d23299e392c6bd85212bf938d6044808f081d37fe6ff8e34876f139c2718587076d38d61188e4719da30a6c2a8ded09ce105c20c85e301aa30a26ffcdff045a36426ffc2311c8e1eec3d28d871bfe1f0c40087c50e262b046a68ced006e61546f680570a8601c4039933b01aa050c7258d231c6a0e84a864e3d8e261f126c3c4e709ca361a708c0810771325e2748c9389325882560d8551bda2b047088c930f76139c20c8c971c9661546f694cf19da03546914c97b0aa37b464b8e470a6e2b04708804d09ce138c2728587076e1ecc3d3985d0ed5325ec2a8ded1582384464987bb09ce325c7258e258bc6105a64bd8551bda2b047088c930f76139ca678d23083203546764c9389ce138c98783b70772161c0408c299c96533c6914ac1b0aa37b40268ac1286e0f7c72593e930be35ec3a2934930a6348a560d8551bda01342738e3d30b2392c56093e9261a142429b8e470bc6105c3dd87a5185238d4b4d93bb1c4930a627283a119da53d46ff4ac1b0b2325c1e08ac096670d741b497789583392c71e98551bda013427384e52d360ddc72385e31582128c24d8c4e95835a6c24580ff0d82139c0e281d10d6e2ccc9c58c2915821bbc64882d12d552cceba3811101da4c6459984cf19255a6e27698452c3613bc36397472d35325e71e98551bda013464b8e35308a586cba38e258872389264bd8591c9661546f683771c8e178c27184e5192e616472598551bda0ddc72385e3092e138c630585fb0aa37b427384e50f4e1ef420b85e31c8e61761d18ced1bfe616e02c837eb0b361546f69857809a14e41f0930cb0ab55246bd479f89ce55e43cf8418b0a706c404780bab0a34c2c041824102d21bc2c27c5f504e56136321856e877b161c1de584b806a01c2af3c6910a5216c227dc29f041e13ec3a185012bcd61266c9840eb08f0d1431386da8d1b0264346583f80ce60fac22c1fd09dd610e3658410b0834b5c115583f8aba0e6ac1ec62d090d51e63c482fca8530594a3c9428b0770faca9245f78bf617dc36d58398886436a880c44722011e7e3df879e81f307dc37380f906a160de33184c90d2d60d61738294a66b031c99a4dbb9b7607a2c19c1fd0dda1ec424d932109e21354bb558318a6a15fa9afc103091e05349af846eb05f066c3978791069160b631186210a3960ae2e9882ab053516c0a658278d525db62de976cb04b47d4900844723c5608e30a84910c9160861c28847303f078c208531f8c224c7caed581d8236185437383510f261c943ea8823114252ec2258646ad0f046c2489686a6e7125c1c283ae8aef4dccbc845718ae215dc33740778c4a121a03ac31f1b9d000603b800100e9529e19594a6b0371bbc25084ecb033012cc0bc5370ed502d608780b5037960562cc83dcae6b0e5cb9a98138ab21b6ab10d6210afd60461fc83f5301f14e43b5580d894613ba95ec44108b24af2c05c5050ed5601e05c84dd300d60260fb834eb00f0ccc08581bcb00b132421092b8aa0b139c1a085d52a0a09a2c01c12702ad6006a50840aafff15442bf57e5afca49d2bfec4dd2c355fee2648609279552861ce8061081d4fa6026837285631e4c3c787750f024fa4158540f85c2503a0e1c3350d5d070637485d30382099c0e181c9294107063af875d0f061e3c17e81c127ad5fe60fe84a52fef1bbc27a57f58402015c6bfcd7f041d2f8e5858be3063a30b25a1c31b168501be01b806eafc7090cbf157c38a665f0abdcc1b12f715e7e2d4979eaeef07ccbbb56838ce25a0ab63c62b2d8d5a2e167968aad8718acb61563f8cee58fab39c6312ce5538609694e0884f0d6c21355c7840e571aa83c3412a0d045e08c8116abd757ac1b357f3807e543abf8cc1f17f20c6459457ef8b3a0f52bf6d2132a9243322a6c54d0bb552361c2948cafd720f489d8455087641a2bf4c14f26e60d22bf3c44b1f555f9695e844920f55f8e0be9772af775f8cbdd8ff8afc7111c22f8feeafc30c6454657ddafba5e42befc1032cc15f769d2976eaab7021caad57db8a6257b2228c43f08a24ae2becc457089e10f483157b580365ed2bebc2ed0edd5f568519097088e4262be9c45908823c6aafcc0572bf15f468808ff308964452be7c6fb041d5f3621d9106af9714bc88c508780ae016484357c98a864ceabe3c29b2f1a0a52be2c527259d5f0e2958525222d49ce293852d0a6649cabe0d747052d5efebdf845f089247e2bdfd1eb08964782760c5ed0bde)) (q (ReplayFast.packedGroup 6 0x1346a444d186de029456093e31a92134422b8e3089a30dc49928d7709a2202c68f436f9582148c27184e506de1f14659804108a60efc22383671c62383470f879b08b21e9471d8d87096a37ec2398c7499670dbc3e28ac1088e347c6598e1f08a638c422c8e3b08be352402481b12f72343e0a9815119f7022c05d47dd8766387c71d8dbf096a14549dd845f1a911f163e280470082551a3e2cac10a46114c3cf83b70b32029422383670f361e8c3d2874d1b0e172412c82570fba344c68787c51a0d1f763ee969b30a61f1623987c48fbb57446af47c589c6139463a8671096a1bb4355479f84b2148c1df879f103e32da3cfc79b261e1256180824f19f50efe0208dff265e0d9a1dbc2591a16148c02083670f461d34ae88d6286df0dbc6f4437d807e1f9a1b7c2591a06333401a80d5049e356ca878d968603139c27180870b260efa052c37d0a0e147c560879f014a0dbc2f184950f8a0edc3ee83011ac6360c6b38d1b0362112c6934d1b876e358c0478d09809602ea180d56b06020dba3eec5e30fba35bcab587470e8a4cf4980856909fa0954af38dc6876f139c1db841719cb1ef43d947dd8bc6139c34784170f7a1f0c403880126c51f162f184e707c6105c3dd87c5261e1d341db956b1ac512561be8ac10f3e1f7424a47eb8c4a19523eec79f158218f4245837d06de178c05285370a0a1f74025941d075e1facb4997f70dde07640fd86550176555c312808f29f11fae27384e519224dcc64e47dd89ce138c1b483ed07c6314c630947d09d91256052849506dd1f061d08372892b178c24a8d870f4a342224ac4e709c6337466883a118a63184a40941c86df14e46bb80a50a12147c24a8e3119d255ac3e0836f1c75125624a87dd0e9a4df467447dbaa9e1eba3e3c02102211f0602583ed06e60e846748dfb0e373894ab544958c7a139424a844f087a115c09b8e3b1c3e5ee46a444d189ca0e846748dfb00725a821b7c7430f4a361c6fd845d089e110c6a48e3129e2387a052c53909a2178c68f8d77007e0dbc0c28ce901aa139c20c87c50e261c6cc258009014913461b785390a3e139c26884170f761f0c3d288011b0e1f046fd83a11c6218f42b747c189ce105c3e2871b030a1f043e38613197d1f0668d8cf489a331241b781850a72139c20b84dd0f8a1f043a687eb0fb61344ae88d1e89a3138c3e384d11a291f6e2718d771ade134634784d086df14e428484e709c633946bb8cf50bc6105c3dd87c10f4a4c3c3ed87eb1b0e37fc6af8d6306de348c62483df1ade110c34784d11ace06442278ded1a4d348e27283a1197e35ac31e8495026e050c21e8d272e8e359a1b7c36d06de3122672c53919ca347c2f184e7082e1f143a6956b196d346e65b80392f421d0c3a287a52602361c2b78d070c7a0e846894ce58a721f1c27395d10e961f0c406c4191017035467447c789ce178c40684168f3f0df429b879f1a3614dc29c8d731c824d2429b84e70e961f0c20c80d519c91e7e1be85370a72390428f8ac10f3e0fb41f18e391c121a3c1db930f100a4c5a3cfc37d0a6e14e4720851f15821e7c0c2880b0f8e38e2405c4e303664ff46e5869109ae32023e3c4e30d1e13443f5880b049a16dc2c48da08f3f0df402585370a72390456084e709c602ec03c808f1c12161c1df930f100a4de412a8dca86fb1e7c1be8e111ab614d46f284e71a4657421bec37d0f3e2b046f48df50f8e20146ad8d4d07ce370a6a6c7c7100a1d0c6a68dc39bae161c12a93791b8535ee6bd80bb0896391a6a6c5070a3e023c6c18ddb1af602ec01982128f8f141c98787c7076e375c0478d8307ce35346ed4df58f3e37a46fa8d029a47348c3a54df59ab6578c2738419101b1f143a6934886fb1e7c56084e71bc237d46f28e4b1a060df44068d238f86578c20c437d8a6a37a434784431bb6147c27384e50b6e13f4af184190f761e941be8dd3089e348c6ef55e381aa3332725c79f199a1e7c5608df51bca14d46f48d5b0a3e00e46f0868f049a365c10b858927dd391e0248d329a470e946914df58f3e2b046f08df5089e377a6facde11bea110c6ed4e25abfe361a70bd5e30f5d37d62848de11bea37a422e8d330a1253c46e98d5b1b0e1ebc3a682592ba2340a708c2591a0537d627385e30886105c6ed87bb0f4a361c6e9845d089e34cca788dde8f3f2b043cf8e111c8e392c02284590a1238ec69f8e2508a61eec71487a51b0e37d422394f11c2d392e723851f06ce1e743de8e2508b238ea712c4e71c49391e725879b0f4a361c723554784b233d2725d57908b235ba723ce4708b237d2723c4531c96551c723844704b2343aaa3c2591a25391e28495471c8d392e28f84e700820d9c3ce87bd083203547255853aba2359ab4dd5d11ad538463cf8ac10a12147c708969b0082114c22383670f361e949878d871bfe359c6af8d631ad612d4bbcc47308615a6e560844715821e7c7088cf50a12141c28f84e709c6359c6c18d6308a635ac7238d5f1b0e0ee63d487a50f6a1e6c1dc800306cd391ea78845f1a4d38463cf8561158214ec70884470a1234b43a1845308be1e946c382592ef1384628f804706ce578c3d14dff89ce138c708479f958214246ff85352d361e6c3d18e47261e1d343cf8ce9197e0edc2238cd519b212d49dd87ed19751e7e263879d0f7a) (q (ReplayFast.packedGroup 6 0x28c61b783d509160c0456084e50942128c60d8c7915660b4451886c0989f19c419a86aa9463117464983a71c710f561b78301014a2b0427384e507aa0f045188c4f1952322425087aa99530dbc1808c4f1c720f541e084e51462139c612848b19522b02627c3d50782139451884e706de309424583011582313c6448cb109460e9c55e8c93192d32c627384e514620f541e08c4f19120294560837f90160dfa627c4e509ce12846274ca989ca139c304845d1916531c55e8c9785a21b02518ca3107aa0f0424c8497294928c61b78301014a2b0451884970f55324e22f845d1bc128c61ea83c1092e25d6052863510162b04273880d8c12315a405d44f0dda19c40ed962087ab122c27183b907aa125c24d8aa906022b042718cad18c630449fe82d1163a040c36047c5872215fa3d7c63115ed1b0636081c503a21adcabe47ab9c72116422e86ff9bca350c214c04d0ed50f5624c83b989ca138c617848b06022b041dc8c9909c6139436081d10d6e182464d94c727fa2b1c59b810305a2209c32443b989c613941ea436f9582138c27283b906de134c26d8c9b0c1232641eac4a118b10ede644837f8c12322a1b7c3d515820294180880b096a1f14a9283b709ce13941b78ddb19b237cc01d805906fe1ebc3a687e71acd0dbe560830107aa202c25a83b7014a1f14a9284e309ca17b44ba880d0f5e1eac38986ff0852111c002800b199a01c41d980d506dd25d62238dd2901b139c272837f00b2111c66647c5876e1f141d543b787420e941db8de490170ee4202c4e309ca31d21eac3b909c6139463a84b9096a0f541dc84c7014a2b0427484d509ae0d8427384e518da25d463d8b27079a182463c982d2ff22acc08184052c1a10440f386da880b0714272860104d60a04b6d8bf487ab0ee427184e518ea12ec25c84b507720c040528ac109d613a41b883d5080e1014405964f03d22034655480b8aa2156465886da87ab0e5cb9a855119610ee618080a50772202c5188ca919660f541ed80170126125c1ba8de51956324c20884eb192d324e36586d1192532ce518830109ce13941ef83e71bca340c65b83a51ba6333406a8059083232cc1bf4cb790162b042718cb6995328c440583b9060202940ef809707b60f741ef8de5092e1264b6c857f0aa21042518c80b07722b0427184eb1462025c65d83da9463202c1dc8ac1146211dc66883dd07aa005c049849b09ba117cba38ca903d13346518847319a2079c36c841099a3202c518847707722b040f480932c4e138c65dc497196f126426d8cad98ca18246314a31901628c42718497188d28c6518880b07720c040528ac1088e386c6568361092e126c24c84dd0fba1fac1ee879f192e12240f196d90821325e23d840703d128c6560844708be34e2405c301158212d425c880b092e13a424c83b7014a2b04b10880d888e32b2405c4d3097212d418080a515821f146f28cab092e325a3f5c01b005a04423eec0172e3d1f169f195251c36112c6a1479f8a9e18a428e46bd81aa20fa1dccac107720f1c1e684e709aa126424acc730c1231c21dccac1092a16742d0850f014a0ee424b8370892b139c27183c30932136c1dfcc8d0c12323a1dcc301014a2b0424b84e9093215fc6588de50db611d41dbc4471c350c0656083010bc6148c27384170f7a1f0c403880126d90dbe6ed8dd71a06023c6bd43019582148c1b78301076e37a42298e3108b2117c2238e3b1a92387c1df84731bf6361c3d283b90f3638341b380410fb90efe07884d308650ede12c83b68773139c27183b8876f0c041df849515821e7c1db8ac0877f0efc180836f15820f9435e8de10886376c22e8d3301e2340c27384e52bc610643dd87a51b0e374c2398433078228c235ec52308b2345402083670f3a1ef43f543bf86020dbc5608259077e0f9435e8ddf08b238a235ec453089e37821dfc523077e114c24acd031bae37fc3d987bd0f8a33321dfcddf1a260efc701430186de1af418083ef07d60f8424a8d131c0637fc3d987bd0f8a337224ac0a5158212543dd87a5261e20346ff8d1508ba202a406c4e51c0a335422e94f51a6a37c402695ee892b029456087eb08ba12543d987a710161f1465d804d0ed60e846c38cd09017139465b8cf129ea0134af78d068fd734543e28ce0892b12543e28dff19a91f1627387c486031af4718836f014a1fac68f804b07c61dac70683a11bf6361c3d487b506011fae05286bd1c6233a41b78ac109ce035420c87bb0f4a4c3c6c38dff1bf638341d083df0ed638ec026845d1a911af61b78ac109ce1af42278e3b07da0f7c68f8e0d1bfe1ecc3de880c86030c046d246bd87de0fac1f08ac109ce113c68a8e051bfe1ecc3de841901aa338224ac4951a15134637784ec86df0dbc26894250d791c6e2cb859909791af62b0836f09a21c6c4058cf528062b0435e84e3038a13943f58c751a36306c26b84d5164e31ec691c31f284d1fae27384e3070a31bc68d84d518e6182463886ef0fd5346e69f84571c5133d65608cbf889e117469e480b8e36158405283af06e11c6ea0194cf0742202c65b8d070e3633d2405d4030742139c4058cbf1abe03546c3841919671efc3d4480b814a139c70b8d87101655ac06a874b0f861062405c371074233423e2c0d5083113461b780a51582134471d845d261a) (ReplayFast.packedGroup 6 0x324e9858743269117c62f892fc991f00f40c780aa991b14b4ab3934898eb0d0c1a2951b1bb210f46f54c598bde37aa62ac543053e15ac3fd874f0ed2088c005827298a3081403f86f097a30354b314b31a8d2207a563d28b088e4a02560c65f240247d4223844b23c64f8c8144a7d8a725462518c3e31a11260e293956b2866574a4bacd4b042525560bb81fb09ae06e2423c4c910612036265946c8d6b1ad4359842108de12c4405c7e10fa51f16b7d814c8f5f02e41fe47ab8aa20e5a3cfc4d72c351bfe37684d509d905fe26a931882f705fc0bd40a5814a0b441668a7c814b029454d46b78d36508cba4467988160efc207449d8302074421a849c8ceb060424ec67d0621125641c84878f2e0d3a215c625093a211a0e2caa318962c5c0e28c4c87ab0c745f04301899e51c450141c5ae32302a099c1a5022102961678bb480ef2b04052813300ee071418084ed09ea134c0eb81d907aa1adc207840d0daa17642eb835f070a121421589550a390f56099830100ee13b426a84d3038a2b0427384950c4a19542be8c4287730e8c1b84301838a01dc0998301014a2b0436486c72d9a0f541dc98452c3613bc0ea81d7098613049e38487071a19d433c83a30fd61bfa1dcc4e715821bbc37683b900ee134c24a43d587721bb43778ac109ce0f52202c6cb0d9260821dcc0a500ee520456083010266071436586ef0d6e102c1c2839106e215fc20241c580ee139c27283b9038a1bbc644948118f1071609984f503fa01dc27684d32eb61e7c0e681c509ca306c5938ab3063e4ffc37e8a028f3f04cc03b84ed09aa134c2728c7a877301dc09980a51582139c272879f0c120ee427684f509aa076464586b7081d0ee6560860900ee139c27286ed07711ade35b86748f3f18d403b813315821394365879f09d91bfe71684571a851ade1e0930d009a32fc68d84b50d6e115c2258e148d6f34f421e8d3882f705ec0184679885a10ac25a851d07a600c40268cbf1a3519d633a8453089e10f46f084b51bb519d66ef844708b2385425a8e28880b19e471643bf83be101c26240778266138c272840500ee1adc64d4077880a1bfc0998301014a2b0403b872f077e0e141c8857f0ce91cbebfb86252de51b0637e834c880b04cc37f83011582138c9fe86ed09da13d426d81d703fa10149908077090a18943608385188d1b0627384e3184e2cc455f8bd1191a040c16584930d811bfe09984e309ca1bfc3978c9b0dda13b426d8c748e5f04cc27284e30dfe1ade35b8ac10e5e1bbc3048c988e5f13942718c2f2eb62cdc18f87ab0e5e1e449ff47ab89c613949c08ac7039a071450146ff82661adc1808ac109ce138c0e681c500ee0e1423e8c270dfe0efc64797f70dde5fe4a6581fb09da2afc1648b31098e040c18f982e8dff138c27386b715820c040998077070a1bb427684db18dd01de27384e30dfe075c0ec81fd03f6121c03b86d50822309c6468abf1662040c2498c968dff5fdc27a86c90d961bb4243981f077d1ade2718c4702662b0427186ff09da1bbc35b46ff8dfe04cc27184e518b21894b6846ff89b62b042718cac8d6f1bb4656467988a6379233ace1b088e112c37f46538816103436a81e309110ede08196dc86ff102c20686d128d507460c094148267074409983b706fe19d427384e50773322ca408c7a86ff0dfc37783b729521284bfc813303a2122c18080a51582139c27283b903aa075c0ec84eb098612fc3d586cf0da210d4329840f05862af45978c25179e0b2cb7b43b986fe1bbc279837f09420edc269813319510ede09984e309ca0ee21bfc13309160c0456084e309ca0dfc25183b719322b1c3048c9b27fa2cdc08186c105a230ba1dbc13303a22b042728675076e520433c43b789ce13941db46758dda1ada1bfc133158213941bf86750f3f134c26a867998f2182463d467589c6139464c8c7509b6182464d437f8266138c272837f07730ee463a437f83a20dfca3e960a86ff04cc18080a51582139c2728c6d09ce1394644837f0f5504ce0e88301014a2b0424b8499026619d43cf86790f561ebc1df897529491ebe3e2840a8cf32b04052830103a2125c24c81330cea138c33c479f9582029418081d1092e1264099867509c65b643d5867989a632b21dfc4e709c60efa33ac4db289e1eac0ec880b0cea5b64207467589ce138c62841338932125c0e880a502661bb433a96d90cf21ade26a97612d0519e627384e312f631bc4bc840b081e11e41c881e70cde1b6a33ac497014a04cc1808ac109c61eac26a8c468267029424b849903a20c0456084e702661b2c27487ab0afe154420584948267126424d81d109160c040528ac109ce138c0e28675295204cc6388ab9130626145958c870206133c33c86d50da25834b82842b0c022fec13596da8cf3102c20784730722077c1b784c48267139c3048989157631cc59681030d820b3c5e68345026618c49d986790bae1b6a33acc7f0c1232021eac80d18a90dbe33a86790a390746245836f07aa28c424b849b093232c405283711582324c0e884e3156a2ae43048abb0dda313a0e8c3610602029427384e3038a074435b87af18fe31c46108983079a1e7cc1482cb15ee2f2a3d7c36109ce138c36082cf05a2306460e8bb1079a1eba658c0a506021eac5604a3194620f54654c4e51889))))) (q (q (q (ReplayFast.packedGroup 6 0x478421e91ea9a0f01041b34d03873e143c1ee4d01a09a115c93a4cf583fa13d2217c35f071604b42174cf18bde09d2217c485085e1472674c5250a861bca670d0bf0c7a430a66ec6ed09b613b266dc0af0fb9336617695c3048133567af81911fe932be1f29518856f0dcc15b837098ab17bc62a4c938c625a92494d39f2c59207625a976a8fcf091433d83148e3b0524abb460d80ae54f22c6c55d045a1ec411545458bee10da27fc4b5086d13e6920845f2429109616e829287d307f409382e102bd0c8e08c871d2d15094e18c93e6833b059418e819c831b0b2ca23400d831a36c4a8e8e13001a389c2218e32801b06346d8951d1c2638cc0068dc5051e0c8a006ce33031a36c4a8e8e13001a004412983232b12142413842539c6606346d8951d1c2600340088d1104a638bca1b8323889634ea129ce33031a36c4a8e8e13001a00443488529089634ec02695891ad214241bc97a71c0106366b4818d04d6094c19182991b8a3674176800d00220d743f786d306861b34a1b8e2f04ba4c9498e852d0b1214142868537304e38cc71585ef0d22150c49493308647076c36684f084a7094c01f824d1a2109c61f693e284a70d0c6c98e01049e38bc2c3825284b70204a314253831a371429682130e8e4cf49bc8e32831b095c717824b1b3a35a412a8d1126921d2c38c937b19b500366b484ff1b62011c299800d1c5e32bc3f783391c6617bc129825b1b8a1f9c3a1874926161da440e878b07d21a0430684f90bde0bb4138939b273a09d4192832305560ab42c6859104be038c0c6842487d3003471783e909f3093c6ce43e9808e1f9c3a584591c4e1d243c587190e861da498584ff1b6217bc0068e2f195e1fbc19c807f05da09c49cd939d272209d415582ad0b1a164412f8e0101c613e41f28cd52bb1096e00682571c5d094e6b4800d1c5e3444129825b1b89094e0068e2f04a6367427f8db1008e1f9c176874326164e447008cd507d113fea8e8e13088e38ca128c2d109fd00360068e3283cb324ca7f400d868635a466c8dc5001a36746c982511c0209bc688400d99b237146b4804708be34ec22c8e27088e384ca8e8db10bde14ac1aa87ef040632bc19c858904261d0c3a587470ed21cfc38c933d0a8a3374b038d9101c60bdc0f28d112a0600342db41e583ca076cbdc829102bd33763f781e503ce076c0f0829f052236ea66ccd69008e111c709951d1b6217bc29585a906aa1fbc10186d306861b3418b8691042e1aa43a187470ed24cf4b178e011b3636742c482ed04e21cfc10e8b64843f1da410185ef01ba1cfc378821f2c0d335622384591c2612d47134cd1a8720a22666c5090b910be60b282f8999754245694cbf83ba0c4265dc6e302ce13346e74cb786324f9c0b2949e996719dcb6a42718bde0bb41384cb18c4e1972137c52d04dd32b649b89330061226644c8897006132ae3d884a699531084a5d4c9b83ea516a64cc0e7309d31d6293821098b33f6431f8fdc958f16641ed48898ae615e428e48278d9e0c42345c889126e26144c488f9113207d436f97088be359f40f445b184160972280c3f5302a0ff227fc2cf0c122eea27dd76b05290d1e29297ca84df00fc6c5423f891a124c566423b847631e42478ab8847712342498ab284432b1c924421b8a1e141c2bf411d8c4e0b0a072c27b057d0386373811b104e608a051c4a302b9003601f820f0e864c2cb15825f0b1214b43a3933d0ed21d3c3a682032cc64d0c0f786e10146088c006805b0be21cf2051c4ff0a9209cc3fa80e103a500461a283390fde32ac6ac80e51b82092c12a825706660cd46ca8d011bce55442c493490e8e4cf46f580a3002236e4118932b1bc500462c493490e864c2c1208747267a1d243bf874b0e321da49bb825f04c214b401f8010814737ac0728dc106860d146d5951b051e37642258d308023162417a82f70bde0a7c139801100160384383811d014607c40f682d28147028c0fb8aec823b074c3ca87f5023a2eec9eb85b0823b1b8c36f82d481cb35641a180e51b2a364c127824d1baa379c68085870a5a4fc43488dea81cb37ac18b823501ca0bb46d5808d013a09746ac803f068a0d0ca8d8dd90fde14c43f385ed0e861d243a7881d0efe112c698828d2b1236e42888c751bba047410d86350c7e378cc1883a5199637442a594948437569c16a411d9ab203941768dab011a0d141a1951b1bb200fc3f387ef0e861d3c98585ed0a620d6caa88203023a1cfc10e823e823b1fbc27e82390442015c66540e586860d1408e8dab2a363764072828d2b6234c2072c345068604746d5951b1bb23564046803f2aa21fbc1018cab067236e410787430e961d2498587190f1608ec120826104be13f42c8826f04360a9c15280e51bd613e40c681d30fea0d1c345832289f30c9405183210d1607dc97e426f9ab2023401f87ef041e1d0c3a794951995047608e8d592b1a083c6ac411d9ab21fbc3a1876904de04746dc426f853e13ec002826e823b1d0c28084f9023914063b4930b0482003c62c8274823b1d0c3b4930b0fde13f4280858d0b22162413a8271001e047407182ad0476097c6f58de704b234043a293010e921e2c6ac8cab0fde0d0c19c823105ca0b9c6f18ccb0ad23264190832317d22a140c6868b2c95326637487f503a607d4afa4c97a9fa) (ReplayFast.packedGroup 6 0x375c164966908d1375e18e86090dbe199434d882f0f02531413582969bab199403a86df063a182434d88370e6603fc9ef84689ba7194c4cc4dd19b0e374433289889ba3361c6e884cf131137466c3807513121b7c18e86090d3620e43cb93ff08d11bd637a80729b0f1c2c6c34dcbadbe20c26e2c1f52f21361e6e286ed27fa23c46c384f308d207f46e54dc78dce371a6e5c0750dce22a401780250056007445e889909960c646e3c2d12fbd361e4788d871301121e3738831090e1fa26c3c8f127fa22f46c384689b171b941af8363127e1fd430a86171b1625da6c3c0750dca23c46e2816d0cd60c640f884c7005e0094015801d10de60246dc879502061e3444c8d87101937164bd88f186ba0d8426d88f09a471b5424449b588425a8a4d7c5d310b9269e7d78fc5088e3f5a4c2c40106ba0d7c82b84472085232e1af836106c64164200905290fb22940884075930a371446584d3134e136c4da8663098e0d741b0887d03de01d41fb85a91a4611a203acdc51196134c4d3816709b626d44d784c7013a01d42344dc586ba0d844c283f304b20fd246ac33d068223526ddc35f06c618546dd4dc3865209e414949af8dc21b7c4d74dc1865652124cdc4e509c6266a446c36106c622324c6c31d27b923f61af836311fa52c44c648d986be0d8c08d811911b136ee30b88d891630d7c1b186150c2e22c211ec5d504792d0e05c8b429b571bbc2784cbb863e32ea6cac6c909e9342e6858453087647e2073c5f501cd22a62459789115125a60fe8dba915336ac454848d2ff225a2454c8a9091e2252454c48d1152122c6ca4dab9b56122cbc4895c9b7f48cc21d921a9197232c26e89848d2f1b8c34b4dbb8dda13d2454c48f115136e6a9f98089b6300bc012802b003a220c26e88989b57122cb6686c906be0d8c6d2d66b090536860f881670335367633186e30d35366ea4e94c49b33120c364966a8eb3189c16042758e9e0172073c0e705da09d43ac93909b2f05d41864d878e16229426d92dc9b07080401f8081285535a6100852d0b0e559265fc1d109c12536255886712f51c4e01c84278a5a36621dac94d2a9225341da829d084e0b6cbc4835d06be0d8c87490bb08d2255c389881f0a564ee48868d8322111c4e02c803b0f361e8c3ce874f0e264c0403982d129e6442c117805d2115254613c82c1057e1b3c65f43b5929a0ed4213d5491d290ed6bc4894d11ea25444278519005e0d7c1b08363007635a4117914512ae552487a90ff21d2422c85d854b053e42ac14482eb1b2212ac8848d83221a14ac2c3881f0f361e941da84269b070fc47ad80d510d535a6bc488f5129a254401285131ab708ac119495185920b9c172896908d2225430b81f50dce04641a887930e4a208c450845f0c8d25361ae8ef106be4924bc4894d23c60b9c172823121ba25a4234889524ce00e40fa82150e861e94c0e94f4929b11a41ae90dd05920d74778835f24925e2401c820f0e961c44abb82cb05a223d44b489478c4e532a1dac3b52a51250e295881e927f174c46f493b86ba0d841b19255088e4a6249bd37500e5243e36786c70cb101762a5805c921741c422492b291b3242ca5889a088d311a44a8835d06c2236449b88f18b8e0fca46cc46912a2136c49b48b789165faa234c469116e0d741b0893711231374433c0b907e911a623481ef10cd11a64878469129a1b7c6b489371ab623641a08d8312761fdc3c194c504d61fe40b2894706c20d8c3958d87127e046c090889111e2365c4a184d3097a1b3ca074d9791b20d04234894d1b061b7c6b489371ab624ec3fc890f02ca251c3958d971b0e0bac0c28681099a5c8a6cbcd87127e243c18e8469129a24dca4089431a9313346a4493b89c6139c4a194811275243e6cb81ed1122243c49f88a582522292487c469129a1b7c6ad88d90682360c1b18361121e0744b7089429b2f35a41b18361121e07444a1816708d2253436f8d8311b20d046ad84e30ff2251c3958d872dc224fa6c3c11306be0d8ca5888a511e204644484d6986c20d8c3328d689ab723641af83610b961754205893a928f2364060886688d324dc4a38d6f127e356c4a1846910cd356e37784d31ab511a6266866302ce138c0f788d90182174c370834106be0d841b1935308425b843f287e11b0e1ce43b1831d08d24e0c20a882d24f11c2e26a870a9b2b15f4bc548a586be0d8c24d8482911b22940e8888c9b230d841b1891303a225826c5d4b111f122c645894b111851c2e1b083630e15361e1ae83630fd21f7c39a882f1406066c9ca889101fe182489d84a51299360e1af83630c2e185447894b1127d35ee13c82949aef135c6a64d73894233726b7c62509325b326b5c31d29bd35a6487866303a2250a6b3c35d06c6358e9589265088e4b0a6afc1fd09e5356ebb094869ab30b44c0e4d4d82ee521a08ec2790239352ea4e897e9a93198c9a986df0c121f7cb714d4382e204240dc4d3f8bf610c269ec60909265bd2236c11b0e4a1f54450844508d934ee35286a30db534e618d94de9a6b16542cb86da9a67022cb5c4c078b8a16fc28e4b43866606f2580d73116862c0418f8c0696870c645a14d318362586a693c3330531347e377975a9a37024404985a69a2b49ccbe190e30a424382689d10b0c7e443a688d643258904b609684849a17)) (q (ReplayFast.packedGroup 6 0xcec0b3944a818711a40fa82cb0592009428586270186390c28940c3817a0d7c1b080c10186146447145139102142c05e82c906be0d8442e8879135e144c28cd7210825144e371802503920d8c1b081d1018e264447e811d04f207743ac82190992108499687e50fd21d8c3cb8265069e08d418b830c8a172344060886089b3189c16244b18e0a1cb40cb422189c612c203ac03b126d00961af8363004a08843768075092e3692258c1030f8901d611088f112ad009611088f127fa136403a8973004a376c4ab4025917a00bc012802b003a22640888103119501d611088f109624ff445e816709b225dc385899b00ea00bc012802b003a0d7c1b0840d11be21bc05e834103de255c6ed88990236551226cd2db09631a2c1b08363122e07444bd440391520ed21bfc42108de071c99642218d1601d443e837f0806136445288830962134c1108401113a361c6ed868b00ea142c46389ab10ce2232285c5190a1601d428b851308422684461889f10cf5c64234422188921a2c454802f06ba00741af83630442372c82b44b180ea219c36f837f06be22941b1928910fa100471088a92566100c26c88830d160d8444e84b1094636444ad88b912ba102c30a85cb2dc1220e345836106c62612258c363005e00740889069008a01d436f835f2512100471084c70d160d741b084d31156198c44184b10fbe20bcc1b85a926fe0fdc3cd930f2ab609348ca48ab918e040c44648838dbe01dc1af836102ce198c46088831162230c20594bb0b963602433c35f114a0d8c944887d0802100c345807506c224ac467896f03a226ac0b38866914b01d4304896f080601d430488cf06c60d84345892b03a226ac0b3837f08be111c43e88a9005e0d7400e835f10ce1004465893f0441219e467807706be0d8444e89991342103420588eb110202f4365834103de4e0445588d92a891366201837f10fa1364200868b00ea22a4017835d003a0d8c44e8867114a11046b393cb0222128c4b78d91300a2572452c8a9005e00741b192b92566116c8348111094625bc26788b890cf01d4454802f003a0d8c3048459088e117c4b78d67127e418a26cc35f06c6136422c8447250513661af83631149100e1bf887d06be0d841b1840309b207ec27986cb0816219c20088a5a512110494848678d1625cca47891a89b3219c201c18509b2137443e807700ea22a41af836106c626244bd86df0c12198c490842112ee52c432988a511f225cc6d8833f0c2e0b3c2019636924301dc03a88a906be0d841b192b325123884274840112e6255c3299381130225dc6d88d8b0fae52ea26cc68b06c20d8c26c437f8d160d841b1837f12421364490837f00ea24ec30484dd131124ee490837f06ba0d7c1b08363274e498c49d8421129a25cc3298976929b0dfc26e8920927713744bd492186fe21f41ae836106c635344339271129a498a433c07506ba0d84304886686ff21f403a835d06be0d841b1893b06fe24844d98609119e5c4c265925d249610842008dd3134126ce1ae836324e2498c25588c7099e5c4a490c68b00ea0d7449589210c121324938437f8d1601d41ae835f06c20d8c0e8837f1256246c30493a692771a2c1b083631276261665f8916927701d4454802f06ba00741b1893b24c6496c30488cf12de128c08888ab0206411a49dc8a906ba24ec935836106be4e9c3458075005e0074269889d136610844638d91094604444c2888c936722a41ae926b0a3200bc28585170a260074461895d0946044444f89858206414244ec35f06c20d8c2338653114a23f44cc88c12e16227249dc87d0d1601d4017801d06be0d841b18609089624ac0e889ab0842268432988a5133204444c2487d8d1601d4017835d003a0d841b1893b24a649643048443089624ac4c489b3208a07444d584211342137443e493b8d160d841b1893b1ba24a8422089b31bb2136626c81d1122d37661b183611ba24a8422089b311524a9449d84dd12f6255c210849712ed374649d80750c1211644c484dd136524ee03a88a9005e00741b083631ba2182449d844708be416408884a312dd374634588a9005e00741b0836325424a94224905f1b97044445284a31b0f25742108d9093670d741b0836324ae4a6c22392a8927f128c08848918c2e0b34323469ba42a111c917468b80ea26cc332833d06be0d8c6e58d77112225ec271868b296225dc423878d1b162602345c8911366372c6bb897b1b0e1a6c03a88a906ba0d8c47c86171b7625dc452893f2ff603fc345493f915235dc4bd88f90c2e36ec4bb88a509c61b7c332833d1b620b3cb6988210fe224fc4c048919122372e03a89b30dbe1a6c45488b108d20c6c6e5888305a207d4b2b96d29b971a6c45483b5094622e26ddc9b51016211a4d9c69b1b0e233c4c4889186ba0d84448486790ce262234dc0751b0e374434d8dcb1b761b944d94dcb86c20d8c330866b1356134c25e4dbb80ea0cf46c38dd10d3637646dd835f06c20d8c6ee8999290223ac4d98653133626ac2e98dcb134137766c3869b1366361c34d888109ce01d46c3869b1b760cf42e8816503de030c97e88d9115625bc6edc4a32f1137661b08363098e132c6ec89aa8d37133c34d4dd9a90e375e25e8dd583aa20e636384f2847b139c11e469b80ea375436f831d0cca182434d88390f2e) (q (ReplayFast.packedGroup 6 0x19843318665061e247c4918863082a2454a40891882d3220c172823d0dc6220c16483510f1e08c4197816902d60acc30c85d308570cbc06082c906a21e541a0854900ee105417181d3110e23cc47d8113023610ac47f461985b6240a2a4c32f01821e3c3ca8341041a082403b84150fe2074c3078113058e241447988fb0c2a4dcc47f42b3865e0834104887710be174c649884f10b621cc43196ed10f505ae11e86e311060b241a881690f261e54118832f02d609dc42981191b1a21c4173887b0a2621a4248937310e509de1a8878f065e0d0403b887d0fe1073603b81d282d70cbc1a086c30ba621dc45380c10232074a0b4c7930eea08f444182c9065e083410581c702c60c340e686bf0ba6248c428831b02d205ac16d89030566098484a885d1d550736106820b02c60c340e681c90f1e1d7411e86e3110608c4197834104d2099c3f88549110a219c30f86150c32225413b875105ea3aeca4a92f9111d1d46476885b124909de1068e8b214a52543a88276912b0c6c16d88ec84ef0bd40718276911f00e410748678f1e1d740e4832f04ce08341058163061a21cc48e8867133922163c7875d03920cbc133808304d208341058163061a22144248863063605a417a90a510ba3aea442c20d0412324c3c7875d03920cbc13483410dc607343f885490416058c18688851206248c30b82ad0636429475d91ab111b00e46d748858f1e1d740e4832f04ce08341058163061a1054433891126e62462433c31b05ea3aec8d580d50bc63dfc12c91ac847b0834105823d02c60c34486816502da22d44a0886728a508f6441888d128a1b8419785d310ca03044428341041a082411e88ef1926216c170893d1292223c272861502364bf211ec883111a2514370832f0ba62194060888504620d0417282e7111e252408c86172c9608f42728939127a4dcc496488d90ca07cc172888e910b198433186652e39220e106829491031e3c19783410ba61ba43f8887d0c3e21ca43ec78f0eba1e541a080c103ee20ac43cc2af03a521be371980927fe2152435c1fb09ba2182433c0b912651c1e17d870705f9218637784f290bb00e4bfa485b841a0824171875890b31ed4aad484f841a0824105830f061a1b3cb46483d813a0972383c2390e0d1f16bac825c8f5b0bd43bec2f705560ab497e47538c1e0b1a39cc86510c60c6442a470baede4e949ab470183ee5e42359c4dd25c51a8643b886510aa21fc43d886327ce133ca1196bc8d3f4ebc0bf469d89a60f7230ec31b301115de4058830869b187c6dd43378c12491a197c32f069a0cdc456434d865e15ac46988d711ce1ba410681f106320cd414c829501fe0b241a687950e664f7c263832f0d5e171c46e432f91d2235c19788ad063e07c4473820d0aee599c3ca87330c3a0a6407f869d11a6047447284cd1b411a7646b93df099a2374472948111c2105442d461d91d20cbc45685770652234c30e869d05ca221234ec8d703e2599c3ca8733063e0594501461d91ae07c4b3387950e66083414b80ff099e4f7a2bbc32f115a23a410682c9052a0a5c19488d302ca03fc46b831f03e2133caa0432f841a0cbc1649764865f23a419788d30cca235c18d88e70dd2083419985770532042c44281f5104a1e44408869d0992237447280b928a516c62668d9c865f0834105832f1b2d0cde19b88dd0b8e02e42d845f5866a09722bbc20b0b52097405c88dc823b060408e456b841a082c19693d48a2f1a84359869e8a270464392877508e30534b4580ff297111a629995ec887311cc7de44238362023ca0644038a86149c2b543b5a27620f445b890a86c71b8c9a5834a86c35034a6c435f9d823b242fa8f1a86bb00ec420435388a610f492e4315889e113421c9262823b0834105867d0629030e0f881ef10c901b6b078348804b14d42e4401d88d2030c45483b500da0074012835d06c635bc25282e7112a25740fa811b2f7e04720a5c1f5023b15dc450406d86be00941ae806d12c503a630f89b4803b00740618895004a1294201401d803a030e1af835d004a01b62be83aa80571bac32b401d9152030c1af836311aa0474a58801d122621ac46d895d005607cc06084e502361c14391814b01fe0d741b197bc805f1df43a2401d91b6007410c813d028e0d7c1b1811d2962030c46a891310d6257427289630182174c134876503a600ae0b6816512c235dc45c401d827a051c0a08025023a0d7c1b194b1053a00ac061851704922354454813705921d64135886b00d601b448988db109e257406084e5005e258c2e9801d06c208dc074835308d10d861ae835f06c645fc8b88447230900be06089630ba6007402e854b0ea61eb4ac1401d805e0d7400e836304d2156c3b2811103a635dc0b6896086a7525430e84710fb21e5c39582ef27ad03a627283530ea61c040b48739084603a208ec469059623d2061c0251152047423482cb018623d208ec4a10769030e28982c9004a189c721811d08d2030c1af836329621a2c1b082c910b214661958d7a86c30d8c1b081d1133614644b781f50226142a28cc2eb1b21144e28c85128d171bbc25096c88a33009445483b5094210544b14513818611a4164802506be0d8408e81e30a32009413c811d0226189c721836306c207441af94b1133607d44c889990a16230419582948a17) (ReplayFast.packedGroup 6 0x834104981d0c12262c4488c9311f521f6a638cdd289e35cc44d848b092e07ac4ca89391ab2262a273c877119207bc19785d509ce030c18b8341041a0824371886f0f2a1e3c6c687f10226183c43e82c71205232e06e856c918f21740ac48c380ca584a460c1810cfa0ca4b7448bd830219f4a668435062122e60fc93bf036922de0658030865b0cb445495c8916302cc0578850915b059c99696652cd10dd629b804b07c60e8c1ba473b8e760e022b7c6d50d96195a2b6c2011afd13de2b784f70ad917ce01b85f291571554c0945778aee03a200ec01d180d22a600e976c9113007444448a7803a609a1b7c01d06dd05ee00e817a914b0074a244571803a15c244fc01d3059227600e941691330074bd54895803a5dfa449c01d2765223e00e8af691170074b994887803a5cea442c01d2dfd220e00e960c91030074b0b4871803a52da358c01d0d6119be00e866e90cf0074978485d803a4bba428c01d25e500c600e80308a3b007428e484f83fa6032136c26d0de1212e07f816303351f16106820905ba4f4a3d6c0dd0bde571a3a8c1f52fd11ce60f086da8c3b1b8c30e45b1863e16c21a9c44f06a51cbe3718d388b1b019c2c642858a360a121f4c4a307d10d1e29983468d7f149cafe43b9811e28c2095c5370771039609580e48d5b1264397469f87c229f2333c5393075188619f964a8c370c74b584549899a5ad208bc207022d13960f68a02895b0b44b2a42858c560a12228c6e32d7910ae19f949685ef115c228417182e25d4a177c0cb2ead0ace31096d084ef0b2cb2441698dce5b12061c0c327fa05a2061c20d018605ae11882948187030c42a832f01820acc13b820d041605a49ea80c311660d040b588b5119222bc0fb85d30dd24f5c3c780770eba4e0c3d6882a856709dc061884b041a082c0b493d511660cbc1a081ff041236a48ad90a5224646ac11c852704c2150c108874302d61cfc45a88c910aa22bc333861b03ee1ba4a724277841a082c0b493d5018622cc42a88b5119205ac45786e9065e174c0fb820904660b24a4c82f105de09da061c32f056621dc2e9842b041a082c0b493d510c6059439c886501861ba412987950f1e1ccc17b80ff032e027412e85c710d90bde106820b02d24f54431816510920a4c17282f70206214a17bc781065e0d0410682090416402c69790191ffa3f9c81e8e7105ee149c02b87070fe110ae215832f056621dc2e9856102d20834014820b10ca030ca4182310b524fec149825d298e5032215c2b3041a082c0b493d50e710ace1978549085607bc0608169041a082c9ea834104120acc64986ad0d3e248c4ce816509ca12b4382878f0d7d12b61068209192612b44ce469f841a0824649832f03de03040b4820b27aa0d0428d802d0ba61ba49eb878f00ee1d749c1882b0ea21c140b181650d3e247a3a8c32f0ba608341048c93053a0d0408982bf058e183c3f88751041a0bdc852823123563aecaea92f92ad51d46106820b02d24f5448f891d09aa046c44593c112211ab610682090566324c1978549085607bc06081690dda082c9ea834109c6059c35685d30dd24f5c3ca878f03a6044c163860f0fe219ac48e811b11164e0448846ad865e030410682090d5a1afec0483490dce0b243ac89ac8d5b08341048c93133a138c19783410f2a074c256c11302360afc17088a685670cbc2a4842b03de0304106820b02d24f541a082090d7e1ab42718167095a248c48189ad0cd61b9c166861730121e5415881d302320aac15944ad82ce138c254832f03de0304106820b02d24f541a0851b005a174c37493d70f2a1e3c0e9875d0f024e0c41587510f8a23b443e82ab0fe246a42568437234d1f1619785d327ae1e3c3ae882b27061e0437484e3018205a437683410cd625fc3f8877d120a185447f84ed092e23ca3a8c16709c607bc19780c1041a082c0b493d50682136c48a88f70efa25fa356c6bf0a9205a43e280770ea20cbc0f7842b27ae1e3c37485d302d21bb41a0884f134a240430b87f10cc21ab42e38978909f07bc21593d70f2605a4376851b041a00b400d86ff09e6122c0ea81fd26325d1c9d78297092e0b2447989650a26224a3e2c1690dda268c361c67109aa1aaa35fc1690d7e1b0c3a8c4db09aa25e2361c6ed0a3600b427684f3094212640ea895f275e4c6235fc6bf065e152421581ef018205a4376834109c6059c36186e927ae1e540e997f90ea213b42508499177e224a3a8c1ef005a008c014801b098e136c6dc810311311b0e0b485c712f91afe0b4820b0d5e136c3e246198dda50b2215c42b063215260b497b5298e24ca0b5c20d005a082400d816a88570834105816927aa00b4104801b085623b40b5c2db02d510ae106820b02d24f54486842b111604641658923065e07bc060820d041605a49ea83412f221e3c03b84150e0a245448c81672902247a215c20d041605a49ea81fd289e2452159d12905ca229a11ec90d02ca22d20b5c29327a604420b4c20d0416220c164823102d2253c4d8887f0dd207dc1a88077082a25ac4cb937302d6249c187830d109e19840b18881121105ae0b48883046226c443f894f065e174c37481f7082a265c4b59373133e261ca4089a900ee03041a0816d0cd651fc21582e1121105a6441823d02d207dc0fa82e510a505a6106820b02d2)))) (q (q (ReplayFast.packedGroup 6 0x3a040a28f1e92b3481c6884957a73239340a28e5e8893112422f8fca929f3ce47a484471e7d25369cc8e5492933e4431e8f92916b22d41678bb0928b22ac1cd4941a056481422591f68c5718bc315851c927f05ec261493d8c2e29ea49dc5a10db524e622f845d24dd194601381348c9b193432886da922f030c337890a922b245c0a4891488ff019423f4927924e24e49228641246d24e631f8643247524ce5a982cb14d924b631f921a913f227c32b492b82a2054c0f44927a3be476c31e91d6924b30dc5f38bb70aee30c2491c63f0a463152490c90b0d9e00aa48fc6270cad24765dd82cf1541246e22c924491eb23d47d049198292050483749179ce205147714915828240e2489cecb2042475a488ceb302824042486c2190fde07a4433984092171bac354490983be24160ec81b892071b3c3638656920309fc01848ff945a182451748fda19223e4ad14287850e147247dc281052923e68648401218d1bce29286f291ef015c2a1959c91eb18fc7d248f396ce29841688b7e91e33d7c31f8f6291df03bc01848ed91da3d842908f5e91db149c2968fd891d727e451282cd141923a604b81e891cf05ec26044bd86de12f2472c0f30269238ea91820e91c35424b4a8cca91bf30ac1658bd291bb1364162854f0afd236e296853120f92366a668d92908b00fc42288d491af214424148d5807e1842469c587191906862c381a091a3303420a8c128e2b55a4628871486070c0c184825c919f036c56643dd8b420f72466c6950b6923261b784c2879305ec1e4809a82fb05f4462c179006111fe23f9456917f025c1ed48bb8a6a32ba45ac2cb05a22f2a459c1d9283122be0fe92e6915b4074bb548a381aa3baa44dd3c30b360fda443c3a1087121fe36484f090fb1bb426a84f090f7133c429415b83fa04a40ad45d783be4dc48a585d70821087e01d821e90f3148c97a4877ace610d243ac87510ee41a422c904690ef1104221905090eb412c83b486f8926504a436c09503d1219616d888690c70f641eb85a10981217e42f88630292050c7f248639d120514734485faf5e3a5242ac52d0421214e36f96ba909b040c24997848d8307c418c86c127bd00160078005014d0eee27e83ba9093178c9a14835a9f657422a5c54b0e7d1ee63a293012b591dc61f6961e8ea70fb497246a181aa59d2310c5750a3916b606a932886ff00e49aa432f8d22210217dc29f00b90b1e14f8c9884eb15441cf423d84ea1d0a10fc0d51661047608e8b2283ff010c6d741d3845e0b120cec4dd2991047e05c81bc823b5d1458340db9fda291c18d8a48814320dc3c688350faa0dfa02dc61f2d4500b6144828b203900a60618029005a0cd443f402d80520474061833306520cd40168927119a26c40b281f7065e030406183170682083410485d30dd24f9c3ca878f130e1d743c0882b270652044d484e312fe19ac0e9877d0fe2044c3a98908805b030c19a894e8053030c18b832f041a00a442488770dc22194199832910aa21bc43181f10f261e543c787910cca05943ba87330f02204465b82fb046e08e402d85ad10da00b49ca9799033603fc01e82972ad20b9c17282db0e2a21ec429885f043e52d2016c11d099a00b202dc11d1ad61334436802da90221d2014c029023a0ffc061831706660ca401689451192248c0fb805b2902268a02dc6e3069e1e4440887950f1a19942668cbb27f2509c421934525f621f2016c0c3023a00a4194833307fe0c5c197802d116624349f387950f1e1e343ae94812706247c41693f8805b1b8419785d301860474194833301820ffc18b8341041a0824332802d014207dc9eb87950f1e1e5c3ae882b00b62314271816d03a61fc443c81130c1e0b1c457405b899e0cbc06081f70ba6030c18b93d70f1e1d74415805b02ca1994370820d1b7203fc14b82e505ce0b6c45189a5120201dc310405b82ca030c18b93d70f2220443c787810f2a1e3433286e1065e174c1a084e3099a142c9fc87f11086016c1ac870681431b8419780c101860c5c1a0820d03fe082442688b5047a25040f784e3099a1a84399878d03a606744c693f9265a036c04f80a110fa1ee43b8874d0026083c02d811f193241fa43ed55b2bb64baa350c6650dc20cbc2e983410eca1e1c3fa882b298a183c15688ef05b65c6a016c11d290200a619780c101860c5c01680230052006c4be83330652174c37088bb195a24540f793e702ca1e543c787970eba20ac03b8665065e0d04106820929d2074c350887990f21fe2439c6250cb121a633184cd06c5139e26688ac823b04740618993128a0ccc19a8329119226c4491866502ca139a350c60f2e2a23da08ec87d10da21a408e887f298e3374a278d7310a6122c24b81eb10f621946ac8872823b030c18b8865023a21ec37784a12ff2347c276885310aa21bc26384d302061e5443a87331b41047631a88650c12047442a980709ba214cb0d81f505a2124c24b981d10e5047643286e10d02030c18b818527fe1a843c8811d102252b443a487d882a25c44ac887d132e1b8449c887d132e030c18b81f730121e4c3ca879110461ccc40888bf1136233c2458493132a1bbc46848bfb00e213cbfc88bf09a626544c786090b61233e43e899701860c5c46789950dde1284468d38b09da22fc26384d3020636844c748cf85a2) (q (ReplayFast.packedGroup 6 0x15a2096c2892a3604b28afc0b3015e2272894d15f23a644a44d691d0a30b342cc12517595122acc53b9727149945c691d9213088e48b28adc2452ee54516122851ca2770a54ac3829aa25f04243585123802a0e72884c0c108551eaea5087aaa1d30c642434d77849635da6f8d1cf2a9242c2548c52b043d268e06692d481b7036c4d18aa106322a4216ccc091be100be16c802f0425437655b90d7938619fe20a8ab08b47168c33f5095a17655248f1447f858211fc15f507fa85e1472836c1d5285d41a621483f68f8f00543e350638c560b0282cc8772a35414e4b18288a0970134c0b494992923e5a823ced50d1e3b62822c8830815410e66882890a125dd2716cf61031e3fda6f8ce2d17d20c746204d8d8fde55246a88d5d135a358232ac0112a9219542978d788cab0044aa48d651be2354225cc6551b190f761fe83f709720f725fecc4d18160c7c58b4b2d97fa308c18c8b2c9c5f38bc862498b93160fda467cc331812123424988cea04348e42f19236a0332fe460f831b19091a6630486989fe30ca4b4e4fedaf765eda7e2c5270a8655824b0c4e912c213827bfd17d24b2450c4d692509833283c20a8c189a6b34d401244918922306a619cc33091a123c54f4c339866124c54c4491952a12446104edda1fe3fc4225910e9d9714c49674ec18f4a54a275dcebb2a924834907912d135a45a275dd0c7212a420c4d690c89c97402c7fe9035135a40da600c31f18012b8e2e985d115c5391e2f190e09c7338e48724e41aa9238ba71dce33243538e686e843d21b538ce229843d242138c68d8925b24aa039c8ba4e2fa2d25fcc7cc4e2d98122c4a1c3c387078614726f0c1dd1bc138ae0bd84c48b4f1b542d34d8b8bc623324b1c0f31b1525861b786da90eb258443a845d12c532c63778cb089ff589c28a84fe9c530f6c49dc59d127512d625a84329c4f103420581d903c65df2712c3450c4e34d2710c5052b21227e375889e86130c2470fd5950511226e28785070a2a226a70dc62f0c6218ac1e1839e9c2f499c836845f258d195636786c70ca9385634686751b25384e34893669c231044706c6d50da21804441469d8d3a0ff2704c44125653816293932884170c7c5ef40fb841603eca8d82430061380e5d3831915e138060ed81b49bff4994aa491089bf7220c2084df5803a37ce36786d10abd37c602095ea9bdb1854b704deb89a613a49c285569bd3321c610831f1655379e5948c85063e307a666c5151999379606e8d829bc709e41874de183ae06d2426c1ed109921262908848814313240504ddf83b24c8a285c1f10a1534f636f8d3c9ba707d46e94dd183da37426c3c52d2b792246373889081c30b44070488f8c62223a33bc6771b0d108e025965a87cf0f9c2114ddd896a0f7c28383db004e142421b4ddb805200c22abc2190aad36e60f78db8844307b4110430183da0c02598c03b1661360e1ac8d828a17138c2854d3d859e34f2236c48f08d90c8e19f83229bb30814c284dd3891a60726e8c11b26bd371e2498dc681c312440704b8b863a50a2438d6e710e107fe2a181fe95c32e2c570831d16b5372e610860918450a1e0188179050d1a7634e83f69b77546c12296ca9b63436484290d7135a425a6d4c2c32dce219a4abc95704120afa4b1c44512c6498a35bc6df0d6d2276b73889c9b4b31ac55782d1182d364616882cd1505363619a890a850f030c14383129b1703dc0f44d8785020c3a6c0c61128864d126bfc27f0619209637386c08d331b8c34c8824850f091414383109aef364c65993c29ae721442424d6f86322fc26b5c095049135a65f08b09063a308a4b0d3cb12c24f6c43a454590a211cc03440f581ea15126b3c31913453566577831f175d25764ae86da9a9b025c1eb4d3983e20d42437c1ed10dd34be084810f006134463ae933499cb1c0c86a4ccb9d1632feaa48edc995f117c225921086971b9c1a54cad821a041c0184835807e20d262ad5110425155e3f78556984f0134c084c0d86b235a24d7c3af135e0562603c52311ed2f9e0bd84be95ef077404d886694fb22942f84a7b8532291e21a83b4946319440f44a03897219fa063c0c72a091f5e14c94af05111de6a5e87790eee1f5c3b180e9266a309a3a8c1190ea1250622e8940936b4b5408849b384f2503a4d8c62d0abd26be0328129073d26b62c9808708025684af449ab80d205ea4d4d59f12a5269602c8057225d106e20095db19ca106a4d1c0db14b1268603488a4933326645568a75059a2a4a4cfd439053126762fe82949337189409a4999ab2e0b2c1688bc4932f2a546109687183526565578a93149632ec5544993aa9622d4b818a94916b22d49814991828a052473649578c560b0a393c1190e4e52d213bca0d144a09dc4fc494d92ae25324c7c04d301d262e1fe84d30b4910beb12842f29c126263728648930f14bc299979f22352616086888493030b345a4497d82ce2f9232cc6d50d9619624bdc63110c925e633b867b1111169e36785a692ef4684aad92ac92e7154c32b86270455169e2d3862a92e319f4b2c4651803e19422fbc5f7275d25be7e6863f1fa125ae461839c8057189c16f802a92cb01642a0930492c7116c43a496190ea117c9e5495f8b2e19dc28e495da87a18b428e491d923a31024adcbaf182a52cc54949199232) (ReplayFast.packedGroup 6 0x95c12c8e21073e0ffc4d385992c12101c2f880110e361954aa48d3f81aa32f238dcd0d088e3482352c3ab0e3653c42698ccc8d470a6445697bd129e3fb42ad805722021af223cc1c50d4a1a8c2e382570186093c12c82c901fe0a343ee87c7075611e426a9333158e1804455839f07fe269e4d397d51a7e38163b690a721b2039c86d4d3f868e3304aad930f0f36341c9374cc1a1e6111c87e49a7ab56083c88087430e964c3c3e1954908324b1caad920f235e5f5c929472fa24a44b489c97d7223918060089549197a359406a865488f311e4239838b0c0222a20e2c1c52c361cba48dcbef09262a1a397c2e505ce071448d824f04ae0c542268d6309da1bb439792411bfd246e0e2887584620ec2397c353089b113491a435381b6124c16c41c584ae09640e281bd02aa4b8c9748185046208b4061824f05ce043c146872f094e07eca2981bb02e6229403483930a8a605422095ab2202084c3a587190f420d4c70491b32c5a496c8b5950304b645ca1a9cf150d364854b1683528e5f071412b824f04b206f41468d97021e0b6c974848b045a030c3978875092e07eca2981bb02e62294177850124e61104aa491771c12035492d4875837a125ca2993328e5f4ff40e2466f8ce234fa0e2c231045a093c12b825905ce0b6c172866f038a129c16488750532375448d84412b56083c3a587a10e5e38248d9962d24824cc4717491b81fe5d1c2398033134e490448d8ccb1b5e116492a49a7934e444474b8f5d213a445486f807f0a46087a4d3c20f220255243a1874b0e8a492c7798cc124d907160e282db046208b4127825704b2269a6eac30f1baa0c324d3c87505321c6c22095ab041e1d2c3d09101134e38248d992b924b6035472081951c09496e7da84431f5544061a385310a4e49d238dd7432665071616d824f04ae440412b824f0cde0b9416d82e7046208b412c82c901fe1c6c80e81c5088256ac107874b0f421cbc9208e0923664ae46d79255a662496a397d2150a4e269a0e2d01d091616a420f81c52902529462b860924ce36bc920872f1e4e03545064c57944e31a420a8c56a27b2a4c5838c152e162eba397d60f0dc60d443c987910f9a2044231872f0c122fba38dc7c70916125c38d948107560dec1cf85110a7a4ed422095ab041e55243a5874522ee1c649808e0923662234293856915061824933921b2c6245f2541ca83185b286420a8c2c9507583cbc887930faa2f5c541941115992f5e6e9851317ad1c6e24b8ccd276a1c6c2e4851f092e1104ad5820f0e961e844d392551612497459549a79e2a269c06a8d072bda44f295acb15168a29646e98b3ca4ab133c6438c2324aa2aea6d7d0d52a92486a337c2e505b608c412b80c3049e096416485c30b8e16f437686ab0da219b433786710a7a13cc0ec91010fba4eec1ed840f1b5e2c5c22095ab041e1d2c3d08c6f09963c5490a962d22ed36be24b84412b56083caa48745260245dc8d9852718de36bc2b484cb183249765268c7d9ba62c9a637cc6f18fa105451551779e2a269c8bb80d52fe5440643a829888834404220932ea4af03547a951b3a57a4ad21a9d1b322ee49740739256862b0c541a9532fb072439295cd54908814ad692f844324e9496e22c85231f321db4b3191689237246c90b5241823a133c6b7cd6f182d440688a910121bd4856966926d088e4ad234dc69b2481484e867954924293826be98eef08863be218ac3151c12116492d4e09862a3824935444da4261134227921aa42748ec22c9212a4e31b249974d63a03a5dac9a543539ac60d4c938843b257148d691a924108a648529a5c30f061a17ecb3b44f989f240ea542ca73150a2a6c2bb8a98a67f05dc25f533181aa3e62997c6cf0daa257243ac28d115a21d2220c4590882441a995d0ff213643d407390aaa64718f47af5319a03a13824cfd6f9133d4c46848952921e14c16988805c9f533ea47b48fa7135a3dda8b5d503015602048b55303a21e552493546d78d9e1b5436b895c917f166445f525b8886496a456c8ad2a354bee8678fe703223d4a97cd76b053146c60f98d3c9bc719ec6f14d33835a069c69945b3a36216ca97ad7e527b24194223904ca5e70dbc26249378076015c49b494f929e112622497e71f69468602b854323414a8657782cd1641451632086431fb541fea1d914520fd22e695088b8a5e319bc35452ef918607a40488030a5d72ef460582cd189522e619988b8a543042c95052e78c56501296ed54921854b6e6058c4b162e20945f552c79eee03547564cc39986339a45cc10b11714a8605980af10ba4eda436c09110d94a6e008928baa92359283fd43b20fd4a262da936510a918963129670a50703549245281859e2e8a4b5c39d12d6007c0c15273945e281c4fd8a29069a28aa661d201198549be7aa881f1c9d499e7b195491f6949960fb9652a4ab374c63d5249945a283c16889c2a45f59e490586932405484660b8aaf05962f1a2d1c30b0b4547d609891f4933b267489d52018b12109a8fcce7b08be3c828fac0cb2eb926ae0ee81df1355475e51282d11381474eb9c8aed14920b3c58951d187ee264a8d8d33f06cd2bde0f18af6a35b024c0f44821904219128d5c03b008e3a228d4d1e52a9242f2480d7e312020c3a8d3d7e3061e09fc189803103ba077c03451a1a756))) (q (ReplayFast.packedGroup 6 0x4074a1784e103aa13ba37fc13f0a724c3400c825727c60a6423c8ccd05b60a2223cc24f04ae04fc29c82c90b8e1bb49f1930d0532005400b80190dfe122c1d084a1092e128c11682db27c2239435584d509d6171c2de83db053209ac0148479298619dc0b190450aef486c2bb89a70fae5ddc5ea924a8faf2a74b0791088aef435cbbb8c191ba619fc20a8c6c88f3131c14c826b03060a242fc833908f215da3dbd109159e05b4546447988f2392c0818c7d161111e63eb847914c603048ba4339898e1f5c19c86d903d202f43db93b08faf5ddcb078a848f6f1edc8538bd512491ede8ba8bc90f6e2da45848c1d068208823dbce030fae5e4233fd7911ba61e4c28989fc8673131c69d840b06725fc433f847917922e0c637841501820884592467f8cfe46c237fc13f0b8e14e498680330032005c12b93e305321bb42de8681049e096401485a90dfe13b427a8cf52ed60f6c26381eb03aa075c0ed93a312360a64164822d04620b6c17383af19a20dec2e5823b05325dac90f8edd041e1d2c3a487110f1629145428327020641c48308f412022416c3db93d0948b3b7414c826b1e125fc49d88dc50f26374c2898a4506322ea2784d1b1214e400c55997dd29ae0dfc07c8eb31e121edc72f52539946108464e4bd58dce374c1a887d717a944265648a7f14d644244e5524ba7a230c46e88b10a43f40e4916844b247544c690f922522da26b489841318a3a0e2c09852419e4203547e8523582e6026a451c8a31f4948ce207840d0bb20e7290dcc71145a485620a8c82943b0324385c883081d17564f68a1d144628342ea870aa29f276458f8415163145261058103256910fe21f8457246536666cc8480a007400c8a7844b2291483e2658c80a0d741ac961844b2561232699981771191482650b89e32dee29028d8c9bd137e0c644db51af81e2235a8bec609247545de6f9851ca2035df42094d6388ba358a1a3d101068e439429190e0a2d735b40c88d24a2d30324208417b82f64bca8abc7dd2e8e35ca89cc09525dd44be0fd81b4a24b54b4108511d83b213d24d5c4d31356130287fcca7082a32525ebcbd728b143ce02490df85ca044271ec0011c7a106286dc1d909e52e0e5c18415170d28a65078a2d01c228a2853d0a714a90f2624689c682634f1cb4896bf03c604c41e450d9a5c64ba40344e279b26389a789c06101990a1e0618d9301320a1a482cf21088e3c4a2ebc4110bae2412853d7e1153929f60878a7c9c672c5c2658c469b7f38cc6df427784ee2702779c1fb09ba523a33ac28d0ce939060fd81bb274235aa5a1c4dd16852eee67b96ce975b00ec0228e6895f32eb45dd831915f138ee3ad87c69c6302bc05980309c0b08643f7912e9b1b3ef49908d4e91934ed49998511119135be23984349ac711648194c7fa082116c90d4c7983be07640da420b958a273c20a8ad4823b04746b7820b05d60c7408e4b8f982631a418f8b1e95c717442e98be315c60c7c5c748b7a1a2433431e90d48feb174c3fa47d78a261e4a0b8c1710fad1c8639086da8193032445b4a2b910625722afc6cb0abd27ee0c78ff49363185cae249a7ae7a2f6430f8c9c92bb0e444d849459642123458d491b8dae1212412d0ff088e443a3adc1ab034a07a2397c11b26c25a1a390c5570bb51a8e90486a30e411a962a78d3a8d47514c3ee457797f631e463f857717951956372963d131111e64fd8a07145615dc514443b9f3a3e6c21d8f98827f0b9c09f4461813621420e2c5312a5a084a09fc1c504ae093c12c82c908f21184116823105b60b9434b828d0d4a04fc26e80ff0c01142e18d8362827f03fc3ad83e5027d097e54f8ad7063e295a09fc4c70caa358c39783531236134c6d78ccb0d46114c5568b7f182a2c846318c6b225a45a409f825f0a151cbe98197ed05b22c0408e86090dca2fc43608c168d4b171c8ab93d50d2e03fc39746a389262a4c4128a4a8d2f0a6445683b488c311e40e28257049e09641648231045a0b6c17286a301fe0a34352846109ba18065518c4b189a286c8d88bbc88c316a412c8257049e1a8c07f84e9094e131c3e3846108e625741f289a70c020ffc62b94a5128a44f437186090cc2583c1a894230d2d257612782570eb51cbe26392da88c31a8c25384e9098e030c70285c50b7e0f9426986d708c2194c2448c571d76077489e830d0e5d118607f84a70916107cba38d63277600cc28885fb12ba11843e787971d763dfc58082d901b618246e28c1692bb030c1a395491b1a0d9c75d895d0f360b6408e85db0f4a0ffc98886091add381607f875b898e138480e92da8e5f0c7c08e46a5898e4ff42e382c901fe0a349ea92da88f311e443a46558caa38e435295ab220238ec397875b01cf498c92c91b901ce45f23adc43d24be1c6e31e94d68cab1954229843b2a92441a352ce312fd91956bf69549265511e60e2824f04ae096416484790d4a08b411882db05ca1a8c14681ab034a125ca2984dd26660eac32a860111851a9623c84df038911e60e28257049e0964164822d04620b6c17286a301fe0a343ee87c708f20eac24b84eb0d4a19541f284d30c02269c1ff80cd0be24b54099818300660bac38d97d51c0a0d1c3ad8cc08e37083c88095490e861cbc985871b27223ab47bb8e2f81aa57b238dd1af0ede494a32ac0ff049e) (q (ReplayFast.packedGroup 6 0x29420a881514e229e455e834d158920561689796885720542158a41146627d451b89ff28f6187c063442b80ee52244af841518562f4c64481f70855257e61e8ad3067607dcb289474902b3624470841511be2b0a30dc24f00da0a54135829b01fe04c42d48029098e0f9426e83eb123609dc2b08575074a08bc00e8ebb0cee036c16c8b012eee1b9430d85e90b96102c571461b8dca205440d87750f2e5a2cbca8af915da186c5d1493392662dca496c38922d1246e189827d0039094613b8575003a19dc06d825105b123961b597c688c307740f1846091c708c41d548cf807e238a452c8a5037522ee97091ea914713740de46ff816e013a36bcaf705851b0e49692168d47114cbe6467f8dda1b0a11ec8bf235a2b1a098c06d026200a445c823c8b374b8c97489a1037508f609893fd0262093c0fd8e21199a562c11e913b02ea50bcc208025046508f612c867f199a04c414d945309f6093ca128109021e07ec0148af70d46287411e84f526421b2435882c4847b0a740c284970d62166c1d2823d0dfe1b5c2ea46ff8a5e14c46d846d79efe14cc7b192831d3908f637f86d7047a4b7237fcfa91b620844ad5874b0e32540c055808122e51b5eaa484472faa330484489ad21cd08f611e924924ce552406a8e9c8d6308bcb4046a3849e096433f81310536043ca1281090a6a0ec42cdc029052a125c11983ab057a40042cd88648cff3334ac581310536514c084810f03f600a4a8c86a30b32452c56385350192007c0f4867f227629f496f84972eb519fe14a82bb0465195602094671a0d08f6872914324a208f4108465395ee224a2fcc2190fde1ac22ead0c32a9247aa2e4c6c90dad166e064923489bf089409782ee898708bc1d844bd9c123c5219cc8ad06290ac67cb8f8d088e3e3a0f5c12703a718ac4494131826201b419c82b105365f1c14a94250092093c0e98279097a08cc10c81eb092e0eac1bd8df1090a0b6406d8b0115c203042e982690ec21d743ea878f2f2a265a0f5d24903d6332c92b9549266112f624b848b199a16a401485610af60e94440822f2a32102c75d82d901b62c04bbb8ae303d65f7432a8615183507ae25e82d883a70ac4036829b067204c4127829504d61f1c3ee8497091633347108029227608ac80e8233158e13842bd83a5004a11b44af915b132607aa098c06d053604c4a1283b08263137c26186c900da0ac466680250b3604c427781d703a504c6098913a89bf130c36586c70d9201b41588ccd1c4250dc1d883a9004a22ec2cd84df2c22158c9da839f0cf213822b1c22f2ce5137e98c913a898713b4a1b83b1286e01b414a80ef05623334ac583391c4200a42bd8d35110222ec27a81d503b241fc1d4840f208618c43e3839e897b036c1688d6886730ac4666802900da128c0fe815f024a05741f4913b130a4b7c121931927790ac61c882b1097a01b414a829b049e0ce4a1288ad230912f619c899287231bb49c042b185620ce603680292e9a22a4189c575044e08ca158c4a300da1bb414d829501de50943ee87c727c21aac4c984d5158e13ac251849711ca09ac24585c30b7a00a46f882770aea0e9428e85f90502060c19c42778756353c119411f9e823f442258fc280db00a409f825904ae01b40fd827707c20fac35997fd023e4ba40dd804d302222941d0822d00d109de03681fb04ae096409f9425037a137c66682db02e101b617382e505b6095c33f822d00da08c409f853904b2093c25e83e107d616a42e38313094e130c16482b1294a453c62b93cf25f609dc2678a0884ef175413b8a230ac657b2158c299115a09ac2e3802907fe194c1c8801d0cee4b4c15892fb041e1d2c3e184190dfe2822158cafb16422bbc58389d91646199430e86170561130e2e38029023a19dc00e8a2b1fe2453c62b831f22791216bc089d514160c644f2431389de13b40ea81d703b21b2436386cb0626130c3b58015081e0b2411692f9090a241c1cc82db0b9119fe09f84bd07d60f840368259184d15de06a8702897b01b4a01813e88f32b5452a831f153904c683684ee80db04fc23c806d09160e841d384a1092e128c098836b05b604fc34f83eb08da093c12b8259005214e4164891b045a12f42bb85c98b9244c433f86ff9146110c77080d51f3519fe54192092ebe19fc9c4845d134a339233fd777159e34f426789d28b932c0406d82d90dca5ddc2e484150cfe5e022e4cbe317ae0c6c6008afe8aef19dc6fa91a6897b26ac6f984bc88db102c20686cb21b504c603684a3092e128409f83a1091611e434f824f04ae14e416497750b923334a12840b053209ac098901d1bc650bc0f5c1630aed04c698682db124901b6172813f08f21a7c127825704b200a429c85a90dfe0fac2df836b09a213b427786dd0d921b1c36581eb03aa0764bb9809b0986103c09882db0592246c11883af06f6233c03688a308da28267cf80d51dc911b6221844f245901b6541806d22922b3a036c06d186645f450b406d80da28243c984c9099e11b459b4acf93ca28645058a3d09961b02541c20b138e26ec4e489cd137a12341a648cf919e2c0416c8a830c1249044ea4a8d990a10546394a459832307a504cfeb284e1994504492580320134bc14131885e04c248dd747115a0a623ebd54316111bfe12b813f0a7211e42e4824f0dfe) (ReplayFast.packedGroup 6 0x1bee37d80008c1b42bc6cd91270c1a472c76480571c123e2471cc0d52dad3826857860d2396366c89385431d920964ab591cd1beb1d14980933a8ad3015c29395750a8655acafa888d0e861d140a1874f260252542b4968b0c2e179cb1a460d8c1a38248de446981aa11a2306cd9b224e3b2402b90af007237d471c91b90a6e183403887090dee1e943a295e92382615c96891cd26923e22306cdf51c7246e41bb91c50a6e3b2485780391b36449c06a8f890462469430687090f4a57a496891c09c7355248574e09a15e3824aa491b89c1337d429b83a30851380e06a8e0191aa1c643a594dc9beb42bc80f80431b36449c11891a51d9205046f9d7cf06fd25d600489748f73149c3dc956a9b3708b48d28ec91b3656fc7c44d9b81aa42bc11791cb2ad61d2c3d087112cea46f46cd91c5029200026cdd0af045e472c293858d1f7a0e846cd4de3a8ee20aa6e9ce052d9d36c606a937b26b6612a47bc0d511ed16ce29585b29b37341c8dc4d8f87c64b926b5c5890b0e461a5eac58917a935a68af92e90589359e06188b11bc1356e70282329a7708c414d4ce581861bac2b9857925e1338601882250511332e2e394028baf175c9934c8983c238022b8c0c30ae131f605c80b3261931562968c5498e70dc41b985052245310e23b81e88b37030c2cd4c27807e54cc9a34c19aa06510cade4bdb99c2190c320911897af043c0274bd58bc616ca485d2290d1e48aa202c90b0809266e0b3934091a3234450647e1b08e266a3e9c4a10ef9101624b8385080a447420841cb8c2a198c21094bb0fa61f543f087f303964cb2485c3850d961b5424b966c8f6f1edc1d843dd87ba0fdc9a786da8ae315c44854bd38b1209025e7cd9b27fd2efe2989124976714c429991ea9753546cbe04ba3881610440f1823c970700e4a68487790ee22b233ac2910ce92cde6248a1b082a310a07ec1df01f92bfe19f833b175d2be64ef847b22712bb603893a92ba52006525831f1525107627b88010f861072571c3ef07da1aba1cdc39b092e0e7a570ce9902863fd22aac5552f592b3e5908c1518c632ec63548f78bc623da563d0ed211a427c4d690f8957f050c7fb4abd806e301a23bc4770c6d168ea1c85a30db529d61ab80592d1104865df8aa7024229d2412c24704b91a8e35188251c71291e5238296952f077cba598489507442c2f1910c94ff19cc53cc6ed0d5128ce70a825c8d471a8c71c48ab91560e72518c43d1ddd28ae282842894170e641cb80153015282621a829693ff019c1d28232930f31ac60b82cd178d05864c3816093fb0e9cc0c49f7a3aa477c22391ce93bf0824033803093ab08643f79803277e61022e4c5c9091126ee9d48000935712ec6a649a98a2214242bf8d5a93473ef411949a1932e445c2949118932f149c29185212235261601a8d8e92bf084cbd08eca92bb07a44b180948fcf030c18887e722ed016e53f805b159103f60f180fd019124f630a893c8b8b17bc2e2495b81aa38f24acd3231ec524b630480f89237144c3c9490d90c612fa477c015004224b2472d60f1491237ebd98a9681374e3c6ef809a814b095c05248c983c65b1a462c5570455229e1d0840c8abf1b242af48938992277a40dc6650cc62fda186c30d2a16231240cc2491ad60244518481599b64d723dbc2750751029603680a484a340f47f3900b1ce23cdc2938bd08263436c6fd40a584a2096412780290efa0294098815d021a61141f2889527c91df62be865a8ef31f744d181108ea303547ac473b85360134be3425189420942393c43505291c1e1d089a88613205446f413381da04ca04ac09506111ace1688dd28197032ca2a45d98bb22572312c6ef0c49194e33d915a841b0834477462b8d721c1a30dc33d0ef9144e16785128a8b00542a245eb9332256a217c509085d17161ab873a8ad70824486432d8ad60cb229cc0c3114d1406165875088770b244ac43398b9a173c39f42518946029612880a502620ce41f0836b07de14e401485bf049e0ac403688e505364b8c9748109246a00c421583a3045e01a2215c2331a9e0eba19cc131014a094443a82950b7e171412784ed09de1b240eb889306710fd6464850927690ac6315865284a304c41f883eb014a00a42e3824f00da0a54bfe84d32ed60ec42ba801d0cee09441a982b0869b03546654251852a246c2e383eb212a5fb41289302856336bc21d8ccb1be2035498940a5814a171c09841c581725b3a052c497026216a401485bf0b8a01b412c824f05360a5407f826b01de10d430d834d11ca5f1c1fa80330766246c13b85610aea00742f58677038a0ac48e98d8911c202940f784152902205453896dd15890ac66f891a9090a382406a82b0814b474c6c488e1014a07bc372842b0bd2174caae8b6d16ea5abcc02442ba3a6206440d878d0f2e4fe448e82d127ae359c53841c585b2332c6d78df123a6362492b8a09099e07121a6c0ff092e122c01481fb27161acca29948f021e4ba445281bb0dba1b243658893003e058c4968501074201a410c842b12be1edc39389cf137626f44e4834d138d1c9e4c2872703ea27ac3bc8a10930b27f46e989f68f6f257c3db8415130a2b1455f8a79157a0d34545498583e61c9c5e78dd317651ede4d38985153a07dc3db498583e6594439396ab0c122f6a4afcd8911c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e4a187571bb93d263478c849d830d6404394729d0748641f6923e9bd73b941ef8ede9b03178c06a8d80991f161c04093792886323a6eec2ed010e2f4a6bfcd7f0326063c7ea4d7f9f46064491f4013813e01ac0094cafa47a4b3434892ca925332bc9e242f792520bdc22e844525652bb602c8aec99b31a4429485892b7a20145d1d30b0ed217bc66c454b86ae152a51ec9e5099628f216fc5d304d1088e16f84d88017572c005822295230b9c32d4a7d80b23dfa480c63d1905216e03f8a9089ff37749868017003213fa1b0c09301920f62094c12901160d823f5c95528a11f163ee80ba8a370ca428d4023803e008a217c515085d1c2e42d870a8973030c25c41a18a5a06822a6c59f0a9907ae3e281ea8e0f14dc38346718dda19c21a6c5c7069903de0bc8d7e812b03dc04a461b821629f217ac2f50c351b5eb7386d68a8b1fac8ab451b81862402011c0230a8910be28d842e914b030c4524905af5224123d5c5510f5522fe26d8dea91074c14a94467d830219f4bb947399ea255247c646718ce25da22dec2e7066a16f2385c62710c919de1128cac8c4315ec31045db8dca1b8463545c383da07bc0f889be8ab3110c73c4391afa20e447fc8445220d0e46221845d1fdd0d3605282590b860dc49fe8a1b066a15641a6824f066a030c2e183910cee530c80e81df117e1c2c59b4559866a030c2e1929b049e2cdc37693fd0bb60e44339867729864074454888303aa1ce42ac8ba28bb73e64aa48f528b2b16542ed4e398bc61c4a6d1c2cb029533a667486e90dc63212674cc1f0dc2308a494c2f720d51e6e02b803b0a5658b42a1879b19d2590403a89290e9e17840f997852ba90f867fc83e12a9241421f0cf9f1b463a0c1f083a320ae01641d39071206205247fc8e3911b62e0a71cce3904b23d2271ccda307c20e8c82b8e831ff201642bb457f8072084caf68743082a3b021f0cff91b463a0c1f090710afe236c7cf9031029208bcafa90068aff0f847cd83eb09a215fa1f0ce831f3638e41f18f4901aa0f7c83b83e11ff2236cb319329202e065412590409c73368c29b8fa920ae1c1c1ff8f9f1d06417c7e18f49006a03547c48e389f8760646d14fa99b463a0c29b80591f52417c7bf95f11e913ea67418f9b07c63d2406a83e120fa0164c2586f70e8a4d247fc457f9b463a0c29b857f0aa2415c02c8f9b2a1a0f847a48f7f20bd3e7e1188da29f37547c6d14e39a63e41f23cfc3e30f3e51349864da39b463a0a0d0c081269206842c38c27099a4fca6d1d07b1c7241f46d182c91f13095c14d4f7f810200d406a83bb2c99368e6d190309c7341ec71c8f491ff23c56ab58f098e8a4c046464e399e1238e483d4da3845a368c7fc4f099e12543483e824d202e3fe42c487129e1341ec7849057074241c412c8ff9132e55ac6d187452602613411690309e1341ec3dc8ff8966359040048b309dbb510c9a14ecb8a6e4c92764c0870775323629385e325fe323271cc5e3299e41f26d1d00700ae368c71c8f489b47401c2a18ec920fa368c99d4ec9a836533c82846a58a6a5cac2bf86a51c413aee8da92752c764132603c0d5180d29d603f8a749c974b347ed819120f5335666a911087e30fc45fbcb1526ba01240d88d0f19b50eee98787a500b210041dd83808b9321442e4412f825e0afa45dcbf7117648125fbcbf723ee111c8f24bf7a5c2110c8f04bf583621aba5ddc1b109e52cb6aa48010962b266c36681db162a50d40aa84f303620fb45dd4b158fde086411986cd03b60ddc27a4afd9c8a1a4471f4ac1a60e38fa4cdc011013a4a2a4acd22f23be476434791dc926b0cd41998b149263089c973489980522262474d26124ee112c82746c38d86473a44fc9591eb521362f18f5e8e6300fcab445d18bc642fa2b8d093218256a485a44e38412258c15d88e9006112e60be93a287ab0a3c16042218ca221b20ccc3d5165a12e4110831903322a5421bc6ed2702302a1c8c4b904420c64725422197d6066454483d507222cb20ccc19909720c641108bea833310dc16d81992fe108860528a07086e0b6cadd8119067e0b9c9d882c909720f5459683170c322fdc249822101822d6a21bc4e3086e392a271c317026e12e414d829501de09ac21b8be1141e0594bf884e316d25b3c57e82fe89c70c5c1ea8b2d0cc229e221bc4b906322fac2b8831707aa2cb435784c709c64ec45f082d10972281c14d82952fe203bc13587010f261e543ba878d2d1656ecba6867f14f210dc5fb86611336124c560849717e915c60528bea89c712e42b883190ba2138c5ad45d187aa2cb418b85bc897312e44ed45cf8dd20cec166861729c61c0225cc3d5165a2c24bf8831709721bb49d88415164a2c5c9c08405149a17363598b26897312e458b45bd99ca2482271c1f507aa2cb418b80c30b52170c2de97f1113e174c2b097dd059656ecba68888833356ec08c85712762185c09b899316122f8419e8931126a0f5459683170dca392c30c8c1d109a124c305860510de088439284cb0cd6138c0b2833d0e621f8c3f98199281217442e685cf00f64bda725c0a5181515c61ea8b2d062e302c25cc4a10ae2029425c4571814a15c257ec23504b90f561ea8afd16110f5618f83d49c7b49c42404e0995ee169c16246fb8b1a3ef235fc6bf02821bea6cdc53126f9) (ReplayFast.packedGroup 6 0xc320b5c29f1105002e3f78219036e002c119400d8c7e0f82005c21f001a33ac005816f1c91002e0f3816b0016093ca868da717a234820b7c1b71c8a55ac3a293012f921fba006c21f03ce05bc0db800d19c600e40ed8e3f1582084c0f3816b00160dcc3a3933d0e961c640db800b0b6e1a3c71b83ed07be3464a9a8e0683b706dc0b5800b049e54340ed8d9f2cc634620edc1b702d6002ca8680d51a31003610f816f03b6003465a816b00160bd4c078ce685eb00fc1a185a90bc609bc6618d9319a500360ed800c847310a428494f083c3326c450400d843e003424580390fde015c2a181e7059205ac1018343042620fca6b95f50e861d1431d81f30e9e4c04aea95dd2bca01b40f082f52d161ddc3b987630f1e4e0c6e2823517be24bc2fa82390c06305a17ac0ff0fde1d3caee85d3018257543b4805702d6080c13580dd2c760a64125833305ea526467c892f160e027c37842f58fde09b603b82f483c304640f9816b0fde080c1a1814b029a2f7c49787230eba1dcc9c1961d046e09b2006c7ef0a86003431e888c83b7087c0f384f50d9a1b4c0b5800b2a1a108c35387ef162a087c0f3834303b60784ab587452602579412a81b9023a178c6e644f5962a05ac005950d0fde32e46738db70fd9087e10f816b00162c546928d79084611746b6421f99e635e40db8d710fde05bc65e821f1aea00d427a421f82d6603c00541e7836e149c6c2416f801601340258033036e1fbc101816f00da079ca8e852f043e33cc65e8d251aea35846bc8d71134255ec6a983590102161c2f79472843f14bca8e800b009600cc3f784ff0a66087c6758d211c1e183402b83590102232a299c00b009606dc3f78d1d1c7e339c6da8e0b132e015c6f2452f80161b340ed83df09e5087e298951d0016012c0db87ef08ba087c68c8ce31b6638dc02b80dd07be360c703421f8016549c1ef821e89ff002c0268033036e1fbc6a08d470a8637d410a41e7801601b40268033002e06dc3f782030686079c6a08d371a4a0f846a388db0a8608541ad85ed0e861cfcaaf8581049234aa0f3c00b009605bc03681b72a4e0f7c27f81e71a32087c68e41e78a5e079c701844b1c1d13fe005804b006606dc6798cbd1aea35846b889a11b0105be1729435001605ac15b94030d9a076c17384a709e614bc27f8473036e002c025816e8a5f002c0258033036e1fbc70e8e1919ae343471184f58bc6301a1aac5890b890cbe2c98ec083cf0d5400541b7865e002c0db952709ea079c65a8ce70a5e0f7c1378cd28a5f002c0b5951e86ab140c66b41e78a5e0cbc0f38cef036e0d5429687ef00ae55d41188cfe8a5f06dc1aa852d1c5e1fba1aac4f5065e0d5468e44f5aa4e002c36681db0cce13d21aac1b72a4e079c00580d506aa0fac1ef8d471c02382a1aac16b14350d1606a806e83cf05ac825800a836f06dc197816b00160d0c0ed81e119e635d469f82571aae332c2428c89286e06ea0dbc32f001614dc0b587ef04061b640f386cd03b613d41bb876b036e34949698cf3197a00542078d612af6015c4a98345080235721a2c359010252fa0dbc3431b260cbc005853702d61fbc0ed81e10852547c6798d3f197a354469292d307be015cabd81b722d6215c38a432f801614dc0b595f086130c2446f8ac282d702940b581e70db2002c36681db09ea0e8420883a709e60cbc58a932507da147c283932706aa53ac3f783451c7e35d46fc857f0f710d5665e8ce319ce333cacc858a868b1fbc10f8ac11bee35c46e48afd0afe3152197c16b0d9a002c0ed84f5074e0e841a1825d1b2605be0b7832f043e37dc68c8a7d1c0d0cbe3f780571a3a15dc6ba421f8fde150c290933b10061ffc3a6933d0422577c6b0416f997a338c6738ccf2c6632d20b5c6cd0016076c27a83a70fde086411986cd03b613d4148800b07420e9c125825525a605ac1078745260205bc10f8ce3191a339a10fc7ef00ae15da0b7cd1d1a32162c682416b8fde32f46798d51027f015c6d8408d891e3282009c5c32eee2392008c3df09fd002e0b5801319c6002c00980111972117c675400b80160a4409f400b80163554af98010801704fc12b80110a4a04fc125800b00820d146ba8bd51aa1002e3f78543002202346b2816f008e085458a87431a4233f43a7829f001504062929464802704fc0b587ef002602340b78b151a32348467e8923052233fa009c01102d655c409f821f0a661fbc02b803b06aa080c12582570a5e35d46a8972900fe58b403a86550f46004c08082911a49087e19787ee827f00440b5821f107a04fc12c8d551b7a33fc1a2c047042a1d2c3d08344907b0b24299c16b1bdd0d162928d06865f11a46b8421f843e05ac04680110fde35940b7957f162a346467e8d1d1a4209742a185ef046a3034ad7421f82d600441a1883d1b26087c71f8d752836339a10fc01100822cb46b08d571af2161c197416b843e1fbc0b58cbd00ae08c46aa853300220d1469f972911d602946ba421f82d6087c0088d792b6660d2299cd6502d7087c299808d02d514ce00885331a5a1d2c3d08d070021087e0089549043d14be23487ee843f00444cd8cf3049632f46a88d7900fe14bc10f4b3b891e124c59d4d398dd234e27bfc0c9081935fe6bf903f1e8e065483a4ddd80ae17cc31e93a910f1250e19f86172a99)) (q (ReplayFast.packedGroup 6 0xe8415b92b698e70e842398c7298e30b241194af181aa286a51ec6cb081d13de1d0941d06e20dcc15b93e92a424b4c2828015073a11cc27b93ad220513de51e84f71cba2b2e784934889ef178c78a8fcb2ad61d147e293011eda13dc31f822d1f1d28f67e38b091e2d15a689b8eeb21aa15a49224893947a133c4494a7194e22bc2501c5372a022b2c12a802930320e9c1d1804b18fa02c4172822f0536041c5014c6f8a6214a48894c6d8b9a29146378cbb17572a345174acb84aa14dc9929819074e012cb0d82312f8d280e018811113fb21746ef806892f3169c160493d92f21b6a182c30514050bf60b281cd0f0e0bf234fc93d1502187c56544f587ee173217ac69f1e6a31b45d5902309ea0bd481344f59756408c63685370d3e3cd41d98c712056533ca8089fd2be240bc0ae902907464094200846d0afa337427a8ac509263252638cbab204631b429b869f264a3cd2636c69f1e6a2eac81194cf1fca40b481785e30d3e3cd4737824d00724804804469f9cde1a7c8178b091fc91a7e5d5902318da40b406a8fe5014a08bc6658ffb0d3e015c81388d5b0964d6c46a4c6d9fca149c636902f17a2093c8044c6d9e2a3f925d5d5491fc91efe3df8416926300a4282850f126121665ff840110b21ea2595c5931c712c9e24780e88083010401d80471c9d2c2606a852d268e20fc3a58009261129c653882d125012bc65d58be8949b046cb4c412f844a04ba499c9332aba54aa4edcc710d6631b24b8c119031e078246fc4cf190d19260b38165183a2f8413c89708b9b2c2459585cd149a237c5938b1707d22bc424688df164e323c59586e70b9a29344ed81f706a21e4c4118b1709461f5430a864928221584af045cd9656237c2e64c8f96122cac1688a4d191e2c5a46fcb17080a237a595cb2b05ce2cac3e98b16991f0b341f48af0991b029412e46378c6e0ed2462c1f72a5d1936c23864d118a08ca096d321025932264f18a4109ce28ea63fc0392f4525fe5d2897f178131566af84a69887110c22283e09337017c4cd4c0d809203bc2fc978c911f223c0f584a68963035439c407780ee12c20dbc077036d250e03b8942839701dc0e545cf80ee173a5fac07725f92f6e03b9474864701dc1914bd580ee5b92596c07729d12ca603b9506964b01dca3747f380ee1fca39bc0770e6d1c1603b87048e5701dc39546c580ee1b123fcc0770ff11fde03b87f68fe301dc3f84b15841a36a2490c2e712412bf60d78bf495f3358c63f44f18052012457c97b92e8e13c430186c92d7d2be60fe81fb2e8d2b0607885f9281927ee46587c484730e8411c487389321bbc43949b58cca5dc24cfd2432392467a4cdc063044a20f24cbd5491d1110fe128843f243d25ae7838f1b1e3239e472e8c8f1dc122e601482e51171258e00a801f118d258611883ae92bf07e401493c9118d2576bd2807292a7042cb80467786522544ba786771fe1239e018842d11cd24ee16f936f1a7124beaeb80592bed248e29693ef0425171e26d85c685ef248c17b97d907c1085610a895e8b8f171c0e1492b8a5a14a48614559a7120f842ac8e7c92470bdc83583e108864182258c13d028212c2472c6330ccd237e4ed8b25082a2ca2094cf5f13f64342005c00b0251236e005905291a7002c4da422180160882271c00b09c51a9600586a49197002c687486d801621b21eec00b07b9230e0058e3c9157002c455485780162be223bc00b08ed168e00585a2907b002c4ae477980161de211ec00b0479206600588188feb002c67d461b8016186a3f7c00b1c751f6e005899e8e43002c390475b80161d6a3e0c00b12d51e8e0058d328ee7002c69a45f7801617da3aac00b12c11c8e0058e288e2b002c4b14637801618da389c00b127503d600580f48e1b002c495464d80161932378c00b25ad1bae00588c28be3002c2f846db80164c5236cc00b19a11b4e00597508117002c04546cd80166102353c00b2871199e00586da83d3002c0f44121824231246058bbd1b462a8a32ac00b1885180e00581a31a5e06a446145f5875e57c203ac05900e91716005886d049106360fa818c83db07b4b4245b783de07c450745af833209422bbc1fd0ea914ce7f8974f195914ae17383291af513fe5a596ad1709108e6c9910086eb114c22a83e084a3108c81e822f04a10bd629b92d084a3108c81e82f5206613fc128903f1fce14b47fe8e710a560dd481a824d20161624297c57f0e2514ae7fe8423207a0bd48198e711fce00e4128903f0a5a40dc29583a3206a1f6caf4452b884640f417a9033303213fe79b8e711fce094481f93490e961c64128903f1fce4d44004852d0d79108e7f38e712ad6094481f8fe7084640ec2f1852d0e8e1d1499e9301267613f42d784f58d1e0f82211ce711fce094481f84231e2a3cda211c251207e178c2118e711fce00e417a903300960f8410a858b0e8a40d498084f70c7a1f0481c44239fce0bd48198251207e0f7c1f6903711a63cda1a1c63d07c10cc6295956d1a590946198824f04b20942198c33105ea40ca198c0a51ce208bc7fe80572a1a3cdc7f3803901aa01c438687170e62093c805430d99961a7a17ad5491fcd00ae06186eb005633947128888843f134c42741e7809a01241fe41db866229fa0dbc3410fe905be5ed8d13217502de061824d016e) (q (ReplayFast.packedGroup 6 0x124026854d0066005400d8017195a06840cc85bd04ba08d42e6801305fe4f5c3c7878105f22fec1688a8885ff06640268049002e0bfc2dec0a50d4a129c22642ff84ba08d46c99431098a30742e68a0f17c22da40b3866b05fd14e636486cf0c5e14e41ae82350b7a1c8c0cc8dcb1b5d1c8e009872301b60b446044723a7ae17346d7878f11fe1d743c0938305f22d6a2decb010b9a36bc6e58c85179e2fe20d0c32903410d7612e8c8d30610686019822f0a9a0b2400d8017002a32b44a889928067043446a85bd059208cc10c854d009a012407f801b002e005469780130b9a0d744608199006633a43aa824f1b2636bc6e58723098e237c31f81a086bb005400d80170a9a34bc46a85bd059201344738199006613843eb9212806708cc113804d009200cc00d80170d021ea4a20979d0b02248c745835d2189239e00a801b002e34bc46a82c9046616f411388e709c25d341968e4291cf15342de82c92d4e08ec00a801b002e34bc2e688d5009a239c25380a5287e33a43eb92131bd2379c4778b691846306c60e88f58682174c6f648ef863e23ba3ebc5cd099e237c3eb88ef85a22aea473c0150036005c697804d1bfe0ec4719423d847a1a3412e48d58b7a0b2411982190a9a03fc00d8017002a0c5c1258335195a34bc19480130ea9234e1a793d7057122363598b3c900f2d041688a548eab33a42e686490e46237c16884cf157519266e58a9517c2308c324866506011c8e1a787950f1e1ccc3ae819b27be07245fc82df16b516f600a854d0036005c65689928a9b03fc403848b0a9a128425284990241168e1a685bc8a9b201c16480490036005c00a8627111a08bc2b985790afa193c46e96730eb2075c0f1964f09e60a3c2d1827d111200ac6fd8e250eaa153412e45a3a7fa52a43b9872304ba48cc2a685a2911b189c16486ef0cad21a61258e40900f0b2407f801b002e00543be8659121e32b43778873308e3114090848f15451fd65ef8a8705962e923f5c1651b711efe2678b8a8f771bbc48f47a9ae9a22a23ccc6cf051e0b0a187c245061d1c7e0148f7e80830104ad58e8d006a3d5224ac1f70725025ea6a809703d1104e672892087271b8c24a8d9c8063214401880c90726348c20946d788163dfc0778e0c8343490c7d09227247a0684868465f83b2610a29fc5a70dad0ad6436825c805f3e842918f8b11ea3d4c14a826b1cae05246cd8039111a534cafa874b0e921d14017853f00aa1c443bf930100020b5cc2681f7056a539c9eb46438c8659fa2b8c185184d12de2399333096e53c4288857129de018438687ee8baf1cdc3b182668a5f075c0f192e911a511a63df87a8861b3b4c18685d723fa11a4c0c909488d3425423491ff061a09348b285890bae47f485d852d074608bc8f6852f225511a612c830d8e3e029438f85d723fa42ec7c8822f2256197c234830d23c51c7e85d8f91161247fa32fcf912176035402b88d523e5175e38f91ff0ac21e641d8865f21763c54ab58f910e8e4cf4aef85d68f331c7c8ff865f217600e478a956b1f221d2c3a387a1267a4dfcaef91e31b1e47ca38fd34d01aa093c85d979322c9181601a852111ed17ee2a1933b283e577a2ebd2d123e515c61d2964e8acb12640ce450d808e2eb2022c0450086591a1ebc7991a9a0f5cbf78d1b03d112fe54a8abb10d22ad2216ca951576139c55a42b98dce1b8c65341058086566c039409f807a1c7c082809f0ad906ce2b890be8177375c25f402384aa0ae405d804b09ee507401181b32a02141c28482db05ca47ec06182c9091610b47bf850d053203fc0d484f3092e1b7486e8a4517920782286c28d051207ec6e0442d83f6350a15cc255017654546ad829a8177012c04e83b901760964044941d114e008c0d981c318d906ce01181b309d6138402589fb263a517c12a804b14f219cc05d87f501120ae20d9c1b30362008c992850723f6147c98e945f283a545427b849709421fac9fe850d085a010c01b8e8f1d363a640038e908a1b0f84128850d0d2215948328c81084231ea2b2c6910bc63212286d05d1fee41e4740960320a910b68fd842d0a1a4abc88d8f2d259e580c94b450d8a1a4ab488c92950802084c3a1930f049a25da286c5e30a1a15042b290fd0f7249fa2b2c5870802109c87845419e221004782450d8bc6105c3dd87bd0f4a201c28695d72bbe3c42286d5df24fd10b68fd844b049a10b494f928725763c6442c9192885b35ac28687fb100a10b49bc9230885b35ac2f1842d0a824dac2b2450d8a1a4a749428f171d924642286cd6b0bc610b41ab85410a1a557c39f8201213114363038605194d10b677d90e724f22cac8bf40238046135c21642b985360a6438a82b9051110b6011804b283a27ecaab8cf704aa13ac3fa8497094604d4a8b82b90531008e025802313f6008c9f1850d0a125074057842d092e4ed2216c17725da243436888ef1a5d008e12a80c3283a012c011842d2aae33dc5f3893f0bf6125c9d7442d84aa2552011c24d04aa407402584f7011e0ee448492d10a0e14242eb86d125da008c21a82988047030c473842d0046338414c4af1988e2c5c2668c4c865f081419744f7874250741d08c7309ee323c15b94f71e322bc47e44c8f8742500c1d093e918e613dc6478c95257e11748334c9587420ada647cc7309ee) (ReplayFast.packedGroup 6 0x13b427786c92e212ac69fa8d9c86fb09647c690b3049e45841be874b0e322ac21bec37d23d52ac639880d51d990e5e1d0839693fb00a400a801f13f90f261e489cc91c7238c5574aa3839a1d9416f4a95891e124c51b48578162215a4c8c4ed09de1b24baa491193222442544c33304b929e67348e4d1cee09bc7404a77807237ca531c31d063224720b5ca632a923a14747816b1d0d298e74f8eed02d63af241cc1df03b220e426049e183ee07c44f04045808a3fa20c1c70d020e060a526c5030ed5002e0fe849b0015033e0678196946315e432d4413869a104a4fdd3ff0f1e07c419d8bcf02ca0a8438249dba1163a548858c07221d0e5e239839690f318f443c48e395262f3c54341018a860402195c32b11c5270e29b83a32ffd180e30183ae92ef177c34187f892c712642684945814a02c41fc493d8bfe24f248bc10b02b91a9605286a491f759cc4179405058a129c0eb8860905f1b243138c548fc704645ed47dfacca187233bc167085916c60b2842c856b022c15a446f865223ea231c5090a220cd41a6891687a3007c1e887b6884b305418f8b20818f16c4bfc8029018e305c62f8bf118d62c8c30a848d18d2109469c82c9059a19dc5e3442588421e4c3c787d50eba03a42378bc7039e044c16e86fd04320b7c5c040c78b625fe426480c72e5a251418f8425143e31743048494884b16f49a940c78cc6118c5838b2116362bec37186090c2a02844298317018e2bbc07496051121031e014812705ba09e437e9721084a0864086810715be031c8b48b1888c7258c9a984630fd2305451287970dc60c7cc0445b18936522c3648cf488c74d4c3f187d501d21f7c41787cd084218246a485b108c60c5c08e8baf01fe09e42124963981e31740f8831f0c91257e62d8c611a92319a0dac8b9036924f62398ced29dd0c266c488e1082a0c22498c4d309d924866df9170923f05943328bf4922b14b4be24913949e2c2c59a86b3165d243e48a89128bab18242ea490d86d610bc5994397872e0e642888cec92131544c18454f8a9e60c2482c1830dd5142e332850a91ff108430487ca91ef0b9405148ef893625a22b1c2d1023205a4448818d296a2af445042cf8462158a0f6c2cf03d9238e9d080c31b81236697a8fed29ae156a458c8b10c7e3ca40a0907891630f840a08f2c90e3030c4aa4827a7fe59949fc460380460eaa0bec32904f23fc4ba7812f009205f441388708c032364346438d8c7a2efa061cd310216336c08581090186071401140c385ce0e3408581af0186180c47184a6871b06bc06181b1035202bc458838d0c06122436484f2871b02bc14680b91582324c1c6825915fa042c07f84990c010e3605c8023021206bc0618e31071a238a0d0c9050341239e125829a91ab009c8d748cb8052258a0fcc10b03f205644af80b31bc10fd61fa933e90130d5c2918808912f4e3c3664857878a0fda21dd20708760c32017cfa5005e3e723f0c0d52c8919ee2478a4c8c5304940ab454b8406152a217c629085d0c3e33d830e85731ba415c4047808e31fa23bc1e308ed0b8617089308ef31f1c3bc479f80961e7a0e5c4c903951f5e3f086668413082442b47a9807616ca3aac049119511de0eb84768e4724f44ce86da8dfb09e415f46cf8ba2430232bc65704aa096492146579f42095c7ec462fa0ce178c832461faf0e368422585b0897f1734267920e885b4ffc18f86fd09c90d8e86e836305922a8c3e98aa3080a2acc32b8abb036a173454a93ff0f1e1d744e1836305922adc3708ab91326185453185d310562cb410c8a89065225421b1c657157606d42e68a9527fe1e54399831f099e0d8c55a842d097e112c6d043638cae2aec0da85cd099e2a549ff878f0eba0c7c551861f1386128455b86e10c5e2a2433286c106c6115c173830c8c5f2adc194862f2039187e0da85cd0cae2aec55c8609099e2a8c54a93ff063e1e3c1b184bf0eba1ae433296fd151208ec33e8405046a298c9b48ab0836b2a544e18ab714c6174c19d81fb1546195c55d86e1112e0ccc0da8a890cca0c6c30e81c10f1e08d43f88c8d0c1e02cc057886521ba29dc202861e836b0ccc5318ab7112e05d4b1f86530c421b3c64681b5046a090c69794990de231c2367c89702ea194cb1f862106662adc53185d3049a529c07b8d970cc238c413c86f114ee08cc2e782e71571187e30f8ab28caf4ff41a6865703b6066232bc335069a4ff42e68619156a132c0b389c3156e2a5437493e71b9e1e3c04e875d04ba18be11a938314c50cb619a974d1c8618bc19646498c120e4a2ded66527fd15360a182f48a7347bc31e91f085ff0bfc2be82ff0942196a17fc37300320dc4284951f0dde195c31393e92d3d0b06186845505e906867788a311df1038620a8ac4806707ec26e93a0803701340248bd70a9a006c00b8015195a264c019827d01c100ce01980150036005c65681a10a9a012407f822f05920afc0f182c10c5e1b543079673002615842e6819904760bfc125833519d2192446987930f1e208c2de8539190516f616886450c122aea29ccb89190e2fec2e98b2c85ff15841ae8d93081e0be686e8a4505a228a490a89da81c300641648033045e59cc9d780150036005c65681a10ac21534026804901fe09ac1478539058a077417c8c1f18ee320c0708ab685f3)))) (q (q (ReplayFast.packedGroup 6 0x4334745853708524354128814309523d4c0c883bb219d06462d484c70d1e064435781bd164512a61cb90d50a6e0204b0f875315c6433c3479845155d116e74580112192116c1f68f5324ae178c20d445b872e020486693e904a20fae22b90d4872f116c1cb80010a4202048668e8b24ae178c1f590b1029226ecc2643eb872e000422d8f531d1618141f5445b872e116c234c081219a081e10390ce88b702041d7800b07df43540008081219a3a2c128829b1bba0fae1169082872f0e8c1cb90cf1d960eee04090cd1d163d4c1dd8011219610f486a43bba18e29f4864439781024334103c44f21a902060408f5300460fb4867820704a2117486a420781023d4c01183ed219e0fbc86983e31d160ddc00082070472432c22190d4840f178c86490c711f211a45ff4081810207e65ed90d281030204745809d24ae07e486383a1040d07e604e808100023a2c2f1852124ae07e2103c0010bc6288a040d52106ee02041f583ba810343541bb809d1d16434c04083df24ae433c0de92fb0d5e1a3c4f2408186ee0944745809d0102432c22590d48103434c86485871ea60204aed83ff072e23f2040c45b1ea6432404080ff006a1ecc3da87a7040e0374852843508ce11cc86394f51a76000222dc05700b2420c44390c6840f43241ac86f90406081c84190a5110e10d4863846729ea08bc00043bba19e094422d8bdb218907e601a9644800300049218bdb0b81000677385d7000208cc773913300ae1704868852d0072084c3a5871103f20f8c1dc8023018648dc2f9825083f3434429680011dce00e41098747267a489c9a28743261e44ccaf684152ab609348b740019dce175c12690d10a5a3b9c01c82130e8e4cf43a587110e86175c2e0916f261e3b9c11691db03f2489c043955b268a0eec20a84a9244200041d08149246d07e611691db1dce0f8c1dc802303f248dc0a483628baf43445848fa08b83485caa490d089530ffc200983f24410ef625483bc8b77050c8d045b38b6614ce27e86f28a2f199443d44878682175a228c6fd0f810cb658384cf182d075e13c812f0a6504ee19d81d7065a04ec16886e7155e27042288a870cca18743c78a610eba19ac16480c11556174c16f87f104321854b398aa688a30cb409d82d115560cb4164866b03ae04ec16889c12d4e23cc5538615155e1b9c19d84150ba6597c55294811552198c3f8878f27fe3bcc525413b944a075c635832d2cbe04ec18b8425063613740fd946117dd04ee1968aad2cbe075c63586e303ea19ac164834f0f1e5294a408c630cc604ec9c5938d0d925bac5f7816d164a0304479413b98c631ac37181f5069e1e3c19d8b21159e059c26680d11b7204ec382432d83ae11441968a2488a30b2433581d71172145c22884868a2f0c5c08e8951044a14ca228c5bb03ee1b9c45c834f0f2a1e342288b230a2e31940b384cb1b7203fc7f8815b17e220c462f4517a902315a228c8b908a2133c2648b1d2902453a228c6090dce07dc1a7879110221e3c3ae8793104622e422888530726145c35c86bb0b821b243188d5f19ea134c24586450bc6257c58e4533805214ca2e0c127058a086441589b316b116ee45c8a2713b20c7c9ff84cf0c1207c43c883931022288422884d3140a357c36489b2890f286c45c82c90b9a121c45c8127098e2bc46af984511f61b243658b3709363ef41618411086a20e2243c8b917fa07dc373834f0f2a1e4439988110b76313407f84868b7736849ef8c4711822faa243c2c91b8611445f5432d83ee22e4635842516421b8c1a787950f221ccc3c688111896133c196861f18c50cb6a4094a483af19ac0eb91d727fa1bb416498331abe28944ec8a1f098e13540f88a21065a43a450241d7a7fa1bb433582c903ee075cc198d5f298e131c26a8c451896311c1968beb0332121a0ebd65f005219ac26d944f03ae070c2dd85c103a519ae4cc866b298e4baa335c66b130e1d9c95084cf130e19acbcd866b0ece4a844758981018227ec58d93ff0f1e1d7420a9383046a20b433e882717820b3463149fba7fe1e4440889fb08a22f124c0c98116fd1d9e45c89988cd72d9c60989991172174c60a86e5175e185c4758aff180e2c1c3358bdf1812261c9758bf50ece30425fac66302ce0a923b3d48111a119ae57f88eb175e305430b86e50ba6301c5838165054a199460b8335069a23ac2e98c150dca2ebc30b8aff180e2c1c0b282a50cd6186460842a581821fe45fa8767054a20aa604c34d03b5301e0f781f7160d2fe6696820f18ea00fc7d84bdb814a263c0368f888b1b16348004bad80da08ca5d2c06d2b2524562988914974705940e64b1b97be2fbc1668ba492534a1c82a844b252d17de494825088eb1b2423a85f696332c6477c8e7308ae3bc21bace1706ea340258cc37523f12c5eb39843529224eba316c36302061732241c5730cb5120622b911a83bb36342409321090618b40ee86cc95fb266451ec2cf094d266e483830c910b25cc119427182a2054c436899b110902264d294d280170fb4138850503620f9c9ae88152aae022467a800b147a0e7a57dcd7b05b12b0614e8d4e957b16245d14abba862199a0fcc0b9004607e255cc34b0f26208c448430786160c1c14a4ab782920b5a55ac29d05a501de0a3807688e307d408c84708cbf13b432f84ee9567) (ReplayFast.packedGroup 6 0x172c134472b802a007c3e381fd1131167e2cf88188e1343fc52046ff92224e5a180c3290601145e18e85168dfb02cc5eb45fd80da09720bec2db02f90c162fe83048dcf030c879419d83ee067211fc067047d11d636a84748db7006446a46b982161d52326cba52159166636d864c87af16641eb45a1849a21a217ec33d05f90c162d08304816f095405b469985c635ea334c79f0771072e36f81ca8ca70164aba446186820a9c1548aa287cb11841f292e88c8f10d47f644f995f213e22cbc1fd0dfa057a2b1c227003914364cc830c87830f04432438b999a3884012835d0d7e165c36d4361929245144b7433f8102431219cc36b0dfd0c0665986530a39060e36f8300801b003417a414f86820304395414d8d721a62056c4851126484a04bc70d02a6054408583f707fa025c25d818280e358241b0870c806f1dd4b458725023207d437388290c2e0cfc0a6814f015a191c2b180dd00ae00dc2a185230bde01c4384876906721cfc67886690ff1011e47692d31ec23eec7ec8e65198a0e2a022c50d008e0112158c0430c3100a601482b084e300a413848d580522352471c02912190fd601483f48e4700a4391417d805205f229fc0290a7d1b5e01486d6806300a401848d7805225e2463c0291c6104c60148130918700a470848a9805234ba1b0c02906c1188601486208b9300a42e44895805232b2444c0291c11221e01488c281fb00a407e446180521182440c02912f521ee014893e90e300a483141d38052074a433c0291c5521960148be690bb00a48b44853805228720bdc02902f5032601480c88c3700a430d438780520e1a428c02925cd20e601492f2906b00a482247f18052386a3f1c0291bf51f0601488d68f6b00a46b945a78052169a3d9c02915ed1e9e01488c6803b00a400e4771805222a23b3c02911111d4e0148b3286df00a41b746fd80522252379c02910c91afe01488808d6b00a443346458052217230fc02910a11476014851c8c33337c6c343018c120c02308d36f27fd180e3598c9f2e322ce22fcc1f111a5175e00085e32f39170602497c68737293c5628bcf15150e2eb378212847f4004c1f838b0735023611f808d15ad159e19e8ba287932a541e445458b8a097226dd0751cfa41cc7a18f151fe511f606a86be869f0d3c74544638bfe57321a7ccbf0a8a3bac1a784db0ace14dc9f1847c869f159c72b852d007e0d3c12887ed1a8a118c6f5434f869e136a2b3ca0309b7000426d8cbf17b63ba41268acb1cad136e65f84db0a8b2f6c77444db80023aac2c485e32aa912a6301941c870700e41c1447d84a2395c1378edf08c63b941ef80112a4210fa231c45d1dd50d3e745804d08c60d3c772446386ee3b8c2278eea869f14dc76583791cae09bc76f41b9866607ec0bb84d70696524c0dc434b866606ec0dc8d430bf235a2195cc4d1896286c622848d1259067e1a5834903ee28920cec1f3180e22e4549415b891e4c6a015c15b0dde31249c58c13005631a4195819f155500ae1958aab02b606749fe8b1f0206304c4398c5b0236123c19a85c708c619fc6308e3302ce1ad40f0802b2cb90caebfc815b82b6319c60986e706562c7c0ce8aab2e7e5a5c08186b303c20bd462d811917865a9c3d88bed2f1a0a3c18c86c1009a473c22c91de82b7304c09d832b163e304c62481f118ce1b9c0ad80ff069e136c2698c69171e31843048548869f0cac58f8c67033a0d3c63484698c12133c902434fa98e31220adc32b163e304c6248c67033a056c62d8615091a5bf42e38c68865722e4b9f8c67033a2aacb4b93fd18d2182418684a7182607d4ae2832b0c2e0c6c5e196a717d90cae3048aab033a0d2c0fa95c515721e3c3c886b917861d7440888532ce6132410c8c4918c25204629933516f90676609832b0dde067455584a519e906760ce8333163e0cd41948c690b622fb2195c19d066a319c164819d062e304c1a58791102231a41998329163e145c5f6419d98260b9455582e7033a31a49fe8b1f00da186463084cb02060b24b9786c117da5304624419d989206741738c66833b0b241728aab033a122c60981f50dc60d443c8881108d207ec26e832b17da0c6c332860910a60d3c26480c312aa3182234cb1f2dee304a0cec2e5155611a463084c9033a067c609419d859207ec0ce84dd0656319c5f686090a16304a234c2e51556304c1738c672e322c7c4389452869f514c9fe8c6118d213241c9419f83ea1b8c3408b8f069e1e543998b1f08d2133c0cf4469963e11a433b8c6088d307d43718681171e0d3c3c98725163e31242698a2301aa11a463384d112c6122c62d810302365e3a234d719163d116e7448ed92a92178c1378ecd1dae3b3c1ef953688370cfc3f142498fba09221f7cd9307f10fae7ca85e31f2500260048834877718442c39444872f238c52542078bc6159a0fcd55326f10646afc95d4810307e41cb8081219a3a2c0c880010a6e11a43b884290776495c12889c30286116a0c8c081219a0fac103839703224fa21f5c56107dd06462f18191072e020474583ed07be3d4c92b90c90c0a106c8418d8d218d06461cb8081219a3a2c0c883eb04a201349f4842901e2605c28493af116e11f410396150a8a5fe41f6925714490fae04083eb2199116ebfc89c08323431c0c8800108b611a20c8c3970102)) (q (ReplayFast.packedGroup 6 0x46c5e3967318bd08760b38c65290231320adcc1702b631ac0158b810ba6289c380878f0eba20ac10c879310461dd4a4c86e9018207cc4b686b318be11445e3889102325a2c10e85cf0c16078413685910f59114616d967282b7289c01587010f261c940f982e7061a126462f815b189a03fc0818b43164510ce513802b05c659cc10c982b1701033e3998165019e159a105c709086e10cc1054437985a30fa219c6b31472327c20a8c8a881f321c0bf8a2f151a22e41b184050d6631ea01dc03b0a661ea21faca8300550f665658ef487a7438c8db876f24c10f3e74c85e31d350f3602b85f2877f1a440004323818207cc19140d381a65b6a1dec9051bb50ea61ff955a873f1ad415f40bf818202fcb1440078f72162c0038f0a873b4e1c73e40e581ca0442078c71f01e21b5a1b7c36f09820f7c41c439984963f821c4c33f21ca1a44871419f946e285c51d84211911031e06382eb2d8204743f48797033d0dde24e84e0865b05944be432ba1d6427442c90f685ff297c45c8adc84eb4a3c93d8b2b2301076e76e937a80530dac1b483df005107461d6802a830356b43fd88030f4a1d34a7a87fd04263a120a6c14d2da5024e0498f1282c7250417a412b8a425692001c12b0496000a095c12b1caa0954001412b9d12265c7668bdb1db23aa42c4812b1db6411c9f940039db6265c7668bdb1db2058c767858702563b541a786951d124de42219559100a3b44001930f077a13ea0b1c34f02563b544cb8ecd17b63b640b182f503020f8c72a81d11dae14842f188cd101e1d349a38e8883a304ac76a89971d9a0ddc186844f1db506060958ed5132e3b345ed8ed9069e1a5417f8edb0d5e28bc7a48a8d0bc63b5c1bb89c30cbd058e4cb8ecd02c63b5c501834f1db6265c7668bdb1db214a40958ed5032603fc34a8e55007a30644738ea882c70d3c0958ed50326265c7668bdb1db21a542f1816307c63954466880f0e9a574474441638b9a4ff4642412b932e3b345ed8ed91db604ac1f680232a260bfc1868ed70bc62402095ce891caa00fc4cb8ecd17b604ac76c8edb0a5209bc109845b1d9e1d1c1ef933d05fe16d43048c82825704ac72a82f51db6265c7668bdb1db23a241378ecf0022112c768412b85ea265c7668bdb1db23b6c29483ed004605741b18255049a243c7548e890d220ac2092c2e500e103363748db880e350840fe88b9021a041c09284a502a2058c274812b030201c428785070a2a1c4c31981d113560f5c38683d3019a017c11941d18a1e167442e83cd1f7a11420c0c12b020e043459b942113461c7a095c1072842049425281632b6a4ebc35c88b927d21a94086821b00e213d42b084c702a2122c07f81fd02fe06040cc81d106560a3c19a8799025e04aa0e8d13b066a17e43ca873327be281c5d3926517f5060645c81d103b613820b1c125094a060410d81630a6a60c401295b52b1e1bb435582e10ce644ea0b1c1250302058c35c84a503fa09d4252866a84eb054413a832b843635ec2a24275851e08bc9e94181824a1ae4086827503020a5412e82710465060609284a502c609d433596c303024fa445c866b1af62eb41138771023a1a6c09d832c84eb0494252816328420a3c335882f281d06060929421094a10d40838475281e19ac0b1c125094a041ca1088b90b9a058c21993b50a2a14240c0958f0ce231342348c4a8303508433f832b02fd058e9f488ba824b611445c942112d20494270415981922cda095c86709c1049609281fd10fa05fc67a97f90d96058c09581591bbe10420b1d53702bf0ebc9f4415987522cda095c2c907520caa092ccf50d8e1b2c092812b07125c040ac8679081e4ed46ef850927c621d2095c12b073a057c288850503fa0dc4a03863682bf04ac1ce8511024a33d436393b5077e48cc0acc3cf112904ae67a86dd117217342db81fd02fe005400f86eb11321e9c0b18181059203fc0cc83510f2a1ccc0cd84c7308904960fe88b9024a0e64b0c80150042057c86f8158824b611467a86dd117217342db817f098e049416483510f2a1ccc09587b7117217342db81fd04ea232a095c17f117217342db8cf50dba07f409282c906a21e5439984c70d8e04ac1ec89af073e09d613a867503310f66282850f0a224c349f1801700324e4c1ec96b684eb232c42586ea824b40041198275024a4f920bfc17727fa17343cf8c1b105230841fa811b02fe1f6439481370b6e283c437899316d2053c0b181652d1e2f820bfc82918421e7c60d83f502ee1854a5d841f086e05fc33d8c1c886f07543cf8c1b07ea20a461081770dda185433d8c1d09aa13ca1fac363086e05de60587cb141e19142e681b503e620a43cf88b9092207ec60f8c2118461b7c60d80a1183a135c0bb833312aa514c6a180ff07ea1b9cac0808f0e4e264c45484df10c5028636f86150cf6072c05098370fa2177441047cb9052372a322cc0b030a308c4148c210f3e306c6e584cf0c8a0fa41b181030f96108460e88c117c22064a0585168c8b20a46e58c23105230845d8970b06c60b949f284a302ba043432280ff030a1f3c18b819925be4e023e7c82918421e7c60d848d099e06146a4910f183a552423287cf0e6a2064121867c9053302c32ec4a10afa2a42311c5730c46197240cc5cd0b6e2f840cc93dc8f3f29142028c0a8eab) (q (ReplayFast.packedGroup 6 0x134cc0d89c0889b1e4440881730a2e26da0b9c33306c602e44df80cd03f613740199453139e06ec05a89bd139211340b984c90aca2734304850b11023622226c44d137a116c4df89c706c602e423089cd0c1211a44e4846d8666514a234c4c9156220c2230c86b06c5116e4df831b137a11367798362835f030c0d78294867b185424696d28553090c6ed42a39bc65312150c66502ca0cf415082a905460734b7842a18cca0cf43fc84310f120a84a624433a21a5524934443183de247a1f7ce7f1dea117c7954373a49e413c3298ef6829f053c3f440cf819e22521a6d76b0f621b4c464843086073c842258e7a85bb2a740818b10854b284c4e482d1147508de9298c9d15a637445a040cd869a171c0e193fd0b9a168c19a84c7046e29fc1528363020605fc0cc8dc7190628b460280cc854b0a9419a86ed0d5229fc2e393fd11de4e040cc866f024a17da152c3350dda1aa43368a7f0b8e0b749c093e9054a0a6a16ed3fd03860cd42e386ed0d52198453f85cd0b46131c1b182dd04ba08d40bf81991b8e320c65b8bfa85bb17341b18103102a16ba152d38105ba24941b942378dda1354627419b947e272c51a86b31429065e6158a17082a30f20bcca17187a1054615948102fd045e2e980c10682118415240779266362419a830311c20ccc8e98993065229c40b286650dc2004c18b85d301820d04164807706d6045c21583a3032e05e45d48d98832f10b427281830e5a2ee408c870482f3133c0b2866506821a7c1528bd50c122a0208bc341092e0e9c119821904d21d943b187330d8a139434f40779266264c1948a71032e0b2413b817914e2362403b829b052e56dc19a826b2a36004c8e983032f7a5b7406a9517089101de4c98d8911c224cc164827701fe125c245817914e203041a080770b8e0c5c19993cd04aa0c0c00991d3098e134c02086e10cca1efcb6e8165033636e454282372d661cb40c18607022e1c120cbc33323a6059419a83030cca23843708013062e36240608341279a09542638041032e03fcb6d819b2d6636e45c585ef0e5a182411b8705153e045e4a58116832f0b245238405061101de53881970b8e01da0cbc0a5017213741f78c8c80ef0c0c33288e10dc2004c8e98a6302ca0d3c47085d31b1203041a082c90612035414d840500ee03fc34f81970e6a1fe21fdc2c9133205e413b8ef305921cea0bcc9990af615d40bc4303923a36445ee417986022664052817502f20ca4164829b052a5b3c18143e380fe325c3478337adb6233a13acc0115e5085e1fd8199089904ae20a888281774bd42f188e880a7391c87140319c26085a011c2df1056014a003c2550096001cc0b80230b8e001c063802307c602ec05c824d290209d41f680070b8e533c04e832b00620a34c1a8dd5023a02041a784690072242c567812b066d100634a86931e590cae22d8cae8063008c1f180bb017202c4126827507da11b41169481000e012c2e3809d2be21414284832b2ef2520417384a7159e00c4304829901ee0f84135811d0ad10cae24d8d5f0d96600205dc02307da0f8c00385c718ae100414c80bb1172126c252824d141610d4a5285590c120cac21940bb8802008c00380bb04e9116e00086930d2a4b3a05dc2990b8e0f8c1f6809d0172093416d82e7115a529405d8c5711a2453cb8c89948803008c2e3800718ae09d41f680c3049a0a346ea811d08d20cae267914e84eb008c1f680070b8e533c13a8c5712b20a6c14a80ef063323440ad813b10d65b3a13ac02307da0f8c003804b08da02c411980670aba08ac4408fbc800f533c025802307da0f8c12a824d06d231f422d83a1074e171c23684a30942125c003831904ea020400080392ad6149c3a1874b0e8e1d143d28711267a4c046d692232bbe487213ac20b06561a5494992ab233e1004489827510590cae1958491093a43ec42c90ee893b00e4ab585270e861d2c3a2930b0f4a4c3c38893011b5a49f4ae79539237612ac21a9286892342848c59603230511ae100820521410c661a7846b06560c641028eb688d73ad47868f01135a08b4751431986563c3c18c8f0286571a5410543198802244c0c98275105a39b475b9747051a1a542c3835f10123ae213ac2eb06322f8a003c46b04ea3c9477f8e970bc6001a13ac275065511ae94692a7233626b4116915084eb09d43dc9601082a59d2234c3e307da533c1b2846888b7008c1b482550946116a234c081069e00048b6922516563a0a22dcc7d00965f1a219d19d259a4a4442c92a8883b0b441b1433b806a015c9d5887884a7272c249841c819f005400f8898818f033c5578c17018e056ebfc813a818f056c60b80cf155e22e45918a2700561c043c987d518ae5fe46268c6b29023194265942118be1234210861508d60dec063415b819e0b9455740cf819e056c09b8da50a56484210ec75d3055033e0ad8a2703e604dc0158bf1043a2c8c60b8da52422047412987930f2a1e3c392875d0866040c62f811b091e033cbc7421d82b604dc6d2886b1899056e62b846902b6122c10e8d1f164508760158a27182e2e0422d846905c62f1c08c87010f1e07cc19d80c1043a1c12234cc6b0926056a22dc15b0916116cbfe8c4c88b7315c6268b23144e00ac60b87010f1e1d7419d81f3290231940b38b8101820b7c38282190232) (ReplayFast.packedGroup 6 0x1c0c08d9499172106ae09b82d1054a2e6c59f86112705059e0a780cd01ce5ddc127823501961c9c1198219016e03fc0b38c3714262c3c5b78c39187630bc06087bf2e16174c372861502362f945da8b29090e09e4330977a82cf04dc06684c701fe059c2b48c3d11fe30c20b3c0ff098e033410482190ba609943b087d502ce31046548c3482cf03fc2638137019a08242e984e1094e5ddc0e781c702ce06ac0e58b0c84132db4b57971716e5073e2758219098e174c13287650f1a073c9fb414f81961c9c11980e7016e0824066814f14922a8454c8a9f14be2a7454d86e111e9053e0668173046a08640a78a6914a62b44060861104c508260658233021a09c414a414f849e08d410c84c70026129c06684eb09c2053c0e7c3b30ab1053e0a781cf038e08249fb84af08422b32104c7e50fd21d8c3cb82632ec6234a0a7c2b90412053c5288a4314ae18545948a54841305cc35d866314b229bc0608208826b032c119815101d6018c0788134829f05cc413881702ce053c537420982ce121a0d5cb1316e630f461c8a1702ab059c06085d3090d039e06580b7035606940738c8d04661bc4454809110da125c30d80f185760a52073c0cb046605540d281ab0de222a40878109016e032407393ed246a033412e8e21052a138c11540e78192026438f82092465032e07380cb01e2055626e8b3681e301b406580e709ba4fa429d82e702aa129c0d2810f021208b405b85d901920c043ad825d08f6389a065c0e703560b9c16d815500da0b2405b848b01fe033426e84d7092e0974110868d1152032c86e8bc902ee0ae40f040e7819a05543ee82e705b601b416480b7098e122c07f80e709c213a433a80f106224fa427a819902ee0d8c67496608623125c12e850f288103c6073828d00da02dc51940e782aa03fc07383df01e2031c17382db00da004c015913d0bae0c7c40084251a7a2bba078c06d01ce0f7c05b80411a2a05543e384eb0fba08b417382db051a122c07f83ab09a6125c04993331a0609742f883ff152e0bac29980f1062215141c44311aa920d9c291879d0f7a106492b80d50d223d82078c56901e255241b385230f3a1ef42238751083103c62a2805281cf055405b806d07ee0134ba3813309d60d9400987dd05ce0b6c14682c9098e122c07f855920d200ac063850728820c44330913d2f221e4c3e680e7084a182423240e78002178ca1340b7898e122c07f8007009209341f881b117ee0f9c18c82c902aa0a3416d82e709d608b411897b90f8e14ec05b877901e20dec06684d301ce125c015811d0bad039e07385d71b5e269c11b86090ad1039e00982d91602036c372872f077a039c3048c03167a1b0461a43bdaa920f3c294852286332fdc0248567052a093411780ef03625f1c1f383bd0946012438f80cd018e23448a78319063e44a21dec0490ace06c4be383e7074a0ef424d87aa877b159c1d281b100925f1c0a98bf701620a5410680ef049a001c04e86d52e0e58441de867d2ff2113456785d5018d0ef626983bc8acf06c42b385c08ad32b5461f8603194d159e1198bf701620f9c0d883f10092001c08389df07561c7c01588d12ff204ec8a792d9063e03340634565ae6e2aea2acc3f7009a0e841b486d70ef1143eb9b94310a1e1454472454584261d2c3e1841901aa3e043b78faa8a6701040b085331d1a3af43b78eee8a67552474e84471d2514a62238cc12faa42a43ab91048a47424487291190f36446a24cc9152651101e5e48ce903c1100e26e817e82d35c9420383f680cb185cb3d898902d21b7c61f4061894a126425086ef05ce100c3e3806500c207ec3f78860880753b448188aa807b00f40638609155a040c59084dd18950cbe24b803d019a112c22f80ff065e23a48828f19000e0e841d38fc912521a8495d432f81fe10d414c8297062e08b4118832f0cae445c794915501aa5f6a197c0ff05320954969824b1a4e117c291832f08063bdc233d17b17a23eca201c7ed0e861e941d0801108063c0c75295e91e1d100e3f6874526021d2c388895d0206119c2018983228d119e304888d12690cbe29190e30c9a3a6c850908f002217bc06e832f21f500f622e8939000e3f5401e83a1074e3c9494792cb01aa59d4889403d88ba24e40038fd5007a14a407f8c6f222614cc2338a09240611cc94787ed0e961c44ab98f2488cf0b9c10984a70e86119c23987a5251e3c94a7a8231259514ce24d82e5141114a622e844b256d139626e83fc89bf2cd4b7b8ac288d311a40b9433d8c062b5419e8ac888d3278c2348a3e89ab178c23c44b18962000a266c0d5079d132e50c8a13099a275a260c6351866284450980a102e50fce05284d312620fcc363836b10f5028630480a088db02e423644ab8d7a3eca24ec2910923446422f8ff486e70584aa4837323d111a608196f70296046c51c4461894232c204dc09b1129116e7b08fbb2cde59fa226d7f9094619aa049c40701250f5614883d482e7116c06689cf137e05cc230844d139226dc0b385bd2659116e22d844d1392107c21086ad138d116e22d8173136e26fc18f844d13922734009864908c311344e48173136e133422dc0cd139d113606689cf02e626dc4df93ff0f1e1d744dc844d137a19f411a9369138a52041b1444d819a273c0b989b7137e4ffc22689cd06c6))))) (q (q (q (ReplayFast.packedGroup 6 0x53c5ce860909260b444f981f705b626c45a8414f85ce1f4c015412b828a29ac0a78b5100565c645ce812b170d053e0a78b9d05c6189c345802a829f0514b8c8a6a828b05145a883e900550516bfc802b173a0b3425182e5061a50842468b928257128437786e313e607dc435938112622b9c5358b99063e040c16584e70a9210f4b7b410585b60c32072cb5b01ca2d8c5b080cd020a2b6c45c8a5d16b22d94bfe846d0916125c5af80a116b90416095810514b904ae4f480cd16ca2d5c5ad81ef00de2d7c269884f16b104160668b6516ae0394b8c8b6281cb03343778b6501ca2b6c9c58b5a816b07ec26e80b5114903965ac89e916ae2d6c37781f7094224c40378b5e8137005c00f82430971026643883c711ad022636486c70696529c89d40438112010c11883a70132057402683a30a6e08bc4fe82550496026c1bc9844813308c429b804307460e9c044857d04960954117833301320a5c13583350652039403b845104fa18844c880a501ca05142c0829d098e0414095836306d60f7c444412b929a217c48c80d52aaa3a840958efc828b05cc37f894d2fe6217a082c0a5079203949698013020a053c0b6864102ce051437f885f1232325c03f8337124505b674e8ea71e5a3c144418415084d059e54f8a5715ae2f3c547414f929a399c7288e5b0c82220c20a8ad2820b052c06a8f6b00e61c3c37b877f0e8a0b5c10786411ec50396186800305ea052c0b980d51ed604147a84099809a026403b830d00060444ba386db079203547c7843d1f2d026602680e48113010c2be823100860e9c0528537140608bc2ba825d05360a5402680ef0112077c0ec80910602387c6ca889c811308c414a829b00860e9c0528a0304ba15d429b822f07460d940b3824704861884b658e27110e026442880cd122e04dc044814f067e0d3c4d2870314ee03547b3414f96020b64242848d082a053c645831f18490226186808916020b64242841517c60b3413a4089867e0d3c044923a8133091c443809905360a54077804d04fa19449f181110eb625120b3c0ef009a376c4458155812a0c0470f40e181c22b520a7c9dd16721054597409f96162c4420a89d680df4ffc3ca878d0e660c7c267866307263684225880c80bb197c1ef840d08160764a6d40438462017402185a3018d010e825806f02ba010c04f814b0d02034e14b826b01a60a6a04fd04b052e09ac14d806f02ba010c02e80031406168cadb8329018e004c1cb885f028a2534125825707c23a041f18e6c808701bc117904b013e3a547908e7b0086280c72f823105360a5c473825704d63acc0b68f1e813f0174037904b0462057414d829704d6027c2d180d3ab6e0ca41cb409f852e09ac186829b10be050401c825504ae092c1f0901120de034c7a0405d80de08bc82589c30462057414d829704ae092c135825525a656dc1948335072e217c4a686ff041e1d0c3a7805d061a246404f83e101a639ea02ec14b000619ac0a2829d1cd6017473a414b8292153204fc23100de412c14d825525a60a5c135824b045e027c7598f2102da397a04fc52d046201bc186904b053609540ae89c3028205cc06a86531f6d01be825823111ce0a5c003822f05364b4c194905902960f840378f7d1ec63dcc7338fcb088a015c1ad80df1fae15b4a9083df010e3f02037c22f000e412c11888e705360a5c194905902960f84969806f1d3a424485191070406015c03f835b01be1be438b937a80df08bc003904b0462239c14d8297065241640a583e125a614dc107874b0e3201bc78d937b232901be107874b0e321c443a18a4d00de4dec890406f81be0d6c02b8c5122ce050404f806e8297412c00392d3045e08c414b829b065241640a5853104261d2c38888e704d614dc3b5951f029e05540b3844b02da458c88f83451d6105b629882130e961c643a1930b056248049bb94fd2a061cc434186890682174c5e794c5030e062406087870f0a1e0c0e687630fee044c415860f058a0abc5d74167800e4b4c0b38e7901a6403a0b3c53104261d2c38c850301a6059c621901282cf0f7ca9a900c81a714c41098747267a1d2c38c874326161864bf994fd2a0635f40694155829e547c825800725a608bc118829705360ca482c814b0a62084c3a1930f11ce05547988f331e7e18642c485ed0d1e152c7a18f3b07be1c1c1d48f3c82ab001c2258f6d1f1e397402b9740829f412c003822f04620a5c14d832920b2095c0a78f4708963f220a7c23120960a6c12b822f052e0ca482c814b0a62239c0a78e8117a240520a7c23120960a6c12b822f052e0ca482c814b0a62239c2258f1917a2464a0a5c0070a6e052c7278a4d1d25052e825800702963cbc2258f588297412c118829b11ce08bc0a58fdf027e0e620a5c44b213204fc8444135a18624ac8b38bd11f2d046eb5386310ac9015606582330fba1c9c25380550e7609dc35888c1152e50c46c984c480ab04d4127823501961c9c11980e7016e122c07f814f026e033427081670356071c08d82d100061b3c0a580550e061cec258411b826e03340e384a72eee05b46508b451742290408d815482db033415c81370432198c33b89e315d252640e78b2923a605b430796ef1605071e09b85690cee180c5a041ab8356180c65141ab838e0b440d58ca4838f000c367814b00aa) (ReplayFast.packedGroup 6 0x49e01780bf04ba02540ce82331a9e049c29d80cd03ae0c0418382430452155c10684e904ee079c5fe41d781de072e3ee8e1e836b240c2b786ef0f8e1662093c0bf036900be017819d017e09ac13e81271af608bc06688af0396029408e834f2fda0e5c0a48df0839722bc0e785c104ba364c0e541cf962e2482093cd7b045e03340e78137024e128c46e811d2a92147c1a795f52259073e0668d7b039e029412c8535049e0e2c00e85bf0ae6223a0e7c5c1036f09746c981b703970fdc0cc41b784ba364cbe383f7003637c2017c1b7033a22bc11982bb017e30346bd88af019a196c11981cb014a04741a78927005e073606a8a248397033429d825d03a6130c44d811d26b25fb20dbc19d04fa08cc15d8225017e06dc44a8153094601c4045886d0ac609720dbc0bf1af603340db81b5075604720dac34704221d2c3d0834f000258b400081b5069d06de05f82331af61f74be385c104fa35bc0db801b033227da0dbc56304ba226ca2041b58d86260c906419d853602fe1478255017d062615e86f2817f0a2caa48257031201140b082130e961c4405f8b19033a0dfc2618ffe817f06240db83a502c20114109874b0e220dcc05f8b09036a3e3205fc189036e0e941b98045062e09ac4738ead017e48020dbc233008a06240b082130e961f0c1d58497047e10d41ff80bb082d06d679c95731f4d06ae72c83d91ded062612b818902c206ac58c80452add06ae0c4815d1632034c0ced3392091034e19a80d28313552412b81891ce63ce4584904e8313062412b802b008a0584109874b0e220c5c13588e7017e119c5848f8d2ae63e9c49e8448817f058410987490efe1d2c38c87432616000c6648e591dee3be475685e50bbe1864bf994fd2a0602fc34181ef298a2f3c150878305aa18e43fb418984ae55245fc874b0e220d1c0c492751dea479c82695752ae6015c225924d227e10e492f41898056178c8f4904f1f6611f477b4165828a486a0a7c7c519b622a20a2c41d02fd04e609d88d08257169cb0841058ade1bbc3dd86d881f30d249ab89e080d70c7406085d306821b8403580f90eca1e1c41b81b704d2210c31540f98e66073409c898c81d308d49c1806e8143000c06a83ea80df01bc0bf806f014203a45b6848d091e0412074c06f16ce02840e78a5f09262dcc2be82e70c4902860378b6716e227ac05084050255028603780cd16ea2dc45b680e915ba0bfc435846d16e602845b740e980de2db45b38b7113d603a452f80f916de5204095c41516d503e603780cd16ea133c07c865d041103a60378b67019a2dd442783e909a62d1c5b79353101603a2082cb732ff2297a07cc06f020a2dcc37780f90256297c9c08b66820b01bc0828b66825703fc037810316862b72082c0ff00de03e408297fd15ba040c47b8a5e820b03e403780cd16ea2dc424584a3092e297c5b6810301422b742368b6e81f301bc0bf40e585d24e3c5188483060101be037814f028a29b445c816480df06ac07280f9091a041445c82e503fa127c57281f100de2e1410f8b90820b03e424581ab029e04acbfe81b481f306ac304814f033a05cc0fb812b031203e4ae28a670c2e125c0828a5a8313053c0b981ab0c1205141648933037229a426484950636098a095c14f02e607dc0958a4306c601bc0c4419d835622e417284a307d20c3416689e715b207dc0378b4b043e2d3a072c1cb03ae06ac304814f14c227b40ce88b905ca571407286171691075e0a7848d14c22de40e7c2e52841072e0a2866b029e298416481ab1172039607289d103964ffa072c1cf0c3a03920e7cadf03971e44408851701cb075c07241ab819a031c066814f14de07f417284a307d2127c5aa8b97059a1234186414f828a04ac0a780cd17420b44bca879317021c940e58aeb09261acc0818b9703da06aa0e5c333029e0334095814517425e543c987750e4a2e0416884930d6611c45cb81ab96aa125c082414f8256072c0fa814503565c640a741ab83ea04dc0d581cf05a2124c30486b32b8a183c30b81d905b60c340ef827515be125c572427585b606e20efcb7b092e2e420eccad9169e2d345a4833312aa514c24b810f015e13c43da41cf828a2ba45cd833328a602e45c441ab8256072c09b8145039e2ba40ec893316a61c043c98b7f0faa2c9c5ca8405035507660a282db03b22e540ef82638a3203920efc7df108d076616d96ad0f620394135831b1a9618720e7c4c903ea0b4424986090d66142cae280e50c2e13fc7798ae52d5a2b620e5c1f5028a27d416897190c1227440e589f10cc6132435b831b13d23bcc4f741cb86662554a2980ff018634f40dc89e6835710545c6418994d2520420a8a6482cb03340a2812b13ea2ba45d081f7029f2e2420a8b8d290201bc5cd41458cba05144358b76828b051432e8b76828b05140a781650312061c2d880e48313197456f4165829e19742458adf028a197421696f702ca0b2c072852b1691053e32e814f094a29820a7c2e7029e061e17386ef0c4628c40b6c30103aa5fda0a7c14f028a039430e88730f2a1e34bfc84d114ce134c4238a68829f19744f641458b461974063412b825603345cf412b82562b9c0a28a6b13e607dc0a78b9d05a2124c304816d030e0394332831b0d6e23142648617173206e45a841879de62e1a0b6c14514d6)) (q (ReplayFast.packedGroup 6 0x514199833506520094021828f04d6059c03980e991be1732072c33906d20fe46ed83cb03a5013e0128043051608cc14e806f0053245410887490efe08642638029028a0ccc0098335062e013a047c5d305be20ac0e48a41085a278a027c04f190500a62638333002609f413d829d051e4b4c19a8329004a010c1458233122a08443a4877f04320c5c135833906d2134c01483df10a6160404780bf05a622c449180cf936a027c1968182817f234c168878f1a220e6a047c01302ce0b5402781c7194502261cb80c70112022e09d8c1481131824168970d07c1020e01280430f7501ce1ce814109b501a609a920a809f174c16a86e911a61e3c3ae82df105609940e489e32fe6373a012c025051a01b405f82db046214ec02786fd00d20ed453d86971ace36ec07d8395307901a6012804f0dfa01b41468045046208543a1874f26160b6c116816100de0d0405f826b00d217dcbde855b11b24bd47e295d514ee57b437286170ba65a2c19187770eea1d8c3f9938305e21644041824080d322b42ff843508ee11cc12680fb18f201a2027c02500da0a340228231042a1d0c3a782db045a058405f826b009e0dd47ff8b190d2e3f14a6b95d514ee57b4b45970f01d1013e012806d051a011411882150e961e8438882db045a0b941738161059201bc0668089046a0934027808b00e609fc1218ddb00a2023c21a84970056031c05dd13d063e52644ec408faf7a30a44a74073aa3601ca045c025051a013c0368161017e0d3c128808b04fe090c6ed8051170617dc27c8103103a13d2045c025051a02fca8d85f681130094036828d008a08543a587a105b602fc45697bd0ab64bd47e2962d017501ce0668b012f7a207c05d402f944a05cc48d89f8804b00bc0ce80731a6200bc0ce8073004a022c04481fb021e042c0778185017e514cbb5808f019e44ecada842f2ffa01e44c988cf0e71033e01781fb021602fc0db81750486083437587c0811f023c2ba857b191a08840aa408f920e1432045c1fb01de28c424186591b561bbc0d283010db1022601781fb021602fc119865b181a353ca2983ad2ed619ac0ee899a804b01cc017819d021e042c05f8d7b04fa251c0dc81fb069a4c84044822f004a06c443f915e804b07ec9fe808b014a242410d859b09ba0092045c18501165ff411d408983f606e413e810f021603bc05f82330112303415d81890762093c2b1823d02b248d2045c161039e022c31084332a9216040fc926a8117086ca208079119e55247d64089821e02fc045823280e700bc0ce810b021e03bc07f80bf011e022406780e50362093412c80b9118e22b40b08051097a084401c874b0e2201cc45a88ba81cb00bc9fe80bf2b56514c107976b0e961e8407280a5049e24242a784a707160f9424440e5805e02fc0fd848b27fa058412e80950376137420182b913260d8c00181e10232207c5e597671799033e017810b021e02fc11980e7181a353c29792e303f6514c9d088a5107a5dac89d801f191a145428485c9094d022608593fd021e02fc6bd827d019e158411782cf094e029431083a503f60584108874b0e2203940d8824d0346022427940e583f6042c07f80bf191a13942cd8e27048e100c1068363081e55240288a2901ca406418d841517e503960e8834e819f043c08580bf0466039c60680c9844a02c60fd88a4811f00bc0ce93fd017e023c058822f0c9e192c2b985790e4621cc03081fb177607ec087810b0b3604cc26e83010ee6167c12e40b1805e067408580ef017e08cc0738c0d29360412047c10f04fa1c2c31380af0f7608bc327876704461c4c12387b2811714ec15e82bb0de6074c0578824805f022c093819d005e02fc064938f01ca03340fe94210e56033c21a81870162023c03885750af620e42708314830f07f4067810d030e4b7c67a4187819a267489d85110a1256d41ae8287014a0fdc41c84e1042d0396077865901ca1bbc36c40c9833a02fc2e080c90116049c0ce802f017e061c14081b7048a18844cc830d26b2552468591eb09f6113c26991e4836f56ac107874b0e3232344cc800317660e0c39c4187817e44ec288851504920d72064c08b033a00bc07786590dde061c36c408b805e06dc04580a503b1022e0ce81b702a200bc05f8153026e049c0b082110e961c44064824d016e022c456889500a212f401c80728193054408680bf02a603bc12e886d107a387c0648281048a188434e8070836f049c01780bf039606dc06680a504b2093cada838b22760fec0eb41b7833a02fc2e08127033a00bc05f825d012a079c2ba857b060206da0f3c0cd024e00bc0e580130ac201bc4cc80030056031c2e9913d2fba2c2439c41df928628020e5c127045e067401780bf0afa104c39181cb04b21afc03095ab08de083c08e874b069e1c444d2954903a330a47cc41cb817e06742e081270af215cc0ce802f01de02fc12e80950602072a093c233005e0d1c108874b0e22353c10c806f024e196c1d681d10cd6174c001830d0072008c3b0875d0eea1e3c0ef8137266e55dc38085391829077e33580132f2217aa093c02f033a049c05281df03b312940ec41df814a06d40ecc66b03af55241be4127805e06741a380bf024e093405b85c1026e054c0a888ad011622540288b830979049e119819d017e0974093810d04e1) (q (ReplayFast.packedGroup 6 0xd649a293170ada1b843418977010e0214a3c40298bc64cec27e9554804b010c0368915002e00947c3824b17a24572012c04300da0a4496982150e8a4c043a587110e861e9448a822d004a13dc58480171f0a36b47c14025808601b414892d3042a1d14980874b0e322454012802907be005c78a8d45237d00a602180171e2a035480d883b238d009602180171f0a5f247b24021a00a21e48374019a7224aaa00bc021005201b414682e705ca0b6c00b824d115a00640168025000e0bda016c02501725074003804b008600b41d7802f835a069c05780b90dd6376c07987a3070a08ea016c025017202bc4568007005e06b40d38025000e012c021891504221d0c98784a90dd6376c07987150f46024c1ff955b20b64a6422592a48033005c126802100520b6c4568025000e01b4021891504221d0c985828d077201a4a808d0919ee142403c8289005a0bac04d84e1097e0064031918f2026112c8ce4069802e0934010802905b622b40128007051a0fb417b406397a64e4482e8457255d006600c802fa3324634225901080332f4c9c892a2802f033401080290bfa0b6c04a828d225e005c01480210bfa0b94036802500862454108874b0f860b2411a802f00dd005e01482db004217f404a828d225e009401482db004217f400b82e705ca018c03480cd003101a61b5951b086a090c122861f11c5006601482e705ca0b6c01085fd002e018c04a828d00da0bdc012836906d6010c1ef83af003210fc1a98485023e0354181896a80c7025411a828d00da0b240378021225e0334012804300c600ac063913d293205cc2498a2480c700ac06380bb2041014615c8350809f030406280a6803300641c78300805f004c0bf8ce906a21e3c3ae9369005d011ea4c95ec805f105ca4c8418803309fc154401780520b6c01085fd012a0a348978021005217f4012806d002e0b6c17282e7045a0a3400c81c3005e4fac1fc84bf008618b426d402f80da070c11a802500860a3403780470c0216e421a91f50bb203ec6dd836d00da0b24017404780da070c121827f05020a340128043008e0e841b481550abe125c09888bd0b49011e012823500da0b24037802f808600ac063832b227a52642f18d7f13b1006601080290bfa0094036801704860c2c13f828105b6025411a82e505ce0a34164806f09d600640178047019a125c1bb40478026033427484e1098a11d432a81bf017a172c133875d0f1e00ac0639791227900be0128043005e0e841b583691bb60554028853d008e134cbb54047922a08443a293010e961c443a187a5009e30a4023933b1e8a3f1c2258fda809f25ac53c844b0a820e04782402f8026122c11a806f019a00ac06385db227a0d44a4c802e8033009401482e500da0b6c14682c907be004400c80cd0916125c013c62d06c6101c0bf401980860adc015862d0c5d005e2fe8d9305b60a340368019002e009c04882890a124c343b583f9114e13a43ed40198bfa364c16d806d1c3e510400c82830a0e1dac98683a107f2389c27596a911b500a60128bdb004a010c11980290006020c03489150112353c0278c0d0bea04dc28295fb1705013e012804304660224034891501de013401480030042097404a804f048651746ed805100c604dc5c14063808608cc031805f0e761fbc2d04029804a00a40418089008610ac3354089804a010c0108083053603bc0268233044a0af415d8b15115e374c457825d10da07ec39d4083804a010c1198021000e0974034804d04e25f1c07392e325d2020c0fd883c8107009402180070466097402682712f8e039c064406980420a6a014c0250086196c01080250086001c14d804d2ff25f1c07392e325d200a40fd94aa809f44ec70f85111a5100a6012804301de0412010c257004a010c1458233051e095419483350666008432d815d009e00a46a783af1331013e0ae80250086196c135804e805309541258021004a010c14582330576089413e828f02ba196c037806900525dac21a948d02ca0fcc1e3875280530a3c17b8329004a010c1458233057a09f4096829d051e057432d802880d30a2c147802102ba01bc12a92d306660cd4194824b004a010c119891504221d2c38c821904d60e5c01580c7122224644a685d3192e598c1519502809f000c186814b02e6059c06a836080430a3c194802500860a2c119804f004207f445989d50a22236a010c329009e546c012828b051e09541258083008608cc001891501125a7c00c80210456141498688bf02c601a2044c003008608cc1088747267a1d2c38885110456014441f8c2901423dd49a18f948107013c194802500860a2c119807300ee2662039c1050dde00844b9404f851e15dc0128043051608cc15d827d04f601bc147825525a60ccc19a832904962454108874b0e22086418b826b0026020c027800305ea01cc24b8435011218b2072c2bb057a13ac27484e1060a12ec389866703d21024390408985ea000c0218233044e0894969891504221d2c388821906720da4072806906f205ec429808901f20b7405084c1086d03e607c87930f1e208c3ae833d0047174c01140898896067c06a8f8e80e700ac06385d30bb6008c3af875d0f061e3c1a88bdf298a2c1a027c28b051e0ca419a833304f6020c012804304660aec112826b0112125c21a804f01ca) (ReplayFast.packedGroup 6 0x1403680091dee08c401c8d1504261d2c388822d2282015c6148fb280130024ae08854801300241488019069e21543a18005002e3af477c8abd1d5a0934002801100330cc41188019000a00e4bd0874526020024148852d00da00941f380cb076200ac01485d7049a49d43e481f8804b002400b8019035e012400280392f421d1498082e5005249b4ba391b2803308c400280392f421d14980874b0e3214b401483831f61002603c8255001200140228dfd2f4100260048005002308c477a8acb1cb1002600c8005008a5e843a587a1001208c400887191e2a020c0004019800a0114bd08231045a1d149808fb12f923da2008c01120990026002823100120fbc00280452f421d2c3d0852d103e08c400c8005008a5e843a18769002e3aec8da92752c7208c40029275002e46d4116913f1f625e843a587190a5a0b94036824b151201bc8bc8013009e186434480628033001402297a10e961e84296881f20990026002804500125e82008c04526fe3c5479c400580860b940368017000a00440168019069e01e412681af122a0ee410887430e8e4c2c99e803f004a00c201fc0171d8e3c3cae78eb6804b0ee41a795df002e3c4475f8abd1d5d006600b82e5000a0044016804300da00e40128001008e09340d78915042a0ee43a1874726164cf4018919f133e0062018c0170062471c9668abd233500c634a8d87262e4622016c3ed102a0a62012c0212ad61d149808743261600440038005045a01b400b8047049a06bc03483b9004a00b443c844f22a500b630691a32b9e4aba012d1c3232e573c9514011800a08b402182e500da0b24012834f005a3a8c7948e630a5a011c0268f2b0062032c78e843d1e2e0044ba385711e1900c6795869110aa1d1c99e87490f161d2c38c803f0a5a005c76281e51e4606544198031015202ac19384fd293225d203cc017053100b60368005004a08b4021801718ea1d2c3a487190f1600b4b378ea51cca3b1c0238f2d00f2032c38d8f1e80f30d3c792819504b61004787832505d60bb46c98eb6805b2b2c03c8005004a0d3c00b8e5f1ca600b47334079959601e2018c031119a3c9a03cc0050086005c03e8005004a31d43a3933d069e362c7304025845a010c036802500f23f648aa8057122a1af2041c18f0c2501e60128043000a000403c8083161200e41078747267a010c7e68fdb26f210f42c38fc700223efa041c043004a01e45848fcd1fa6113c7ed40798086001400b807900fb032c14c40798916010c0028025045a01e403686af0072083c3a3933d05b60b9c164832b0b6a4fcc2c1858501aa17940ef8a4080f314b401c820f0e8e4cf43a4878b0086000400b8fd31f0a3dbc4668695262e361c7df8f791b260bac192876f0afe064c7e38fb904723d12016c6910bde0e32012d56b0e8a4c043a58719045a01b4010802500f200b203dd56b0e961c6403cc527070500960218025000a032c023c017000a0a62012c021045a00940234069a26a491c43c9238808f55ac3a293010e961c64293806d070600b67e78fdd10f23dc2012c0212ad61d14980874b0e221d0c3d28005045a01b4012802d00d2011c8a9406980da08b4002956b0e961c440348043032a035424c4069a26a011e02b8c28805b149c01c8fdd1faa36b42218fbb04723f22012c527045a01b46bf81bd0b9a17f41fc806f1b2608d417585ad2ad61d1498087490f16149c03682c91f463dc419080472bc90086ab580098e8a4c04014400584aa01b41488005004200247968e8108ae3c7a004c00500860a440048e7f1cc63cac22e844b1e463c5c008826f1e190086002804300da0a4496982150e861da448a831705ca005c24580251cfe3b147948e631e561174b1c8f231a8a00841ef8f0c804b122c002804300da0a4496982150e861da43a68915062e08b41728017040200247968ea51cca3a0476385432c7258ec2f7845d05563c9401083df1e1e0d644228c270e7a035c06885930b1e0bf2010c17f0a020d8a004c005008601b414892d3042a1d1c99e800910921dea004c06d0522010c48a92d3042a1d149808747267a178c103860925110016021806d052200140048021258a41e422b92ce80430024002804300da0a4496982150e8a4c043a587190e221d0c3b4874f122a08b4172802122b20f841e692c880434b4c00b802108ae45347e791c300ae5754aee80dd2c76360c027845d2546092c96083df06660cd48cb801319d2018a004c005008601b414892d3042a1d14980874b0e32245401483831f9a3d1422b8fda800b010c012800500da0a4496982150e8a4c043a587110e861da43a7891500123f645e8824b233d002601680d5001230a2016c291045a01b47ee8f471ee258e4b1d81ff2bba29dcaf295ed0c7607cc2e980c104da092c7bd4005804a122c021806d05224b4c10a87430ed20c5c17282c9002e00140bf836303ea0d243c98725005a349c316402d87c222842f78119022a09ca002c02509160014016406384c209b2002c04300da0a4496982150e961c6448a82e505923c546a280d526a2184c002817300fa01ec2e18063255a0f7c72540638e861da4b038103083500b6012804300da0a4496982150e8a4c043a3933d0e861da448a8317045a4b4c02180291ede3d147ed8d1700ae58e4b1d845d01ba0ab47e983df1f7e)))) (q (q (ReplayFast.packedGroup 6 0x2a22012c00f12a6009405c8362805325841d8961b005e00b2012c3331146254c1b140218666378463c81fb107a0a62007c00505ca00940078255049a008402383f4804301a40668011813a047433e8994801f0094172822d001e0044023800500cd006606384930849004612e823500de0b6c17382c900d20334031400f800a009417282db05ce08b4164828b066a092c194800f005200440278e94802300144d08ae100ba00840a1801900223f7c7f183e1040a16244b385432ac50176002805c8053003c037817300b20354014405982e603041a08a5702ce2b4c5408ad7153e2a3c49d85d30dc20ab41558430808f0014570802b0bc62afc1e7402585ca0b9c0128059008e093400280cd076202041f684ef09da0754363977316020d4c5414047804a0b9403782db05ce08b41648c8d046a011a034c005067e433422a8250808f001406683b10102018c0338005008e39a472783cf031e124c5a04047800a011c0a18f2e80c700141a0817300c6097c23c81291c5a17842e9949927062a8453987630d0e185c3624067a116442c8868e950c0a3d6a031c1731492526452a4059800a0094172822d019a01641269557076202040258d090332146c3688e3502ee173418f8baa80b3001406692d30762020402c8f5b1e5e393c4768f5f1ec23d2c2f185ba80b300141b1804f1d363a642f18de6809f0014023908b221618148864047800a2b840a1804f1fed00fe0b98ad3082a2b0a014c005005100960028255001e4b4c17282e7045a00fc012804715c2016402ece6908ae3a7202cc00502860044027c6051fbd011e0028173099a2b4a012c005092605cc06a80251d3100fe0028a8313b500e6002817301c203543048e9c80533a6474a80258c7a3a72010c00515c2050c1a14019800a426c85184571fc1005e002849d21c10046002910d09023fda007c0051e5e3d8c22b8f5a800b0014010800f002e0014ac9400f8022010cad580050032000c00b822f02c2084c3a1874b0e921d3c3b487190efe0094aa48e9f1d7a396477c8029053e17bc1d296071de2003c07186410156062c5df842d05a900c606684e0804b00940028017002208bc018847f052e006400180cd00e20d8c0bb82cb1779009600b800500220a541948043006215440b4822f08fe0a5c00c800307fa134c01281a100c2025c4cc40318022010c11795ab02c2084c3a1874f2a9200a600280190006005c74f8ebd05f63bb2012d3bb266621ccada4011800a004400b9592802300e40028233004a00fc48a82110e861da400b8295009a00a4008855d00ce00641158333053a00c464c804702225d1c06c96071e3500fe012804d00520014119855d00ce005c11586fb0b1a0da401f853f04960a5201fc387078a0a12008c0050466005c0084029805200fcad58bf90e961e84abc80050032000c7788eed0c863bd201fc029004a00fc0af4047915e07f49868505112d00fe01480050032000c1d7865b027601744684029805200e600c9549035500a60148017000a0a5414b93e90062245410887430ed2013400c80030666128425189932e8e044414e835f2b7100c600c80171d8a394c5658ec68053001448a82110e921dfc0148369002e0a5414b8747267a1d0c3b4804d0032000c199824b29461284ba3811100ee0d7c06c80eb053a14fc0e9827307be16043068ec710663b0a014c005002e0a5400c8003066600a409b844d02b62ad2014c017000a0a5c00c8003036a129c3d889988033001400b95930031008e0868596803300640028021802e56fa00cc0210032008c11781612a92450402b84aa8047008400c80391a2a084caa4874b1f661c4438c8cc6804300640028023008610ec01c8233041e1d243bf874b0e321c440108d4f053a331c7e78ab71f290086010802300860eba011c0050086006400b8295122a092c01083a1004601ec5e8919e8047005c0028295062e195c7ca8c5908b5008600b8005052a0cd4021891500de00e4119820f0e8a4c043a587110e861e9410c80190df6031c01586e10ba6008c3ae88130bd201ec6d68fba8033005c002829504aa008400c8b092a9200e4bd0874526021d1c99e87490efe14b40028739008e3eb41179145040e00c2010c2550496009400c8021161208bcaa480392f421d1498080291f610086aa480391612001411997a10e861da429680171f6a3e047bb803f1ed217bc2c4854b0041011e00b8fb51ed23e347c08fad0c8205240c5403f8a5a3ed47bb8faf0d1e1862010cf691f1a3e047d382c7096e3eaa00cc017000a00640108295000a010c11980392f42095458480318e921dfc3a587111f263f341b0871d02923ee456082d68033009400b800500420a54003804300725e843a587111612006401883a11f720d5c02c95772f6204dc0a38043002e3e147ed804d2f421d0c3b4852d0666092c088806f1ef203642c492010c323764b0385e50d06045a018c043000e2c247ed802b0bbe179401580171f0a17bc68b80050466086401c97a10e961c443a1852d04020cd4063806f0df616ac34180231f721d8c1ab86c50a8e1cfa012c005002e0a5a00cc039041e1d149808005161200a47c9401187421bea004c23101950016aa4806d000a002477b82310072345400b91b705ca004412a824d2f3a45ec17683d300f201240d797468023) (q (ReplayFast.packedGroup 6 0x9541258329001e0a3c008842b0f620ec4026800b06d22acc1bc853e8017001412582550476443474a8f5b2136002c0ed401187d210aa007c15d000a217c14b826b02cd002e0028a828013004400c82e7001e08b4005801f0012008401280051342009c014402180120b6c00381fb114605c42848370803f0014173800f002200649fe802b018e00b42f1803c802f141c05a8033003e5102008c00500320b9c0078185045a002c16d802f0012005c74d908f0022001402b8036802f00840228017004d0086003802104b900be00282e7001e0614116800b005e3a6c847911b2226015c22c90e3006f001ca988f60805f0014173800f27fa0b9416d8019045a002c24582c9005e0eac01b80ff01860ff41b1817f19d211040f08473179100de02281bd002f010400b8046805f0b9c0078019045a002c00383a1037a436408780b080330b9c199800f801e006401b8025800a002c003822d008200bc015804f03860024012403da236434c3499112806f095400cc005001e08b44d0803d005200ac00c85e3006d00f6002800f05ca0b6c005848b059200f40408051222e3d8474d80d5005605cc4ec8a0d13f2179c4b84051807a003c066804f8056031c2f1802c807b001400782e5045a002c1488335009e446c01e8ff6809f00ac12585e3000a3d7c74c908d027e427a017d11b005e001488d845f1fed00ee2f1803a808f00142484041800a3454871908521c20e242a1805326761ffc126933d2b0a425a017c009005d00de0028f5f1d3254ec8464029800a00a2013c041004e005c00c402f88b2444a013c0051fea446422f90e0802f178c2d9400f800a0b94005800f002e0934003802700120124ba38440804f001400382db053222b47f64025800a178c2484017801e002c24b80cd05ca0b6c116848b0592005c1468009004a0ff4013402584ba122c026811101da009c1d0836907f2364c65987e6802f0014007800b04ba125c06682e505b608b424582c925a6005c68a802713160ffc01280299ec23a6c847953b21c500960028d1500320d9c3ce87bd0832105c012884c80330014746908521c218147aa401784ba08d400283a100de125c066848b053209ac00b8ff7065e446a00bc0050102018c00b80370bc60f3c7af8129210e54c200bc01300a21e4c3ba8823002e2bd419e85132932274a00bc005063e04a42f18568801f002c06682e505b608b414582910496095400780370052005c2f180188053001496983a1079e00a47b08ff708d6428432690ef004a00ba014c0050bc600a47af4037953a2c4461e8c3f2e162eda014c0051d32427c8438db0801f0014005825504960a4424b80cd05ca0b6c116848b0592003c01484eb09d20eac01383f709a6024c2aa80f51fd900a60058497019a0b6c24582c9279a009a00cc00500233fdc88d845f21c5003e00280cd0592004c028879310460a4496989a106520a2c037849705b6122c1d08047006e00a400783ff0022445c74d90ef01aa24ba008c005019a004c028879310461f5439292d3004e0ce4a4080fd083e0064008819f01aa009474c8e8f28020602023c0051ebe3d847a58f4f1ec63d347ab85e30406150c2f7858906ae0cf43a04037800a0334164801300a21e5c3c98047222e3a6c7fb908f08d6428432690ef2f4a035406e807f06ae064457680370de9011e066801300a21e4c411802709a60f7c02385e3067a269c11b4047800a2b1a014c005074203344d0806f092e122c164800f07fe00a47278f5f1ec23d2c7a78f631e9a3d5c7b5854304060d52014c00525a600a474d8ff708d6428432690ef01aa00be06e8a748053033400980510f26208c3ea8725004e0da4a4088c3083e0064008819f01aa00940c68bd8803305cc012805a801f082c002800f1ec23d8c3478f5c801f0b2400980510f26208c18b800f003200440a6401989be11a4b7b841516810046002833d0bc600940328cd513a5003e01c8058801700140078291051a002c88690ab219a443c008824d19b2426a008c005221a3a548858f5b045a1814845400b801e0a44017800b026e0b9c116828d019a00a4008824d0186047402380f70389004609b801100325ff49ac4019819a0062014c0cd001e002c09b82e7045a0a4414682c900520934061802f008e0ec41f68dd506a5011e061940d2a160662017c005067e114c86a402980de097411a801100525ff4249817f145a52646414029819a04dc01483b1009a04443ee835301d60c3c471808d18660c7c59d402984ba033470a80291bd2001444f863d1d3a4244302911a805300144d08f5f222e3a6401690f9006a03541dd4011800a0204000833f210622dc02081008017002c14880cd0052093406182e705ca00440174029819a002c14882c904ba08d403782e705ca00a41b1802f2ffa2002017c005116e2ab2005c00505220a34066802f049a030c005836307620fb40408dd501b5002e1d7884f00160ec2017c0cd05220b2412e8235045a01bc1728029000a00bc74d834f0d223a72017c005005a00bc7b0908f0676446a017c005005a03341b183b12ffa1354040402d800a445c1df9118805305cc56a94991541009600284cc801f0014007822d005a0094845800507ea0014886910b0bf60ec433490f4804b0094023800f005a02cc4a982e7066600a2016c2db0042) (ReplayFast.packedGroup 6 0xcc021822f02c24f4c3358003008a24dc03140338016008c092828f001208cc37d82550496095c0148225112a00ccb118138805b07f409b938f046622bc3668a2b1a2a08cc6a780208047002401184a502b900863358020805300ac3358078804700240fe8629001615dc0ab89a902465a7a004c06d04620022005c053007e002c01c8023005a0a54077802904fa188401b824d0092002c2bd8575005a02942e081c519b620540a781a30352457c35a949305de0f5c0954037805a002c2be80230072014c0528043009a0a54014827d0c4211446bd857b007e03fc2b0825d1b2600dc1d2889b106a0be201bcd7b006e0a52014c02d0016008c0298043052a00fc03b824d005202dc43b806a805301dc126802d0016008c0218029052901de016800b0afa008c01c80a5008601342bd8575052a097404a8d7723a1014e117800a809b01748d58024807f008c016829a8073002c2ba857b045e128c011802d052a002c021938f060200de82c8070805322b4038402580aa013401e829505361a4422c884100b2161c01b844708c6013a011c2550496002c02180a502c2014c07f8317005a15f42b0833306520cd41478023002615ec117806f0102122c1d2805700ee1ec443883d5057e145430781e30fc64ed4014809900ce00e4012809f086e0cb44da8183032d00961a082b911a612b43cb80250e120984a3d87f8807305cc01f803901c218240234081814a002c021802d0afa014c1258255004608bc2bd828f010201dc09787b110e2235c041839f00360f0c3db40838f620f42040c16100af000c02e80572a760112011c4a300a600b412a824b0016010c03881072842008c25a984480a723dc016800b0afa010c052951711ce08bc025807708a200c2025c003009a0174025885b00ad00b6118800b805a1284005402d814a0024016800b814a002a002c00500a501fe00283ce80fb00141c4407b800a020203cc0050d9d01d6002816e80e30014351406b800a1102034c00510bd019e00297d480cb00148434063800a1db202ec0052165016e00290be80b3001485e4057800a3d4202ac005216101460028f54809f001485c404d800a4302025c0052125011e0028f62808b00148404041800a420a01ec005218500ee0028ff4806f001485b4035800a3d62013c00521a900460028f52801f0014866400b80de00440058009046608640138035006e4ff414d80e7021e38140848c8d00760eac3d789df02fe0d8c0a2824303ea321c5fd831b001d00ee01b82330536381464680e725d24b8c08783a1019207ec1848993291e108a01bc0050e7600dc126829b04ee00ec1fe8145190628b41e780d5003d00ee3ee805509d2046a01bc73b00de323414d8277019a00140be83ab13fe08cc01b80db05b22c0416886e5079e04f40be8b010ba60124ba380b7002608641a0823f19b61f141e086f3015a183c06082df0ec61cdc362832d05e626d45824037800a00041a7833f0076434a01ac009001600d401b82330536043c08483af0856277c121824703f603c42e240378012002c1d8842b019a0014040800502de2bea01ac3b10016323401380090466004402580350172381405782930312264a01ac00b191a002400885c10535009e002800b0012000c01b803d049a3d440138005006a42fc8608521074242d436787e0807b32340038026806f00240058011006e093400180051ea20c3485f86cf01aa094a01bc233191a00dc70280b3015e0a4c0c4842a806f001464690b1000a10ac367817d019a2c02008c4a300120042005c335001500ce0028003217e43048498f510ba214840ed402f800a000c85f830d1ea2430c4c290b48017002c250802e806300143238296805f002c004877c805b1184215401f800a393c7af8f6100763d52007c17f028a234c5168c83043a1e3a005c333000a002c004823304320c5c1948255049601bc00780ff051e128c009801f0a761f1c13b83ab0f6216341ff802700520fdc9e6948107661fc42aa84c709d20b0c33381130cc200b40178b1318822a7c61e894b142e2fa4602806b079d00be46987950f1e1e3401781c9018212cc51d402f8eba0d0438282df180a201a016c00511e200644ad80d505a2066c2608a18805305fc2e6814519d203a451687eb17f5009e0028003217e430401d90b2803f128c009828f00de08cc10c8317074201343ee9747003e044403b86b50de603b43d883130daa009c1b4836f0a7e255c1ef83c3041600a401f8025032d00a600288f10072006430482d101aa132c88a402780264c340b28507081610441ed80bd028a05e4469878f0eba0b7c6414021800a000c85a8075216500660028e990c7e3a72007c00900160ca412a824b01460a5c135806f0466086424b8435001e0c4c15e827d2c22006419c86f30042215c358402180260c5c1d08369003e588c28e83cb02f600840b38709004a2c4c1db8be8804b234c3c7875d266a023c6484021800a004c18b88f1017e00e406784368033001414b8497086a3fb414b8497086a003c009806f04320c5c1d0801900620394010817911a61e3c3ae801f02ca229c20580bd0ea900860a2801f800a06ca00cc0050721003e00292d31342353c03b8003217e430484990c31ea20bd485c90b5040a162403f835b01be17b44b2400b8666001400489a102de))) (q (ReplayFast.packedGroup 5 0x240058007000a00349f48429131e005c39d400d80120a6c002c0010086000c004800b06660014214828f0f8e1414119822b0f7632aa002c2570002010c005802b001201e400580050002010c001800901a6022c00c8141001a00ea002c3290002010c004829700e608ca000c0090002004c00880010012002c335800503f606e41a68070800b002c008800500020334004866b018e0a546bd826b023a003c0138641182a2fbc5e78b208023002400089470dde188c51882b3000a05b489d40058002002c037800300120ca419980050022004e02e830d08a600f2008c28f0056174c008866b0f62022c03a95b5276a01c2008c0ff00260c5c01580cd018e1b844a394cb0fea183c596872d0f1e13449eb84c7131a2c1a002c00100120014160805c800b007c000800b00060024034813b15250006037800b0056174c06680c70682000c004801500360014000805d00aa46ac0088055007a0094349805901ce1374352401181fe122c01580c70dc2004c08e8425100235ec6ac97850a26185c34287f28003001400d801500060024005866b052a00040dc84a72ed60b3c073806a8003002c33580090006033451e85c10cd635ec08e834f00020044013863f0399006e004829b000b00540018009001609541258257000a2bf40254005801600ac12a8257000900560048873003e008c39380150ac215cc1178579003a006c014401d802a192c2bc822f0ae6008c00f80610dde01bc0fd801d016e218200ec6fd03f6002c06680c70056514c2cd84dd034a1dcc180825d10362fac0bf82350636070200dc009052a03bc13586ef001600ac06680c70dc201bc2e980032f8e17043ee801b004209742d4801d0bd209f4353846f102604743fa85950f022cb40209481054e25fa010c02102a9005600f80090006008c11986ef052a240c442855300e65f8c00a805f0f8e05d40fd856a8047007c03080ff001221cc377848b0006002c12a824b04ae0ccc14787c70fba05844428573045e192c3ac812107fa015c26983dd26660ffc0b5806500ce36c40238051088e00d200fc00910e6008a002cd15003e001403f80d51661008e00480308043189c34c84d92c225cdca1887d680075fe4010822f0016000c01180090436010c0858137019a50840638727005219ac170895103d660c408e851f00fa0d3c49b8040805301740278447007900860118003005a05440a980090466043409b800b024a126c7de80212d8608942b182b511290086004800b0cd600a402d980f06fa1494010402d8012008c0058233026e5084457802d1f7a19ac12c802e8007008c07f81370012002c18b8257051e) (q (ReplayFast.packedGroup 1 0xc002800700f60a6c03a8c15084a0c6c5f78ef327d1001e00580090002000c00280430056095412b8075144a022c05040058086196a001c0010006) (ReplayFast.packedGroup 0 0xb019a031c00480010086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36661 : (runProg 6 (evenMask 217) (s36661,get4 s36661 0) p36661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h42 h68 h84 h86 h88 h90 h104 h106 h112 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,Z7062,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4837 u72 72),(R Z7681 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1978 40),Z5686,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2961 u122 122),Z6610,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4048 u72 72),(R Z7176 u82 82),(R u1 Z201 1)⟩,⟨(R u90 Z1268 90),Z4989,Z7782,(R u90 Z1268 90)⟩,⟨(R Z2236 u111 111),(R Z5810 u38 38),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3177,(R Z6746 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z460,Z4450,(R Z7279 u82 82),Z460⟩,⟨Z1478,(R Z5135 u120 120),Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z6853 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4612 u38 38) u120 120),Z7457,(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R (R Z5472 u36 36) u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6254,Z2700,Z2700⟩,⟨Z3589,Z6961,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,Z7107,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R Z4863 u36 36) u72 72),Z7702,(R Z940 u20 20)⟩,⟨(R u42 Z2084 42),(R (R Z5723 u38 38) u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3045 127),(R Z6669 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z258,Z4100,(R Z7200 u82 82),Z258⟩,⟨Z1344,(R Z5011 u96 96),(R Z7807 u122 122),Z1344⟩,⟨(R u112 Z2285 112),Z5862,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3203,(R Z6774 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R Z7306 u122 122),(R u15 Z531 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5155 u36 36),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),(R Z6098 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R Z6877 u68 68) u122 122),Z3418,Z3418⟩⟩,⟨⟨Z697,Z4692,(R Z7487 u122 122),Z697⟩,⟨Z1846,(R Z5508 u87 87),Z1846,Z1846⟩,⟨(R u113 Z2743 113),Z6339,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z6989,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7127 u122 122),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R Z4903 u72 72),(R Z7729 u122 122),(R Z1048 u22 22)⟩,⟨(R u42 Z2141 42),(R Z5752 u96 96),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3087,Z6703,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R Z7236 u82 82),(R u15 Z308 15)⟩,⟨Z1389,(R Z5033 u120 120),Z7844,Z1389⟩,⟨(R Z2344 u111 111),(R Z5966 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3242 63),(R Z6812 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z579,(R Z4534 u96 96),Z7360,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5190 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6158,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,Z6896,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4741 u36 36) u72 72),(R Z7611 u122 122),(R u15 Z726 15)⟩,⟨Z1899,(R Z5612 u36 36),Z1899,Z1899⟩,⟨Z2796,Z6494,Z2796,Z2796⟩,⟨Z3692,(R Z7015 u122 122),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u72 72),Z7158,(R u65 Z127 65)⟩,⟨Z1142,(R (R Z4956 u36 36) u87 87),Z7757,Z1142⟩,⟨(R u42 Z2158 42),(R (R Z5780 u36 36) u120 120),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3124,(R Z6727 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z420 1),(R Z4338 u87 87),(R Z7254 u82 82),(R u1 Z420 1)⟩,⟨(R u84 Z1428 84),(R (R Z5093 u38 38) u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2399 u106 106),(R Z6015 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3266 63),(R Z6833 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z617 u68 68),(R Z4572 u36 36),Z7424,(R Z617 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5451 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6202 u82 82),Z2647,Z2647⟩,⟨Z3539,(R Z6915 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4765 u72 72) u120 120),Z7646,(R u79 Z749 79)⟩,⟨Z1956,(R (R Z5654 u38 38) u96 96),Z1956,Z1956⟩,⟨Z2870,Z6555,Z2870,Z2870⟩,⟨Z3735,(R Z7038 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3813,Z7070,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4844 u72 72),(R Z7686 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,Z5707,Z2019,Z2019⟩,⟨(R u42 Z2977 42),Z6619,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R Z7182 u82 82),(R u65 Z221 65)⟩,⟨Z1287,(R Z4993 u38 38),(R Z7786 u122 122),Z1287⟩,⟨(R Z2241 u111 111),Z5826,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3188,(R (R Z6752 u68 68) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z491 90),Z4466,(R Z7283 u82 82),(R u90 Z491 90)⟩,⟨Z1490,(R (R Z5139 u38 38) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6070,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z6858 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z682,(R Z4620 u38 38),Z7465,Z682⟩,⟨Z1798,(R (R Z5479 u38 38) u87 87),Z1798,Z1798⟩,⟨(R u49 Z2707 49),Z6278,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R Z6970 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7113,(R u65 Z29 65)⟩,⟨(R u84 Z953 84),(R (R Z4870 u38 38) u72 72),Z7710,(R u84 Z953 84)⟩,⟨Z2109,(R (R Z5729 u96 96) u120 120),Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z6675,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4116,(R Z7221 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1351,(R Z5016 u36 36),(R Z7814 u122 122),Z1351⟩,⟨Z2295,Z5883,Z2295,Z2295⟩,⟨(R Z3225 u122 122),(R Z6781 u68 68),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4511,Z7332,(R u79 Z545 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5162 u38 38) u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2546 49),Z6106,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R Z6881 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z708,Z4706,Z7584,Z708⟩,⟨(R (R Z1866 u68 68) u104 104),Z5592,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2753,Z6407,Z2753,Z2753⟩,⟨Z3645,Z6993,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u72 72),Z7132,(R u65 Z66 65)⟩,⟨(R Z1075 u87 87),(R Z4910 u96 96),Z7736,(R Z1075 u87 87)⟩,⟨(R u42 Z2145 42),(R (R (R Z5758 u36 36) u38 38) u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3096,(R Z6710 u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),(R Z4178 u120 120),(R Z7240 u82 82),(R u79 Z341 79)⟩,⟨Z1394,(R Z5044 u120 120),(R Z7848 u122 122),Z1394⟩,⟨(R u42 Z2354 42),(R Z5989 u68 68),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3249 127),(R (R Z6817 u68 68) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z585,(R Z4546 u96 96),Z7383,Z585⟩,⟨(R Z1627 u24 24),(R (R Z5433 u36 36) u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2609 49),Z6163,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,(R Z6900 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z732 15),(R Z4746 u72 72),Z7630,(R u15 Z732 15)⟩,⟨Z1906,(R Z5619 u38 38),Z1906,Z1906⟩,⟨(R Z2800 u120 120),Z6522,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3703,Z7025,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4010 u36 36) u72 72),(R Z7162 u122 122),(R Z139 u68 68)⟩,⟨(R Z1154 u24 24),(R Z4961 u87 87),Z7761,(R Z1154 u24 24)⟩,⟨Z2209,(R (R Z5787 u36 36) u120 120),Z2209,Z2209⟩,⟨(R u63 Z3139 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z429,(R Z4366 u87 87),(R Z7260 u82 82),Z429⟩,⟨(R u84 Z1440 84),(R Z5100 u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u112 Z2492 112),(R Z6023 u68 68),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3273 63),(R Z6837 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4584 u36 36),Z7434,(R u15 Z630 15)⟩,⟨Z1750,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1750,Z1750⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6214 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3553,Z6922,Z3553,Z3553⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4801 u72 72) u87 87),Z7650,(R (R u79 Z757 79) u111 111)⟩,⟨Z1960,(R Z5661 u96 96),Z1960,Z1960⟩,⟨(R Z2881 u24 24),Z6563,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3741,(R Z7043 u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7077,(R u1 Z16 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4853 u72 72) u96 96),Z7691,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5712 u36 36) u96 96),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3019 63),(R Z6627 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4080 u96 96),(R (R Z7187 u82 82) u122 122),(R u65 Z232 65)⟩,⟨(R u90 Z1326 90),Z5001,(R Z7793 u122 122),(R u90 Z1326 90)⟩,⟨Z2252,(R Z5835 u120 120),Z2252,Z2252⟩,⟨Z3195,(R (R Z6756 u68 68) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z507 u106 106),(R Z4474 u36 36),(R Z7287 u82 82),(R Z507 u106 106)⟩,⟨Z1496,(R (R Z5145 u96 96) u120 120),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6082,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R (R Z6862 u68 68) u122 122),Z3357,Z3357⟩⟩,⟨⟨Z689,Z4632,Z7476,Z689⟩,⟨Z1808,(R Z5494 u87 87),Z1808,Z1808⟩,⟨(R u49 Z2718 49),(R Z6291 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,Z6977,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z7117 u122 122),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4877 u72 72),Z7720,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2130 u106 106),(R (R Z5740 u96 96) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z6683,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4140,(R Z7227 u82 82),(R u86 Z283 86)⟩,⟨Z1364,(R Z5021 u38 38),Z7833,Z1364⟩,⟨Z2318,Z5943,Z2318,Z2318⟩,⟨(R Z3229 u122 122),(R Z6787 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4517 u38 38) u96 96),Z7349,(R u79 Z556 79)⟩,⟨(R u86 Z1535 86),Z5167,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2550 49),Z6130,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z6885,Z3454,Z3454⟩⟩,⟨⟨Z715,(R Z4726 u120 120),Z7592,Z715⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5599 u38 38) u96 96),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2775 u22 22),Z6430,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3661,Z6998,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z3963 u120 120),(R Z7136 u122 122),Z88⟩,⟨(R u86 Z1110 86),Z4915,(R Z7740 u122 122),(R u86 Z1110 86)⟩,⟨(R u42 Z2149 42),(R Z5763 u36 36),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3116,(R Z6715 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u40 Z357 40),(R Z4320 u87 87),(R Z7245 u82 82),(R u40 Z357 40)⟩,⟨Z1413,Z5050,Z1413,Z1413⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5995 u68 68),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3254 127),(R Z6823 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z595,(R Z4552 u96 96),Z7392,Z595⟩,⟨(R Z1631 u24 24),(R (R Z5440 u87 87) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6174 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R Z6905 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4753 u72 72) u87 87),Z7634,(R u15 Z737 15)⟩,⟨Z1913,Z5627,Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z6534,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3716,(R Z7030 u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4018 u72 72),(R Z7166 u122 122),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1257 u26 26),Z4979,(R Z7765 u122 122),(R Z1257 u26 26)⟩,⟨Z2214,(R Z5794 u38 38),Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R Z6737 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4428 u96 96),(R (R Z7264 u82 82) u122 122),(R u65 Z441 65)⟩,⟨Z1456,(R Z5118 u38 38),Z1456,Z1456⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6031,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3317,(R Z6843 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R Z4590 u38 38),Z7444,(R u79 Z645 79)⟩,⟨(R Z1759 u106 106),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2681,(R Z6222 u82 82),Z2681,Z2681⟩,⟨Z3561,Z6930,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4808 u72 72) u87 87),(R Z7659 u122 122),(R u15 Z761 15)⟩,⟨Z1970,(R Z5671 u36 36),Z1970,Z1970⟩,⟨(R u49 Z2927 49),Z6571,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3765,(R Z7048 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7096,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4858 u72 72) u96 96),Z7695,Z917⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R Z5717 u38 38) u96 96),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3030 63),Z6662,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4088 u38 38),(R Z7196 u82 82),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5006 u96 96),Z7803,(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u112 Z2274 112),Z5855,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3199,(R (R Z6761 u68 68) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),Z4482,(R (R Z7291 u82 82) u122 122),(R u15 Z518 15)⟩,⟨Z1503,(R Z5149 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6090,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z6872 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z693,Z4648,(R Z7482 u122 122),Z693⟩,⟨Z1813,(R (R Z5500 u87 87) u120 120),Z1813,Z1813⟩,⟨(R u113 Z2732 113),Z6314,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,Z6982,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7123,(R u1 Z38 1)⟩,⟨Z1038,(R Z4893 u72 72),Z7725,Z1038⟩,⟨(R u42 Z2137 42),(R Z5745 u96 96),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3075,Z6691,Z3075,Z3075⟩⟩,⟨⟨(R u86 Z293 86),(R Z4152 u36 36),(R Z7232 u82 82),(R u86 Z293 86)⟩,⟨Z1370,(R Z5027 u38 38),(R Z7839 u122 122),Z1370⟩,⟨Z2329,(R Z5958 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R (R Z6792 u68 68) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,(R Z4522 u96 96),Z7356,Z567⟩,⟨Z1553,(R Z5180 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6147,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,Z6891,Z3462,Z3462⟩⟩,⟨⟨Z720,(R (R Z4736 u72 72) u87 87),(R Z7596 u122 122),Z720⟩,⟨(R Z1893 u38 38),(R Z5606 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6454,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3670,Z7006,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u72 72),Z7146,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4920,(R Z7747 u122 122),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2153 42),(R Z5774 u36 36),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3120 u122 122),(R Z6721 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z406,(R (R Z4328 u87 87) u96 96),(R Z7249 u82 82),Z406⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5089 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2383,(R Z6007 u68 68),Z2383,Z2383⟩,⟨(R u127 Z3261 127),(R Z6827 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4558 u36 36),(R Z7397 u122 122),(R Z613 u68 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5444 u36 36) u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6194 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R Z6911 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4758 u36 36) u72 72),Z7639,(R u79 Z744 79)⟩,⟨Z1920,(R Z5650 u120 120),Z1920,Z1920⟩,⟨(R u127 Z2849 127),Z6546,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3724,Z7034,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4040 u72 72) u120 120),Z7170,Z194⟩,⟨(R u90 Z1262 90),Z4983,Z7770,(R u90 Z1262 90)⟩,⟨Z2223,(R Z5805 u38 38),Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R Z6742 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4436 u38 38),(R Z7269 u82 82),(R u65 Z450 65)⟩,⟨Z1468,Z5126,Z1468,Z1468⟩,⟨(R u49 Z2510 49),Z6042,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R (R Z6847 u68 68) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z656 79),(R Z4602 u38 38),Z7450,(R u79 Z656 79)⟩,⟨(R Z1763 u106 106),(R (R Z5467 u36 36) u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u84 Z2688 84),(R (R Z6230 u82 82) u122 122),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3578,Z6943,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4828 u36 36) u72 72),(R Z7677 u122 122),(R u79 Z785 79)⟩,⟨(R Z1974 u104 104),(R (R Z5677 u38 38) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2953 113),Z6594,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3774,(R (R Z7052 u82 82) u122 122),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,Z7063,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4838 u72 72) u96 96),Z7683,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1980 40),Z5697,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2966,Z6611,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z211 1),Z4052,(R Z7177 u82 82),(R u1 Z211 1)⟩,⟨(R u90 Z1271 90),Z4990,Z7783,(R u90 Z1271 90)⟩,⟨(R Z2237 u111 111),(R (R Z5814 u38 38) u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3182,(R (R Z6747 u68 68) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u42 Z472 42),(R Z4458 u120 120),(R Z7280 u82 82),(R u42 Z472 42)⟩,⟨Z1479,Z5136,Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6063,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z6854 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z669,(R Z4614 u38 38),Z7459,Z669⟩,⟨(R Z1789 u36 36),(R (R Z5473 u38 38) u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),Z6258,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,Z6962,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,Z7108,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4865 u36 36) u72 72) u120 120),Z7703,(R Z941 u20 20)⟩,⟨(R u42 Z2087 42),(R (R Z5724 u38 38) u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3049 127),(R Z6670 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4102,(R (R Z7201 u82 82) u122 122),(R Z268 u22 22)⟩,⟨Z1345,(R (R Z5012 u36 36) u38 38),Z7810,Z1345⟩,⟨(R u112 Z2286 112),(R Z5866 u120 120),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,(R Z6776 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z539 79),(R Z4502 u120 120),Z7321,(R u79 Z539 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5156 u36 36),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z6099 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z6878 u68 68),Z3432,Z3432⟩⟩,⟨⟨Z702,(R Z4698 u120 120),(R Z7488 u122 122),Z702⟩,⟨Z1847,(R Z5587 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2744 113),Z6342,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,Z6990,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7128,(R u1 Z43 1)⟩,⟨(R u86 Z1057 86),(R Z4906 u87 87),Z7730,(R u86 Z1057 86)⟩,⟨(R u42 Z2142 42),(R (R Z5753 u36 36) u38 38),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3091,(R Z6705 u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z309 15),Z4168,(R (R Z7237 u82 82) u122 122),(R u15 Z309 15)⟩,⟨Z1390,Z5034,(R Z7845 u122 122),Z1390⟩,⟨(R Z2345 u111 111),(R Z5970 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3244 63),(R Z6814 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z580,(R Z4536 u96 96),(R Z7361 u122 122),Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5191 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6159,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,Z6897,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4742 u38 38) u72 72),Z7625,(R u15 Z728 15)⟩,⟨Z1900,(R (R Z5614 u36 36) u120 120),Z1900,Z1900⟩,⟨(R u86 Z2797 86),Z6495,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3694,Z7022,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4002 u72 72),Z7159,(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R (R Z4957 u38 38) u87 87),(R Z7758 u122 122),(R Z1150 u24 24)⟩,⟨(R u42 Z2159 42),(R Z5781 u36 36),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3127 63),(R Z6728 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4340 u87 87),(R Z7255 u82 82),(R u1 Z423 1)⟩,⟨(R u84 Z1429 84),(R Z5094 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6018 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6834 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,(R (R Z4580 u36 36) u120 120),Z7428,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5452 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R Z6203 u82 82),Z2658,Z2658⟩,⟨Z3540,(R (R Z6916 u82 82) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u72 72),Z7647,(R u79 Z751 79)⟩,⟨Z1957,(R Z5655 u96 96),Z1957,Z1957⟩,⟨(R u40 Z2871 40),Z6558,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3737,(R Z7040 u82 82),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,Z7071,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4848 u72 72),(R Z7687 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R (R Z5708 u36 36) u38 38) u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u42 Z2979 42),Z6622,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4074,(R Z7183 u82 82),(R u65 Z225 65)⟩,⟨(R u90 Z1315 90),Z4994,(R Z7790 u122 122),(R u90 Z1315 90)⟩,⟨Z2242,Z5827,Z2242,Z2242⟩,⟨Z3190,(R (R Z6753 u68 68) u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u90 Z497 90),Z4468,(R Z7284 u82 82),(R u90 Z497 90)⟩,⟨Z1491,(R Z5140 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6071,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z6859 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z683,Z4626,Z7466,Z683⟩,⟨Z1799,(R (R Z5480 u38 38) u87 87),Z1799,Z1799⟩,⟨(R u49 Z2712 49),Z6282,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3602,Z6971,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7114,(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R (R Z4871 u38 38) u72 72),(R Z7711 u122 122),(R Z969 u87 87)⟩,⟨Z2121,(R Z5730 u96 96),Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z6678,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4120,(R Z7222 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1355,(R (R Z5018 u36 36) u120 120),Z7815,Z1355⟩,⟨Z2300,Z5915,Z2300,Z2300⟩,⟨(R Z3226 u122 122),(R Z6782 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4512,Z7338,(R u79 Z550 79)⟩,⟨(R u90 Z1532 90),(R Z5163 u38 38),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z6110,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3446,(R (R Z6882 u68 68) u122 122),Z3446,Z3446⟩⟩,⟨⟨Z710,Z4708,Z7585,Z710⟩,⟨(R (R Z1867 u68 68) u104 104),Z5596,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2755,Z6410,Z2755,Z2755⟩,⟨Z3647,Z6995,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,Z7133,(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4911 u36 36),Z7737,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2146 42),(R (R Z5759 u36 36) u38 38),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3105,(R Z6711 u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z344 79),Z4184,(R Z7242 u82 82),(R u79 Z344 79)⟩,⟨Z1400,Z5045,Z7849,Z1400⟩,⟨(R u42 Z2355 42),(R Z5990 u68 68),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3250 127),(R Z6818 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z587,(R Z4547 u96 96),(R Z7387 u122 122),Z587⟩,⟨(R Z1628 u24 24),(R (R Z5434 u38 38) u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6166 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R Z6901 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4748 u72 72) u120 120),(R Z7631 u122 122),(R u15 Z733 15)⟩,⟨Z1907,(R Z5623 u38 38),Z1907,Z1907⟩,⟨Z2806,Z6523,Z2806,Z2806⟩,⟨Z3708,(R Z7026 u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4012 u36 36) u72 72),Z7163,Z146⟩,⟨Z1235,(R (R Z4963 u87 87) u120 120),(R Z7762 u122 122),Z1235⟩,⟨Z2210,(R Z5788 u36 36),Z2210,Z2210⟩,⟨(R u63 Z3140 63),(R Z6732 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4368 u87 87),(R Z7261 u82 82),(R u65 Z434 65)⟩,⟨Z1447,(R Z5101 u87 87),Z1447,Z1447⟩,⟨(R u112 Z2493 112),(R (R Z6026 u68 68) u122 122),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3291 127),(R (R Z6838 u68 68) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4586 u36 36),Z7436,(R u15 Z632 15)⟩,⟨Z1751,(R (R Z5456 u87 87) u96 96),Z1751,Z1751⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6215 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3555,Z6923,Z3555,Z3555⟩⟩,⟨⟨Z758,(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7651 u122 122),Z758⟩,⟨Z1967,(R (R Z5663 u36 36) u38 38),Z1967,Z1967⟩,⟨Z2912,(R Z6566 u122 122),Z2912,Z2912⟩,⟨Z3746,(R Z7044 u82 82),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7078,(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4854 u72 72) u96 96),Z7692,(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2029 u111 111),(R (R (R Z5714 u36 36) u96 96) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3023 63),Z6654,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4082 u36 36),(R Z7190 u82 82),(R u65 Z233 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5002 u36 36) u96 96),Z7794,(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u42 Z2258 42),(R Z5836 u120 120),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3196,(R (R Z6758 u68 68) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4476 u36 36),(R Z7288 u82 82),Z512⟩,⟨Z1497,(R Z5146 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6083,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R Z6869 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4638 u120 120),Z7477,Z690⟩,⟨Z1809,(R (R Z5496 u87 87) u120 120),Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6298,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,Z6979,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7118,Z35⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4881 u72 72),(R Z7722 u122 122),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2131 u106 106),(R Z5741 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R Z6686 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u86 Z290 86),Z4142,(R Z7228 u82 82),(R u86 Z290 86)⟩,⟨Z1366,(R Z5023 u38 38),(R Z7836 u122 122),Z1366⟩,⟨Z2319,Z5947,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R Z6788 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4518 u38 38) u96 96),Z7350,(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5169 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2551 49),Z6131,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z6886,Z3456,Z3456⟩⟩,⟨⟨Z717,(R Z4728 u120 120),Z7593,Z717⟩,⟨Z1871,(R Z5600 u96 96),Z1871,Z1871⟩,⟨(R (R Z2776 u22 22) u38 38),Z6438,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,Z6999,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3974 u72 72),Z7139,(R u1 Z89 1)⟩,⟨(R u86 Z1112 86),Z4916,Z7742,(R u86 Z1112 86)⟩,⟨(R u42 Z2150 42),(R (R Z5765 u36 36) u120 120),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3117,(R Z6718 u68 68),Z3117,Z3117⟩⟩,⟨⟨Z364,(R Z4322 u87 87),(R Z7246 u82 82),Z364⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5054 u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u112 Z2376 112),(R Z5998 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u127 Z3256 127),(R Z6824 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z604,(R (R Z4553 u36 36) u38 38),Z7393,Z604⟩,⟨Z1659,(R Z5441 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R Z6182 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R Z6906 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4755 u72 72),Z7635,(R u15 Z741 15)⟩,⟨Z1917,Z5630,Z1917,Z1917⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3718,Z7031,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4026 u72 72),Z7167,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1259 u26 26),(R Z4980 u96 96),Z7766,(R Z1259 u26 26)⟩,⟨Z2217,(R Z5795 u38 38),Z2217,Z2217⟩,⟨(R u127 Z3154 127),(R Z6738 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4430 u36 36),(R Z7266 u82 82),(R u65 Z446 65)⟩,⟨Z1457,Z5119,Z1457,Z1457⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6034 u82 82),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3318,(R Z6844 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),(R Z4592 u38 38),Z7445,(R u79 Z646 79)⟩,⟨(R Z1760 u106 106),(R (R Z5462 u87 87) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u84 Z2682 84),(R Z6223 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3572,(R Z6931 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7662,(R u15 Z763 15)⟩,⟨(R Z1971 u104 104),(R Z5672 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2930 49),Z6579,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3767,(R Z7049 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,Z7104,(R u65 Z22 65)⟩,⟨Z934,(R (R (R Z4859 u36 36) u38 38) u72 72),(R Z7696 u122 122),Z934⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5719 u38 38) u96 96),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3031 63),Z6663,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z244,Z4090,(R Z7197 u82 82),Z244⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5007 u96 96),Z7804,(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u112 Z2275 112),Z5856,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3200,(R (R Z6762 u68 68) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),Z4484,(R (R Z7292 u82 82) u122 122),(R u15 Z519 15)⟩,⟨Z1504,(R Z5151 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6091,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R (R Z6873 u68 68) u122 122),Z3380,Z3380⟩⟩,⟨⟨Z694,Z4676,Z7483,Z694⟩,⟨Z1814,(R Z5501 u87 87),Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z6318,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,Z6986,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7124,(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),(R Z4896 u72 72),(R Z7726 u122 122),(R Z1044 u22 22)⟩,⟨(R u42 Z2138 42),(R Z5746 u96 96),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3082,Z6695,Z3082,Z3082⟩⟩,⟨⟨(R Z295 u72 72),(R Z4154 u38 38),(R Z7233 u82 82),(R Z295 u72 72)⟩,⟨Z1381,(R Z5028 u38 38),Z7840,Z1381⟩,⟨Z2330,(R Z5959 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R Z6807 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z568,(R Z4524 u96 96),Z7357,Z568⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5181,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6150,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3463,Z6892,Z3463,Z3463⟩⟩,⟨⟨Z721,(R Z4738 u72 72),Z7603,Z721⟩,⟨(R Z1894 u38 38),(R Z5607 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2787,Z6474,Z2787,Z2787⟩,⟨Z3689,Z7007,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3990 u72 72) u87 87),Z7147,(R u1 Z102 1)⟩,⟨(R u86 Z1122 86),(R Z4953 u87 87),Z7754,(R u86 Z1122 86)⟩,⟨(R u42 Z2154 42),(R (R Z5776 u36 36) u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3121 u122 122),(R Z6722 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4332 u36 36) u87 87),(R Z7251 u82 82),(R u1 Z408 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5090 u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u112 Z2388 112),(R Z6010 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6828 u68 68) u122 122),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z614,(R Z4560 u36 36),Z7412,Z614⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5445 u38 38) u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6195 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R Z6912 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4759 u38 38) u72 72),Z7640,(R u79 Z745 79)⟩,⟨Z1922,(R Z5651 u120 120),Z1922,Z1922⟩,⟨(R (R Z2855 u87 87) u120 120),Z6547,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3729,(R Z7035 u122 122),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4042 u72 72),(R Z7171 u122 122),(R u1 Z195 1)⟩,⟨(R u90 Z1264 90),Z4985,Z7772,(R u90 Z1264 90)⟩,⟨Z2224,(R Z5806 u38 38),Z2224,Z2224⟩,⟨(R u127 Z3165 127),(R Z6743 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4438,(R Z7270 u82 82),(R u65 Z452 65)⟩,⟨Z1470,(R Z5128 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6043,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3322,(R Z6850 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z657 79),(R Z4604 u38 38),Z7451,(R u79 Z657 79)⟩,⟨Z1765,(R (R Z5468 u36 36) u87 87),Z1765,Z1765⟩,⟨(R u84 Z2689 84),(R (R Z6231 u82 82) u122 122),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3579,Z6944,Z3579,Z3579⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4829 u38 38) u72 72),Z7678,(R u112 (R u79 Z788 79) 112)⟩,⟨Z1975,(R Z5678 u38 38),Z1975,Z1975⟩,⟨(R u113 Z2955 113),Z6595,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3793,Z7056,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,Z7066,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4839 u36 36) u72 72),(R Z7684 u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,Z5700,Z2015,Z2015⟩,⟨(R u42 Z2968 42),Z6615,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4062 u87 87),(R Z7178 u82 82),(R u1 Z212 1)⟩,⟨Z1277,(R Z4991 u96 96),Z7784,Z1277⟩,⟨(R Z2238 u111 111),(R (R Z5815 u38 38) u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3184,(R (R Z6748 u68 68) u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z480 u26 26),Z4462,(R Z7281 u82 82),(R Z480 u26 26)⟩,⟨Z1480,Z5137,Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z6066,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z6855 u68 68) u122 122),Z3327,Z3327⟩⟩,⟨⟨Z671,(R Z4616 u38 38),(R Z7460 u122 122),Z671⟩,⟨Z1796,(R (R Z5475 u38 38) u87 87),Z1796,Z1796⟩,⟨(R u49 Z2705 49),Z6262,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3594,Z6968,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z7109,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),(R (R Z4866 u36 36) u72 72),Z7708,(R u84 Z951 84)⟩,⟨(R u42 Z2090 42),(R Z5726 u96 96),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3050 127),(R Z6671 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4104,(R Z7216 u82 82),(R Z269 u38 38)⟩,⟨Z1349,(R Z5013 u36 36),(R Z7811 u122 122),Z1349⟩,⟨(R u112 Z2287 112),Z5868,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3217,(R Z6777 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z543 79),Z4506,Z7322,(R u79 Z543 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5157 u38 38),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),(R Z6102 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z6879 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z704,Z4702,(R Z7577 u122 122),Z704⟩,⟨Z1852,(R Z5588 u36 36),Z1852,Z1852⟩,⟨(R u113 Z2745 113),Z6343,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z6991 u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7129,(R u1 Z44 1)⟩,⟨(R u86 Z1058 86),Z4908,(R Z7731 u122 122),(R u86 Z1058 86)⟩,⟨(R u42 Z2143 42),(R (R Z5755 u36 36) u38 38),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3092,(R Z6706 u122 122),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z314 15),Z4170,(R Z7238 u82 82),(R u15 Z314 15)⟩,⟨Z1392,Z5035,Z7846,Z1392⟩,⟨(R Z2347 u111 111),(R Z5978 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3247 63),(R Z6815 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z581,(R (R Z4542 u96 96) u120 120),Z7365,Z581⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5192,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),Z6161,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,Z6898,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),(R Z4743 u72 72),(R Z7626 u122 122),(R u15 Z730 15)⟩,⟨Z1901,(R Z5615 u36 36),Z1901,Z1901⟩,⟨(R u86 Z2798 86),Z6514,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3696,Z7023,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4006 u72 72) u96 96),Z7160,(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R Z4958 u87 87),Z7759,(R Z1151 u24 24)⟩,⟨(R u42 Z2162 42),(R Z5782 u36 36),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u63 Z3128 63),(R Z6729 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4350 u87 87),(R (R Z7256 u82 82) u122 122),(R u1 Z424 1)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5096 u87 87),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6019 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6835 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4582 u36 36),Z7429,(R u15 Z621 15)⟩,⟨Z1712,(R Z5453 u87 87),Z1712,Z1712⟩,⟨(R Z2668 u36 36),(R Z6210 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3542,Z6919,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z752 79),(R Z4767 u72 72),Z7648,(R u79 Z752 79)⟩,⟨Z1958,(R Z5658 u96 96),Z1958,Z1958⟩,⟨(R u40 Z2873 40),Z6559,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3738,(R Z7041 u82 82),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3816,Z7074,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4849 u36 36) u72 72) u96 96),Z7688,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5709 u36 36) u96 96),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2987 u26 26),Z6623,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4076,(R Z7185 u82 82),(R u65 Z226 65)⟩,⟨(R u90 Z1317 90),(R Z4999 u120 120),Z7791,(R u90 Z1317 90)⟩,⟨(R u42 Z2245 42),Z5830,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3192,(R (R Z6754 u68 68) u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u90 Z499 90),(R Z4470 u96 96),(R Z7285 u82 82),(R u90 Z499 90)⟩,⟨Z1494,(R Z5142 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6078,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,(R Z6860 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z685,Z4628,Z7474,Z685⟩,⟨Z1800,(R Z5486 u87 87),Z1800,Z1800⟩,⟨(R u49 Z2713 49),Z6286,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3613,Z6972,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7115,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4874 u38 38) u72 72),Z7718,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2122,(R Z5731 u96 96),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z6679,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4130 u87 87),(R Z7225 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1356,(R Z5019 u36 36),(R Z7816 u122 122),Z1356⟩,⟨Z2301,Z5931,Z2301,Z2301⟩,⟨Z3227,(R Z6783 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4514 u36 36) u96 96),Z7343,(R u79 Z551 79)⟩,⟨(R u90 Z1533 90),(R Z5164 u38 38),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),Z6126,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R (R Z6883 u68 68) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z712,(R Z4722 u120 120),Z7586,Z712⟩,⟨(R Z1868 u68 68),Z5597,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2764,Z6414,Z2764,Z2764⟩,⟨Z3649,Z6996,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3931 u96 96),Z7134,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4912 u38 38),Z7738,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2147 42),(R (R Z5760 u36 36) u38 38),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3107,(R Z6713 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4186,(R Z7243 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1401,Z5046,(R Z7850 u122 122),Z1401⟩,⟨Z2358,(R Z5991 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z6819 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z588,(R Z4548 u96 96),Z7390,Z588⟩,⟨Z1629,(R Z5437 u87 87),Z1629,Z1629⟩,⟨(R u113 Z2621 113),(R Z6167 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R Z6902 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z734 15),(R Z4749 u72 72),(R Z7632 u122 122),(R u15 Z734 15)⟩,⟨Z1911,(R Z5624 u38 38),Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z6526,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3710,Z7028,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4014 u38 38) u72 72),Z7164,Z152⟩,⟨Z1247,(R Z4964 u87 87),Z7763,Z1247⟩,⟨Z2211,(R Z5790 u38 38),Z2211,Z2211⟩,⟨(R u127 Z3151 127),(R Z6733 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4422,(R Z7262 u82 82),(R u65 Z437 65)⟩,⟨Z1452,(R Z5116 u96 96),Z1452,Z1452⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z6027 u68 68) u122 122),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6839 u68 68),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4587 u36 36),Z7440,(R u15 Z634 15)⟩,⟨Z1754,(R (R Z5458 u87 87) u96 96),Z1754,Z1754⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6218 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3557,Z6926,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4803 u36 36) u72 72) u87 87),Z7655,(R u15 Z759 15)⟩,⟨Z1968,(R (R Z5669 u36 36) u120 120),Z1968,Z1968⟩,⟨(R u49 Z2920 49),(R Z6567 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,(R Z7045 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7080,(R u65 Z19 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4856 u72 72) u96 96) u120 120),Z7693,(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z2040 40),(R (R Z5715 u36 36) u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3024 63),Z6655,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4084 u36 36),(R Z7191 u82 82),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R Z5003 u38 38) u96 96),(R Z7795 u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R (R Z2267 u36 36) u48 48),Z5837,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3197,(R (R Z6759 u68 68) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z513 15),(R Z4478 u38 38),(R (R Z7289 u82 82) u122 122),(R u15 Z513 15)⟩,⟨Z1499,(R Z5147 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6087,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R Z6870 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z691,Z4642,(R Z7478 u122 122),Z691⟩,⟨Z1811,(R Z5497 u87 87),Z1811,Z1811⟩,⟨(R u113 Z2727 113),Z6310,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,Z6980,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7119,(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4891 u72 72) u120 120),Z7723,Z1023⟩,⟨(R Z2133 u106 106),(R Z5742 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,(R Z6687 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z291,(R Z4146 u96 96),(R Z7229 u82 82),Z291⟩,⟨Z1367,(R Z5024 u38 38),Z7837,Z1367⟩,⟨Z2326,(R Z5954 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R Z6790 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z562,(R (R Z4519 u38 38) u96 96),Z7351,Z562⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5170,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2568 113),Z6139,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩,⟨⟨Z718,Z4732,Z7594,Z718⟩,⟨Z1886,(R Z5603 u96 96),Z1886,Z1886⟩,⟨(R (R Z2777 u22 22) u38 38),Z6442,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,(R Z7000 u122 122),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3978 u72 72),Z7143,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4918 u120 120),Z7743,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2151 42),(R Z5766 u36 36),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3118 u122 122),(R Z6719 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4324 u87 87),(R (R Z7247 u82 82) u122 122),(R u40 Z366 40)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5055 u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u112 Z2377 112),(R Z5999 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3257 127),(R Z6825 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z607,(R (R Z4554 u36 36) u38 38),Z7395,Z607⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5442 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6186 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z6907 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z742 79),(R Z4756 u72 72),Z7637,(R u79 Z742 79)⟩,⟨Z1918,(R Z5640 u120 120),Z1918,Z1918⟩,⟨(R u63 Z2826 63),Z6538,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,Z7032,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4030 u72 72),Z7168,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1260 u26 26),(R Z4981 u36 36),(R Z7767 u122 122),(R Z1260 u26 26)⟩,⟨Z2218,(R Z5802 u38 38),Z2218,Z2218⟩,⟨(R u127 Z3162 127),(R Z6739 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4432 u36 36),(R Z7267 u82 82),(R u65 Z447 65)⟩,⟨Z1464,Z5121,Z1464,Z1464⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6035 u82 82),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3319,(R Z6845 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),(R Z4598 u38 38),Z7448,(R u79 Z647 79)⟩,⟨Z1761,(R (R Z5463 u87 87) u96 96),Z1761,Z1761⟩,⟨(R u84 Z2683 84),(R Z6226 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3575,Z6934,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4811 u72 72) u87 87),Z7673,(R u15 Z764 15)⟩,⟨(R Z1972 u104 104),(R Z5674 u38 38),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2932 49),Z6587,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3769,(R Z7050 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,Z7105,(R u65 Z23 65)⟩,⟨Z935,(R (R Z4860 u36 36) u72 72),Z7697,Z935⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z5720 u38 38) u96 96),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3035 63),Z6666,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z247,Z4092,(R Z7198 u82 82),Z247⟩,⟨Z1341,(R (R Z5009 u96 96) u120 120),Z7805,Z1341⟩,⟨Z2276,(R Z5860 u120 120),Z2276,Z2276⟩,⟨Z3201,(R (R (R Z6763 u68 68) u82 82) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z524 15),Z4490,Z7297,(R u15 Z524 15)⟩,⟨Z1510,(R Z5152 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6094,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3403,(R Z6875 u68 68),Z3403,Z3403⟩⟩,⟨⟨Z695,(R Z4682 u120 120),(R Z7485 u122 122),Z695⟩,⟨Z1815,(R (R Z5506 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z6330,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,Z6987,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7125,(R u1 Z40 1)⟩,⟨(R Z1045 u22 22),(R Z4897 u72 72),Z7727,(R Z1045 u22 22)⟩,⟨(R u42 Z2139 42),(R (R Z5750 u96 96) u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3085,(R Z6699 u122 122),Z3085,Z3085⟩⟩,⟨⟨Z300,(R Z4156 u38 38),(R Z7234 u82 82),Z300⟩,⟨Z1382,Z5030,(R Z7841 u122 122),Z1382⟩,⟨(R Z2342 u111 111),(R (R Z5962 u68 68) u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3239 63),(R Z6808 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z573,(R Z4530 u96 96),Z7358,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5182,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6151,Z2594,Z2594⟩,⟨Z3464,Z6893,Z3464,Z3464⟩⟩,⟨⟨Z722,(R Z4739 u72 72),(R Z7604 u122 122),Z722⟩,⟨(R Z1896 u38 38),(R (R Z5608 u36 36) u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2788 86),Z6482,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3690,(R Z7008 u122 122),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3992 u72 72) u87 87),Z7150,(R u1 Z104 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4954 u87 87),Z7755,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2155 42),(R Z5777 u36 36),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3122,(R Z6725 u68 68),Z3122,Z3122⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4334 u38 38) u87 87),(R Z7252 u82 82),(R u1 Z414 1)⟩,⟨(R u90 Z1423 90),(R (R Z5091 u87 87) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u112 Z2389 112),(R Z6011 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3264,(R Z6829 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R Z615 u68 68),(R Z4568 u36 36),Z7421,(R Z615 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5448 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6198 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z6913 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),(R Z4762 u72 72),Z7641,(R u79 Z747 79)⟩,⟨Z1923,Z5652,Z1923,Z1923⟩,⟨Z2860,Z6550,Z2860,Z2860⟩,⟨Z3732,(R Z7036 u122 122),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4044 u72 72),(R Z7172 u122 122),(R u1 Z199 1)⟩,⟨(R u90 Z1265 90),Z4986,Z7774,(R u90 Z1265 90)⟩,⟨Z2229,(R (R Z5808 u38 38) u120 120),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z6744 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,Z4440,(R (R Z7271 u82 82) u122 122),Z455⟩,⟨Z1471,(R Z5129 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6050,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z6851 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4610 u38 38) u120 120),(R Z7452 u122 122),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5470 u36 36) u87 87) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2693 84),Z6234,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3582,(R Z6945 u122 122),Z3582,Z3582⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4832 u72 72),Z7679,(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1976 u104 104),(R Z5679 u38 38),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6598 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,Z7057,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3811,(R Z7067 u122 122),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4840 u38 38) u72 72),Z7685,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,(R Z5706 u120 120),Z2016,Z2016⟩,⟨(R u42 Z2971 42),Z6618,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u1 Z213 1),Z4070,(R Z7179 u82 82),(R u1 Z213 1)⟩,⟨Z1280,(R Z4992 u36 36),Z7785,Z1280⟩,⟨(R Z2240 u111 111),(R Z5816 u38 38),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3186,(R (R Z6751 u68 68) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u90 Z488 90),Z4464,(R (R Z7282 u82 82) u122 122),(R u90 Z488 90)⟩,⟨Z1482,(R (R Z5138 u36 36) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z6067,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z6857 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z676,(R Z4618 u38 38),Z7462,Z676⟩,⟨Z1797,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1797,Z1797⟩,⟨(R u49 Z2706 49),Z6274,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,Z6969,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7110,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R (R Z4867 u36 36) u72 72),Z7709,(R u84 Z952 84)⟩,⟨Z2102,(R Z5727 u96 96),Z2102,Z2102⟩,⟨(R u127 Z3051 127),Z6674,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4110 u120 120),(R Z7217 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1350,(R Z5015 u36 36),Z7812,Z1350⟩,⟨(R Z2292 u106 106),(R Z5872 u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3224 u122 122),(R (R Z6778 u68 68) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z544 79),Z4510,(R Z7331 u122 122),(R u79 Z544 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5159 u38 38),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),(R Z6103 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R (R Z6880 u68 68) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z706,Z4704,Z7582,Z706⟩,⟨Z1858,(R Z5589 u38 38),Z1858,Z1858⟩,⟨Z2750,(R Z6346 u122 122),Z2750,Z2750⟩,⟨Z3644,Z6992,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z7131,(R u1 Z45 1)⟩,⟨(R u86 Z1059 86),Z4909,(R Z7732 u122 122),(R u86 Z1059 86)⟩,⟨(R u42 Z2144 42),(R (R Z5756 u36 36) u38 38),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3094,(R Z6707 u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),Z4172,(R Z7239 u82 82),(R u15 Z320 15)⟩,⟨Z1393,Z5042,(R Z7847 u122 122),Z1393⟩,⟨Z2348,(R Z5986 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z6816 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z582,(R (R Z4544 u96 96) u120 120),Z7368,Z582⟩,⟨Z1619,(R (R Z5432 u87 87) u96 96),Z1619,Z1619⟩,⟨(R u49 Z2608 49),Z6162,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3491,Z6899,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),(R Z4745 u72 72),Z7627,(R u15 Z731 15)⟩,⟨Z1905,(R Z5616 u36 36),Z1905,Z1905⟩,⟨(R u86 Z2799 86),Z6519,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3697,Z7024,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4008 u72 72) u96 96),Z7161,(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z4960 u87 87),Z7760,(R Z1153 u24 24)⟩,⟨Z2189,(R (R Z5786 u36 36) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3137 63),(R (R Z6730 u68 68) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4358 u87 87) u120 120),(R Z7259 u82 82),(R u1 Z426 1)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5099 u87 87) u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6022 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6836 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4583 u36 36),(R Z7433 u122 122),(R u15 Z622 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5454 u36 36) u87 87) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2669 u20 20),(R Z6211 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,Z6921,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4800 u72 72) u87 87),Z7649,(R u79 Z754 79)⟩,⟨Z1959,(R (R Z5660 u96 96) u120 120),Z1959,Z1959⟩,⟨(R u40 Z2876 40),Z6562,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3739,(R Z7042 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,Z7076,(R u1 Z12 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z4850 u38 38) u72 72) u96 96),Z7689,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5711 u36 36) u96 96),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3018,(R Z6626 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R Z4078 u96 96),(R Z7186 u82 82),(R u65 Z227 65)⟩,⟨(R u90 Z1320 90),Z5000,Z7792,(R u90 Z1320 90)⟩,⟨(R u42 Z2246 42),Z5831,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3194,(R (R Z6755 u68 68) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z502 90),(R Z4472 u96 96),(R (R Z7286 u82 82) u122 122),(R u90 Z502 90)⟩,⟨Z1495,(R Z5143 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6079,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,(R Z6861 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z688,Z4630,Z7475,Z688⟩,⟨Z1801,(R Z5487 u87 87),Z1801,Z1801⟩,⟨(R u49 Z2717 49),(R Z6290 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3614,Z6976,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7116,(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4875 u38 38) u72 72),Z7719,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2125,(R Z5738 u96 96),Z2125,Z2125⟩,⟨(R u127 Z3062 127),Z6682,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4138,(R (R Z7226 u82 82) u122 122),(R u86 Z281 86)⟩,⟨Z1361,(R Z5020 u36 36),(R Z7817 u122 122),Z1361⟩,⟨Z2317,Z5935,Z2317,Z2317⟩,⟨(R Z3228 u122 122),(R Z6785 u68 68),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4515 u36 36) u96 96),Z7344,(R u79 Z555 79)⟩,⟨(R u86 Z1534 86),Z5166,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2549 49),Z6127,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z6884 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z714,(R Z4724 u120 120),Z7589,Z714⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5598 u36 36) u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2774 u38 38),Z6426,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,Z6997,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3934 u36 36),Z7135,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4913,Z7739,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2148 42),(R Z5762 u36 36),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3114,(R (R Z6714 u68 68) u82 82),Z3114,Z3114⟩⟩,⟨⟨Z354,Z4188,(R Z7244 u82 82),Z354⟩,⟨Z1404,(R Z5048 u120 120),(R Z7852 u122 122),Z1404⟩,⟨(R u42 Z2367 42),(R Z5994 u68 68),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3253 127),(R Z6821 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z590,(R Z4550 u96 96),(R Z7391 u122 122),Z590⟩,⟨(R Z1630 u24 24),(R Z5438 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),(R Z6170 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R Z6904 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z4750 u72 72),Z7633,(R u15 Z735 15)⟩,⟨Z1912,Z5626,Z1912,Z1912⟩,⟨(R u63 Z2811 63),(R Z6530 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3715,Z7029,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4016 u38 38) u72 72),Z7165,(R Z162 u20 20)⟩,⟨(R Z1256 u26 26),(R Z4965 u87 87),Z7764,(R Z1256 u26 26)⟩,⟨Z2212,(R Z5791 u38 38),Z2212,Z2212⟩,⟨(R u127 Z3152 127),(R Z6736 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4426 u96 96),(R Z7263 u82 82),(R u65 Z440 65)⟩,⟨Z1455,(R Z5117 u36 36),Z1455,Z1455⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6030,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6842 u68 68),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z643,(R Z4588 u36 36),Z7441,Z643⟩,⟨Z1757,(R (R Z5459 u87 87) u96 96),Z1757,Z1757⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6219 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3559,Z6929,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4804 u38 38) u72 72) u87 87),Z7657,(R u15 Z760 15)⟩,⟨Z1969,(R Z5670 u36 36),Z1969,Z1969⟩,⟨(R u49 Z2921 49),Z6570,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,(R Z7047 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7081 u122 122),(R u65 Z20 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4857 u72 72) u96 96),Z7694,(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R Z5716 u36 36) u96 96),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3025 63),Z6659,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4086 u38 38),(R Z7192 u82 82),(R u65 Z238 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5004 u96 96),(R Z7796 u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u112 Z2273 112),(R Z5854 u120 120),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3198,(R (R Z6760 u68 68) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z517 15),(R Z4480 u38 38),(R Z7290 u82 82),(R u15 Z517 15)⟩,⟨Z1500,(R (R Z5148 u36 36) u38 38),Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6089,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,(R Z6871 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z692,Z4646,Z7481,Z692⟩,⟨Z1812,(R Z5498 u87 87),Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z6311,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R Z6981 u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7120,(R u1 Z37 1)⟩,⟨Z1037,(R Z4892 u72 72),Z7724,Z1037⟩,⟨(R Z2134 u106 106),(R (R Z5744 u96 96) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,Z6690,Z3073,Z3073⟩⟩,⟨⟨(R u86 Z292 86),(R Z4148 u96 96),(R Z7230 u82 82),(R u86 Z292 86)⟩,⟨Z1369,(R (R Z5026 u38 38) u120 120),Z7838,Z1369⟩,⟨Z2328,(R Z5955 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R Z6791 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z565,(R (R Z4520 u38 38) u96 96),(R Z7352 u122 122),Z565⟩,⟨(R u86 Z1546 86),Z5178,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2570 113),Z6146,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z6890,Z3460,Z3460⟩⟩,⟨⟨Z719,(R Z4733 u72 72),Z7595,Z719⟩,⟨(R Z1892 u38 38),(R (R Z5605 u96 96) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6446 u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,Z7004,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3979 u72 72),(R Z7144 u122 122),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4919,Z7744,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2152 42),(R Z5767 u36 36),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3119 u122 122),(R Z6720 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4326 u87 87) u96 96),(R Z7248 u82 82),(R u40 Z368 40)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5056,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u112 Z2378 112),(R Z6006 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3259 127),(R Z6826 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4556 u36 36) u38 38),(R Z7396 u122 122),(R Z612 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5443 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6190 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z6908 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4757 u72 72) u96 96),Z7638,(R u79 Z743 79)⟩,⟨Z1919,Z5642,Z1919,Z1919⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3722,(R Z7033 u122 122),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4038 u72 72) u120 120),(R Z7169 u122 122),(R (R Z167 u20 20) u36 36)⟩,⟨Z1261,(R Z4982 u38 38),(R Z7768 u122 122),Z1261⟩,⟨Z2219,(R (R Z5804 u38 38) u120 120),Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R Z6740 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4434 u38 38),(R Z7268 u82 82),(R u65 Z449 65)⟩,⟨Z1465,Z5125,Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z6038,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z6846 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),(R Z4600 u38 38),Z7449,(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5464 u36 36) u38 38) u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2687,(R Z6227 u82 82),Z2687,Z2687⟩,⟨Z3577,Z6936,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4827 u72 72) u96 96),Z7674,(R u15 Z766 15)⟩,⟨(R Z1973 u104 104),(R Z5675 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2952 113),Z6590,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3773,(R Z7051 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7106 u122 122),(R u65 Z24 65)⟩,⟨Z937,(R (R Z4862 u36 36) u72 72),Z7701,Z937⟩,⟨Z2083,(R (R (R Z5722 u38 38) u96 96) u120 120),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6667,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,Z4098,(R Z7199 u82 82),Z249⟩,⟨Z1343,(R Z5010 u96 96),Z7806,Z1343⟩,⟨Z2277,(R Z5861 u120 120),Z2277,Z2277⟩,⟨Z3202,(R Z6769 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z529 15),Z4494,Z7301,(R u15 Z529 15)⟩,⟨Z1516,(R (R Z5154 u36 36) u120 120),Z1516,Z1516⟩,⟨Z2541,Z6095,Z2541,Z2541⟩,⟨Z3417,(R Z6876 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z696,Z4690,Z7486,Z696⟩,⟨Z1817,(R (R Z5507 u87 87) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6338,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z6988,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7126,(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R (R Z4901 u72 72) u120 120),Z7728,(R Z1046 u22 22)⟩,⟨(R u42 Z2140 42),(R (R Z5751 u96 96) u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3086,Z6702,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),Z4158,(R Z7235 u82 82),(R u15 Z302 15)⟩,⟨Z1388,Z5031,(R Z7842 u122 122),Z1388⟩,⟨(R Z2343 u111 111),(R (R Z5963 u68 68) u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3241 63),(R Z6810 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z574,(R Z4532 u96 96),Z7359,Z574⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5185,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6155,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,Z6895,Z3465,Z3465⟩⟩,⟨⟨Z723,(R (R Z4740 u72 72) u96 96),Z7609,Z723⟩,⟨Z1897,(R Z5611 u36 36),Z1897,Z1897⟩,⟨(R u86 Z2789 86),(R Z6491 u122 122),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3691,Z7013,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u72 72),(R Z7151 u122 122),(R u65 Z126 65)⟩,⟨Z1141,(R (R Z4955 u87 87) u96 96),Z7756,Z1141⟩,⟨(R u42 Z2156 42),(R Z5778 u36 36),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3123 u122 122),(R Z6726 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4336 u38 38) u87 87),(R Z7253 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1424 90),(R (R Z5092 u36 36) u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2390 112),(R Z6014 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3265 63),(R Z6831 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z616 u68 68),(R Z4570 u36 36),Z7423,(R Z616 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5449 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z6199 u82 82),Z2645,Z2645⟩,⟨Z3538,(R Z6914 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z748 79),(R Z4763 u72 72),(R Z7642 u122 122),(R u79 Z748 79)⟩,⟨Z1955,(R (R Z5653 u36 36) u96 96),Z1955,Z1955⟩,⟨(R u40 Z2862 40),Z6551,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3733,(R Z7037 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4046 u72 72),(R Z7175 u82 82),(R u1 Z200 1)⟩,⟨(R u90 Z1267 90),(R Z4988 u120 120),(R Z7775 u122 122),(R u90 Z1267 90)⟩,⟨Z2235,(R Z5809 u38 38),Z2235,Z2235⟩,⟨Z3175,(R Z6745 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z459,Z4446,(R Z7278 u82 82),Z459⟩,⟨Z1473,Z5130,Z1473,Z1473⟩,⟨(R u49 Z2515 49),Z6054,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z6852 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4611 u38 38) u120 120),Z7455,(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),(R (R Z5471 u36 36) u87 87),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2694 u120 120),Z6250,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3585,Z6960,Z3585,Z3585⟩⟩,⟨⟨Z811,(R Z4836 u72 72),Z7680,Z811⟩,⟨Z1977,(R Z5684 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6599 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3795,Z7058,Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36661 ok36661)
