import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36590 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 6567788569145960087572) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 981901280086278228) (lf 8707854103567829532742) (lf 1351843)) (node (lf 565315) (lf 864783492532666408) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 891817740988891178) (lf 7852597349) (lf 7852597349))) (node (node (lf 92368641532036) (lf 3359067) (lf 9002776810074652622884) (lf 92368641532036)) (node (lf 101716168335497) (lf 1116971880478572560) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388921925) (lf 864791188308672564) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 1099008064269221996) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 954870333050617872) (lf 882798990016774186) (lf 720655664502898824)) (node (lf 3288670225) (lf 1116988373152940056) (lf 3288670225) (lf 3288670225)) (node (lf 8043744303020015894674) (lf 9298239982621621616704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896951) (lf 7305712368694143107080) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698111123) (lf 837765199141748782) (lf 990907372917112880) (lf 14698111123)) (node (lf 66524816023607) (lf 7084333436405832597532) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 105012756086796) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 7305676342096147333132) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3162419) (lf 990873288056373268) (lf 1089541)) (node (lf 30239321546759) (lf 783705503086870544) (lf 30239321546759) (lf 30239321546759)) (node (lf 1630279) (lf 9150512894450206359592) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 129749620613168) (lf 1892455) (lf 1892455))) (node (node (lf 1946263563) (lf 3408241) (lf 7748434241857140441124) (lf 1946263563)) (node (lf 129204361715851) (lf 954842291477512208) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458639373) (lf 954876376337989684) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991730552880) (lf 666607514862911496) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 13086654488) (lf 8707746001783609655338) (lf 12013756563)) (node (lf 133603213631667) (lf 102259682131992) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852499029) (lf 1135026961187029068) (lf 7852499029) (lf 7852499029)) (node (lf 66528306077753) (lf 8707745983091911983112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361549) (lf 10939367476) (lf 9002902918560800620594) (lf 10537361549)) (node (lf 136901614297257) (lf 7822284264148849655836) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398229021) (lf 860280997248581652) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 6789203536828359393292) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 8117450179329202356244) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 702640711807500304) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012421) (lf 954858784151732270) (lf 7047012421) (lf 7047012421)) (node (lf 7315742795) (lf 909834883244310596) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973575) (lf 3187075) (lf 8707745998485074772004) (lf 1140973575)) (node (lf 1351106279309082636) (lf 9298275985030361579536) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 131405532717199) (lf 8855301946572114755638) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 7674584199774221926408) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 136352529055768) (lf 1062947375842476080) (lf 117108525670533)) (node (lf 11363446580124630417428) (lf 136347495530520) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 6051198665889813790732) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 1080971125167358006) (lf 891813888269008952) (lf 221207)) (node (lf 12550758555) (lf 9150548916650155622428) (lf 12550758555) (lf 12550758555)) (node (lf 14832803997) (lf 1062954525352886292) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 882782499758440460) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3244363) (lf 9003074038853966594068) (lf 1122313)) (node (lf 31339370061861) (lf 783705503489703952) (lf 31339370061861) (lf 31339370061861)) (node (lf 7047094281) (lf 954858784151928878) (lf 7047094281) (lf 7047094281)) (node (lf 7584194637) (lf 1062958370959122502) (lf 7584194637) (lf 7584194637))) (node (node (lf 26939175854089) (lf 878287698908119056) (lf 990882084955062308) (lf 26939175854089)) (node (lf 855780147877691534) (lf 927833887449874456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965201) (lf 954868679756578880) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 7674611221371986198536) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 31337759301653) (lf 783718705078321192) (lf 1062957271447273520) (lf 31337759301653)) (node (lf 100617327796375) (lf 1080983764853276696) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254360342678) (lf 828737104602660872) (lf 135254360342678) (lf 135254360342678)) (node (lf 14020102025498824900700) (lf 7231862344203410636812) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 2214830105) (lf 116559171977292) (lf 9002920942854914785348) (lf 2214830105)) (node (lf 516155) (lf 92364077432872) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 990882084351082532) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1062926485121990668) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 6789167512429386874900) (lf 1335429)) (node (lf 1351717) (lf 981902379597906006) (lf 8707809069770579001418) (lf 1351717)) (node (lf 1614019) (lf 8043645199630836695080) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 105015306240048) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3178845) (lf 891802890870849572) (lf 5033271307)) (node (lf 92919873962120) (lf 8855256889685120040976) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551710789) (lf 1116992771199516724) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 630578717843881992) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233928) (lf 981891930814890000) (lf 1062942977795948586) (lf 936836693155233928)) (node (lf 7583703057) (lf 5100699672) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 1080977167783411788) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 7231952413996934955016) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 927837191689322542) (lf 1062970465587003440) (lf 1286173)) (node (lf 35737953542185) (lf 9150368772665060474908) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733373595) (lf 882810539720867852) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 9002776796880513089548) (lf 974943) (lf 974943)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 6789203541226405904404) (lf 2483134469)) (node (lf 56628540203047) (lf 864770297587499024) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912925767) (lf 9298113868637915480104) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3506545) (lf 7305739405685070168100) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 7822347307946563190800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114897932) (lf 981901273039798324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507124990160) (lf 7748299118475156291592) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1220629) (lf 10939367448) (lf 9002902914162754109482) (lf 1220629)) (node (lf 1089973376418857106) (lf 105558217064472) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852433429) (lf 8043735292514105196622) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 8707754990291166740488) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805813397) (lf 116553870114851) (lf 1062947375842918450) (lf 10805813397)) (node (lf 136352328261814) (lf 954848888547278876) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718556701) (lf 860288693830090772) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3440961) (lf 9002902902068126203924) (lf 1105927)) (node (lf 8486322024707295297670) (lf 6420223621556246741008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436399625) (lf 8855256906177794457646) (lf 5436399625) (lf 5436399625)) (node (lf 16846266603) (lf 990899682979577924) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723143) (lf 3416479) (lf 8707755005684329529380) (lf 5301723143)) (node (lf 1351139265060569100) (lf 819740897712504856) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1071971074416623758) (lf 1080963973643862070) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224480056519836713138) (lf 9002749773083725561864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 783715955829489692) (lf 909828284765110320) (lf 116558232961156)) (node (lf 1499191) (lf 1080977167783411736) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 9298276037806919712880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250203) (lf 6789068428839538032652) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 105564055633984) (lf 8117504242315940200504) (lf 86441664369572614215221262)) (node (lf 9224227823600260169882) (lf 783718697629237288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 105014366699556) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 891789699013197836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 6789149506826970382372) (lf 22541666230281)) (node (lf 57728185999397) (lf 783705505100316688) (lf 57728185999397) (lf 57728185999397)) (node (lf 50032947060747) (lf 7822347324439237607470) (lf 50032947060747) (lf 50032947060747)) (node (lf 1135039063399416036) (lf 1062960575552520266) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82209907356971112272592904) (lf 89619861766160) (lf 9003074047650059616292) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 1080956277062172696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 1116998268757835840) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 801715503818473480) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825410057) (lf 837761900606865448) (lf 108858631045168) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 1135039055815114776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991319) (lf 909801897895477256) (lf 991319) (lf 991319)) (node (lf 139105067180253) (lf 7748371178268217606156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346521) (lf 131952334995532) (lf 8707809066472044118084) (lf 4362346521)) (node (lf 1564859) (lf 981877083783725096) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 1098983323445657636) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 738671705970737172) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 9002776801278559600660) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 1117012567442522202) (lf 1062963868517335120) (lf 88255274414891845003001860)) (node (lf 5704884293) (lf 954855485617045544) (lf 5704884293) (lf 5704884293)) (node (lf 6778560549) (lf 111057050353712) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3318163) (lf 90166933192740) (lf 11476770955)) (node (lf 1400875) (lf 9150422809263519252496) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 954868679756480564) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 1116999919636250640) (lf 7305739408983605051434) (lf 5570207763)) (node (lf 62126769446929) (lf 131948911951896) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933397) (lf 1080980466318344268) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 828737105206640648) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127537679366701088780) (lf 1080971124630487086) (lf 1099008059235991600) (lf 85837127537679366701088780)) (node (lf 66524279119913) (lf 1080949679992504348) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020867820241050) (lf 105012756545548) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056431) (lf 891789696731316236) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7748434233061047418900) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 981863889643962384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 8855419032465845207080) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1062954527366152242) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3309941) (lf 8707691955289546227748) (lf 86321394720901)) (node (lf 7315267627) (lf 8855391997673941401616) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929465358) (lf 1117010363385823284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 6125057697579801018376) (lf 7852679251) (lf 7852679251))) (node (node (lf 29138736029701) (lf 116559171977240) (lf 8707854088174666743850) (lf 29138736029701)) (node (lf 64325255864371) (lf 1080969471201902616) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 9298122896727891165262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712122552) (lf 936823496263729160) (lf 16712122552) (lf 16712122552))) (node (node (lf 121506572181645) (lf 131952334995508) (lf 7453367412465659838520) (lf 121506572181645)) (node (lf 1531963) (lf 1116978477548535836) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 909832138022010900) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3260675) (lf 8117396131735627300876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 8707800032884510294036) (lf 10134560903)) (node (lf 22542605918217) (lf 756683907336044560) (lf 22542605918217) (lf 22542605918217)) (node (lf 663621) (lf 9150422825756193669166) (lf 663621) (lf 663621)) (node (lf 16040943787) (lf 1062957277017636932) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3539325) (lf 8707773020082839044132) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 1080949679992307736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 9150666024534118629430) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528305913909) (lf 6789149491433807593480) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691192343) (lf 878307490923020316) (lf 1062950674377408560) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 981901273039798296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 860277697908342792) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727732084845) (lf 666609717644263436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564833) (lf 954870336271843392) (lf 1062950674377801784) (lf 1564833)) (node (lf 16980123805) (lf 7822203205952626606120) (lf 16980123805) (lf 16980123805)) (node (lf 1802400) (lf 891817740586237988) (lf 1802400) (lf 1802400)) (node (lf 3326229) (lf 8117477196528920117260) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 6567806592340562624548) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 8855220860888101011472) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233316286277107722) (lf 8855392014166615818286) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 1062963868517261392) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82209907429036952849055752) (lf 837759150552727568) (lf 891803990382477350) (lf 82209907429036952849055752)) (node (lf 7583703087) (lf 819750793317302296) (lf 7583703087) (lf 7583703087)) (node (lf 102158438002440724053245970) (lf 7896161332227578953792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 909801896485978120) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107144219) (lf 963877533915988008) (lf 111057654333488) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 756690504405811228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696345) (lf 105012488110088) (lf 696345) (lf 696345)) (node (lf 16980549869) (lf 9002749775282748817420) (lf 16980549869) (lf 16980549869))) (node (node (lf 1319069) (lf 138551552344140) (lf 9003002007648207601732) (lf 1319069)) (node (lf 11806208975238511067168) (lf 7084369471799921393704) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925315) (lf 882810541465698342) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 7305649324896429572116) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 891794094777827348) (lf 1597579)) (node (lf 1026913085091496068) (lf 1135039060579942512) (lf 1099008059235991656) (lf 1026913085091496068)) (node (lf 116561454579844) (lf 1134999473396219944) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443547845) (lf 12818645040) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624369291) (lf 3309923) (lf 7231925407792333471780) (lf 13624369291)) (node (lf 32438747488267) (lf 7896071233846752313360) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625501773) (lf 119852807847988) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225898279995991999184976) (lf 8707493781512778776584) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013707411) (lf 92369915805720) (lf 9002839863767970807850) (lf 12013707411)) (node (lf 63225878470707) (lf 100060658843672) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158341) (lf 1080981565829988428) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 7453367386077380771848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164982626875768844) (lf 107214597963828) (lf 8707691962986127622194) (lf 10478164982626875768844)) (node (lf 66524816023577) (lf 7822239228152575868956) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294605) (lf 1098983321835044876) (lf 51133398294605) (lf 51133398294605)) (node (lf 1958079) (lf 990868890009862156) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 7748461254658811691028) (lf 13221568645)) (node (lf 100616656707719) (lf 6198808649475800924176) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 9298239969427482083368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 101162049855544) (lf 7584161833) (lf 7584161833))) (node (node (lf 85771571798154) (lf 3408249) (lf 7674728330355460833316) (lf 85771571798154)) (node (lf 3288637453) (lf 8855419019271705673744) (lf 3288637453) (lf 3288637453)) (node (lf 131405666967751) (lf 1135043453861691444) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 6789140484234552836104) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 117660831105048) (lf 882803388063301680) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 116553870311448) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 8855419056655101018196) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615675) (lf 9003001974662858768392) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 878307492667850806) (lf 882806689014251576) (lf 270363)) (node (lf 11585104751532957843482) (lf 9150512887853136592924) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103053766869) (lf 990896931314827284) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326211) (lf 7305793435686459179020) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8707854076080038838292) (lf 13355835527)) (node (lf 57727649128487) (lf 8043537100045640073232) (lf 57727649128487) (lf 57727649128487)) (node (lf 565257) (lf 8043645202929371578414) (lf 565257) (lf 565257)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3539327) (lf 8117513238520078680100) (lf 13892968591)) (node (lf 96218744414351) (lf 92362466721816) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 1116994970222952506) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582258228) (lf 6567806576947399835656) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 936856480001851440) (lf 12282159239)) (node (lf 135802102669491) (lf 981902372551442456) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 74771018940424) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227619436) (lf 6272631652368769122316) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1237135) (lf 1116999922857476160) (lf 8707755023276515573828) (lf 1237135)) (node (lf 138551351525532) (lf 9297942731852075089960) (lf 138551351525532) (lf 138551351525532)) (node (lf 942187) (lf 936838888822538276) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 8707800028486463782924) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79174032212100) (lf 3227987) (lf 7674611236765148987428) (lf 79174032212100)) (node (lf 89464347826477860678582280) (lf 864770297587728400) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981897982089117834) (lf 9150566940944269787182) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1062970465587028060) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520417976457) (lf 107212048007184) (lf 945847188192903206) (lf 88520417976457)) (node (lf 35737416622097) (lf 927837185984806936) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211795902611) (lf 9298113881832055013440) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982748884) (lf 74773770403848) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361547) (lf 1134999476013858856) (lf 990906273405468720) (lf 10537361547)) (node (lf 31339772813337) (lf 8855193845887406506012) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278219) (lf 860277698176778252) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 765688905688498188) (lf 1056891) (lf 1056891))) (node (node (lf 303139) (lf 1080977171206242382) (lf 8707773038774536716358) (lf 303139)) (node (lf 96718788228421268019740704) (lf 8855256902879259574312) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1597603) (lf 105014769352746) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 738671709728833556) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1106053) (lf 3522857) (lf 9002758786880050085908) (lf 1106053)) (node (lf 1368227) (lf 1080980471888609364) (lf 1062958370959196230) (lf 1368227)) (node (lf 581699) (lf 7600923341861002149928) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 936842187357421610) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3473755) (lf 801730896981262372) (lf 1138699)) (node (lf 101716168319113) (lf 1134986279256490000) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 100060658843700) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674566190327676371080) (lf 963859940119330832) (lf 891806189405732906) (lf 7674566190327676371080)) (node (lf 7583703081) (lf 1135002771930857496) (lf 7583703081) (lf 7583703081)) (node (lf 8929188018558074372242) (lf 954876376337989708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798647) (lf 801715507442368520) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 115455700910128) (lf 12550627467)) (node (lf 31339772715033) (lf 783712102170083356) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139091) (lf 76972189679628) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 7674611223571009454092) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 81370840170516) (lf 1409359877)) (node (lf 56628540153895) (lf 79168327057424) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839118407) (lf 8043735271623384268840) (lf 5839118407) (lf 5839118407)) (node (lf 7047274567) (lf 134153237332016) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932939) (lf 3441009) (lf 801730900605157412) (lf 42333143932939)) (node (lf 837765199679471754) (lf 981863889644388368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 963883575726948404) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279994892218925104) (lf 6567707497755597504520) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161240211) (lf 107214597963800) (lf 7674737340853250474026) (lf 14161240211)) (node (lf 837769598262853778) (lf 954865381221548056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820693) (lf 1117024657037197388) (lf 6241820693) (lf 6241820693)) (node (lf 8121131065) (lf 9002893888271801679880) (lf 8121131065) (lf 8121131065))) (node (node (lf 121506572230797) (lf 13086851124) (lf 9002947954557074407474) (lf 121506572230797)) (node (lf 136902151184553) (lf 8855301932278463594524) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 105013292957716) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 7305712370893166362636) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 8707745989688981749780) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 7822122127965194256400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4765294601) (lf 1080959575597154350) (lf 4765294601) (lf 4765294601)) (node (lf 7315742763) (lf 936856481008582724) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3219847) (lf 9002893903664964468772) (lf 3154255887)) (node (lf 1351139265060618276) (lf 756690501989793816) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 1071971074416656582) (lf 9150449851752004452406) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846315731) (lf 8117306057544056471560) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 138551552344088) (lf 1098976173398310960) (lf 85771907383428)) (node (lf 11363716797751741530148) (lf 138546787221528) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134705007206549) (lf 9150666042126304673878) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598971) (lf 6124985642184786214924) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 1116999922186387510) (lf 9002902921859335503928) (lf 221199)) (node (lf 16845856939) (lf 9150566931048665137180) (lf 16845856939) (lf 16845856939)) (node (lf 16980353181) (lf 1098983322371915796) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 8707745985290935238668) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1140924423) (lf 3260747) (lf 6272640672762163413028) (lf 1140924423)) (node (lf 26940786647049) (lf 6715398548333900709904) (lf 26940786647049) (lf 26940786647049)) (node (lf 860169) (lf 963865983540887598) (lf 860169) (lf 860169)) (node (lf 8389501005) (lf 1098987173548294214) (lf 8389501005) (lf 8389501005))) (node (node (lf 26939175837705) (lf 756694357259911184) (lf 8707854084876131860516) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 954855485616750616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948559) (lf 963875879145537600) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320661) (lf 765686710423339016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759285257) (lf 92369915904040) (lf 1098986069003108400) (lf 31337759285257)) (node (lf 135801968418983) (lf 1117012562409111576) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254360244374) (lf 882780300131205128) (lf 135254360244374) (lf 135254360244374)) (node (lf 139105067245805) (lf 7305649320498383061004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 116561319460940) (lf 936856481612562500) (lf 2214830097)) (node (lf 516151) (lf 927833887449972776) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 105014367158308) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 1098955282677825548) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 7305676346494193844244) (lf 1597573)) (node (lf 3557105701) (lf 1080981571400237142) (lf 8707854105766852788298) (lf 3557105701)) (node (lf 1630403) (lf 8855301938875533361192) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 105015708942384) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3244381) (lf 909817289648767012) (lf 5033517067)) (node (lf 828755251310133384) (lf 9150404794865009737744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 42336231399437) (lf 954865381221548084) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 6789032397843495747592) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155217544) (lf 1080953530431176720) (lf 1098971775351783466) (lf 936836693155217544)) (node (lf 35737416572945) (lf 116553870114840) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820755) (lf 1117005965339246668) (lf 6241820755) (lf 6241820755)) (node (lf 16712130775) (lf 7305739390291907379208) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 963865988708352046) (lf 1098999263142838320) (lf 15944730714125)) (node (lf 35737953542169) (lf 864776894657495068) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855771) (lf 882782499154460684) (lf 138003407855771) (lf 138003407855771)) (node (lf 909407) (lf 801717702841729036) (lf 909407) (lf 909407)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 7231925398996240449556) (lf 4630618117)) (node (lf 56628003266567) (lf 79169937670160) (lf 56628003266567) (lf 56628003266567)) (node (lf 5839052807) (lf 8043744278822639026216) (lf 5839052807) (lf 5839052807)) (node (lf 16040911015) (lf 891817741525762098) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167521805) (lf 3539313) (lf 7674674287159932289060) (lf 5167521805)) (node (lf 8633913991695749628042) (lf 7896134284241535614992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1080980466318344244) (lf 1695823) (lf 1695823)) (node (lf 16175186128) (lf 8117233999950018412552) (lf 16175186128) (lf 16175186128))) (node (node (lf 29138736029715) (lf 13086851096) (lf 936842187961401386) (lf 29138736029715)) (node (lf 8929061901273685835922) (lf 927847081589604376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 8855392031758801862734) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712122612) (lf 8117477194329896861704) (lf 16712122612) (lf 16712122612))) (node (node (lf 10805813389) (lf 116561319460916) (lf 1098976173398753330) (lf 10805813389)) (node (lf 136351858475176) (lf 963856087936237596) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718491165) (lf 882810540257738772) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195139) (lf 7305739392490930634764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 8117477200926966628372) (lf 2617319431)) (node (lf 1384489) (lf 756683905725431824) (lf 1384489) (lf 1384489)) (node (lf 860231) (lf 9150404811357684154414) (lf 860231) (lf 860231)) (node (lf 15906726091) (lf 990899676537126980) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3441021) (lf 9002902910864219226148) (lf 5301985295)) (node (lf 1433647) (lf 864776894657298456) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 1116992771199696950) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 6272640657369000624136) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 89620667072540) (lf 945857082320945200) (lf 954848892909928580)) (node (lf 31339772796967) (lf 1117005965339246616) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 860264503768612872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846119099) (lf 7305577262904345001996) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 107215269232704) (lf 936849884542795832) (lf 1319067)) (node (lf 12953542813) (lf 7084333443002902364200) (lf 12953542813) (lf 12953542813)) (node (lf 778319) (lf 860288694903832612) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 8707754992490189996044) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677860873) (lf 3490125) (lf 747687705076613156) (lf 1677860873)) (node (lf 57727112224777) (lf 7600842263873569800208) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918146) (lf 9150512897748741242926) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 945870277333106768) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82209907429028706310520840) (lf 107212047810576) (lf 801731996492890150) (lf 82209907429028706310520840)) (node (lf 3288719401) (lf 1116985074618007576) (lf 3288719401) (lf 3288719401)) (node (lf 131955422773392) (lf 7822347334334842257472) (lf 131955422773392) (lf 131955422773392)) (node (lf 136905641205973) (lf 828737101985349640) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 84626873552489231146975240) (lf 864783498371137576) (lf 1062958370958917680) (lf 84626873552489231146975240)) (node (lf 9076653869361651925158) (lf 1135043453861691416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712729) (lf 936823495659749384) (lf 712729) (lf 712729)) (node (lf 16980599021) (lf 8117306059743079727116) (lf 16980599021) (lf 16980599021))) (node (node (lf 4362346513) (lf 131954482479180) (lf 9002956971651933814852) (lf 4362346513)) (node (lf 1564855) (lf 1080956277062271016) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 105014500917286) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 6567779561946705330196) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 801722100888240148) (lf 1597575)) (node (lf 125905424130181) (lf 1135026965952036954) (lf 8707854110164899299410) (lf 125905424130181)) (node (lf 97926681115943859833552900) (lf 981877083783921704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 114355585286192) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3514795) (lf 1062939679261065252) (lf 13624254603)) (node (lf 3959808043) (lf 864770298393133072) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 1080969471201902644) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722695729) (lf 7674476113383164837896) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 8117396148228301717546) (lf 5570453523)) (node (lf 91882494649641645491159056) (lf 136347495333912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 51132995625029) (lf 1117009263874179148) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 8707691939896383438856) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164982626875818004) (lf 1116988376039227438) (lf 7231952437086679138354) (lf 10478164982626875818004)) (node (lf 66524279119897) (lf 1116978477548339228) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126020867820175514) (lf 76972794044428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056383) (lf 909804095509233676) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 801722104512135188) (lf 9463472261)) (node (lf 100617059377319) (lf 1080943082922508304) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442498) (lf 9150566937645734903848) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500754985) (lf 1098983324385181746) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 702640716170477700) (lf 3342709) (lf 9002839860469435924516) (lf 702640716170477700)) (node (lf 2885984269) (lf 9150539902853831098384) (lf 2885984269) (lf 2885984269)) (node (lf 100949364644900102929432590) (lf 1117012562409111604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 6272631650169745866760) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801155093) (lf 116553870237720) (lf 1062942977796407338) (lf 46732801155093)) (node (lf 29140480991253) (lf 1116998268757737496) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 9150666037728258162766) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712106168) (lf 945830695518486536) (lf 16712106168) (lf 16712106168))) (node (node (lf 14832345237) (lf 131954482479156) (lf 7674728341350577111096) (lf 14832345237)) (node (lf 11584834533905444192282) (lf 1134992876326453276) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853205) (lf 936853735786283028) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 828739304229896204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 9002947938064399990804) (lf 11208302727)) (node (lf 57727112241189) (lf 7600815242275805528080) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094341) (lf 864786791067549742) (lf 7047094341) (lf 7047094341)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3359103) (lf 936838889426518052) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 1116978477548142616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523155985) (lf 7822284280641524072506) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329300533) (lf 747672311913824264) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838921751) (lf 89620667269148) (lf 1098979471933243440) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 1080980466318344216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 738665112055087112) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 8707529812508821061644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269911) (lf 981891934036115520) (lf 9003074058645175894072) (lf 1269911)) (node (lf 12886425756) (lf 8043564134837543878696) (lf 12886425756) (lf 12886425756)) (node (lf 14765654176) (lf 891802892548751396) (lf 14765654176) (lf 14765654176)) (node (lf 3408153) (lf 909804097522712588) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454791) (lf 3490127) (lf 6789167521225479897124) (lf 92918464454791)) (node (lf 57728185999369) (lf 9150368766067990708240) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 9150539919346505515054) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 115461539561554) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 79724190736521) (lf 864780748316999696) (lf 91266444820518) (lf 79724190736521)) (node (lf 35737416622121) (lf 837765192095219736) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020455122562727954) (lf 8043735284817523802176) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863572) (lf 936823494652854280) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959644179) (lf 1080956280485314600) (lf 1062960569982206000) (lf 3959644179)) (node (lf 1515577) (lf 7822176177757792567324) (lf 1515577) (lf 1515577)) (node (lf 8120868889) (lf 74773770788872) (lf 8120868889) (lf 8120868889)) (node (lf 16980549853) (lf 747674507178983436) (lf 16980549853) (lf 16980549853))) (node (node (lf 12953329809) (lf 954876381639639118) (lf 1062957271447568452) (lf 12953329809)) (node (lf 11806492703664705568816) (lf 819747496258879528) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 105014501376038) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 7674584206371291693076) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3522863) (lf 909808493555744788) (lf 1335443)) (node (lf 125355399856260) (lf 1135043458626453624) (lf 125355399856260) (lf 125355399856260)) (node (lf 125357547602052) (lf 7822347321140702724136) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547813) (lf 6980100144) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3342691) (lf 7305712384087305895972) (lf 13624500363)) (node (lf 90068884532267569981440010) (lf 8855301925681393827856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140365) (lf 131948912148532) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225898279995991999184944) (lf 9002641686692668473352) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161191059) (lf 107213658325016) (lf 7305793452179133595690) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 954863182198259736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 1117010363385823308) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 102265520603188) (lf 8707746006181656166450) (lf 86322065875085)) (node (lf 66524279021593) (lf 9150404801462079504412) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605909) (lf 860277698713649172) (lf 68725718605909) (lf 68725718605909)) (node (lf 137455464202430) (lf 76972793659404) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 8707691946493453205524) (lf 10000375941)) (node (lf 127005875314855) (lf 6420169578360718196752) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 9298275998224501112872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 891820491177246788) (lf 8121032745) (lf 8121032745))) (node (node (lf 85771370446980) (lf 3424633) (lf 7748515306650433257508) (lf 85771370446980)) (node (lf 7315267621) (lf 9150566924451595370512) (lf 7315267621) (lf 7315267621)) (node (lf 114912858267791) (lf 7822257256844736544822) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 7231862342004387381256) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 119859854393368) (lf 891810587452260400) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 117653516156952) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 9150666041026793046100) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 1062924286098735112) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 954870335600754742) (lf 8707746009480191049784) (lf 270359)) (node (lf 12550824107) (lf 8855392004271011168284) (lf 12550824107) (lf 12550824107)) (node (lf 121510733455517) (lf 990873288258060308) (lf 121510733455517) (lf 121510733455517)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 9003001981259928535060) (lf 11208417415)) (node (lf 31338833174537) (lf 8855193839290336739344) (lf 31338833174537) (lf 31338833174537)) (node (lf 7046995977) (lf 8855301942174068244526) (lf 7046995977) (lf 7046995977)) (node (lf 8389501035) (lf 990900776048754758) (lf 8389501035) (lf 8389501035))) (node (node (lf 7600842263877932630150) (lf 89619861536784) (lf 945846088681275428) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 819747494782369816) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 8043735281518988918842) (lf 7583965261) (lf 7583965261)) (node (lf 112434528969722038816768052) (lf 6789167505832317108232) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 945863679390810160) (lf 14429642887)) (node (lf 101717107859607) (lf 1080981565829988376) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 105012487651336) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 738667307924226060) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1564815) (lf 1135014321366990912) (lf 7674755369545411149892) (lf 1564815)) (node (lf 16912957596) (lf 819747494782468136) (lf 16912957596) (lf 16912957596)) (node (lf 106994141370981130044981282) (lf 945860936114782244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8707809035685718540300) (lf 3391773) (lf 3391773)))) (node (node (node (lf 756683911430455428) (lf 3277139) (lf 7748398213060121411620) (lf 756683911430455428)) (node (lf 89464347826477860678565896) (lf 79169937899536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053955576127045770) (lf 9150666020136072118318) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 129749620686943) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697043081) (lf 927831143100301328) (lf 1062940778773151782) (lf 114908697043081)) (node (lf 62126769446959) (lf 954858784151683096) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605361361107) (lf 9150548936441364922432) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 1062924286098276360) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 1135014319756378152) (lf 114356189265968) (lf 12550643867)) (node (lf 66524279136309) (lf 9150341751067296202780) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 860278797688422412) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 6567806579146423091212) (lf 1056887) (lf 1056887))) (node (node (lf 319523) (lf 1080977173353726030) (lf 936857581124190278) (lf 319523)) (node (lf 12953526433) (lf 9150404808059149271080) (lf 12953526433) (lf 12953526433)) (node (lf 8929278100447367282850) (lf 860285396771553322) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 8707601874500905631764) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1138821) (lf 3326251) (lf 765693303735009300) (lf 1138821)) (node (lf 1400995) (lf 1117009268907638868) (lf 9003074066341757288518) (lf 1400995)) (node (lf 614467) (lf 7822284270745919422504) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1062954526829281322) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3490139) (lf 828752495148138532) (lf 1006739467)) (node (lf 828755251310133384) (lf 7084369458605781860368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921869) (lf 954863182198259764) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 6051162634893771505672) (lf 16040943823) (lf 16040943823))) (node (node (lf 936828446616682632) (lf 963877532305375248) (lf 936842186350526506) (lf 936828446616682632)) (node (lf 4362477585) (lf 100059182432280) (lf 4362477585) (lf 4362477585)) (node (lf 8929206032956583854226) (lf 963883575726948428) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 8707664918298619166728) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 1098993765584617520) (lf 14698373275)) (node (lf 66524279136297) (lf 7822203199355556839452) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 860285394758287372) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 765688909446594572) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 1062930883168043028) (lf 2483101701)) (node (lf 56627600613383) (lf 819734300642705424) (lf 56627600613383) (lf 56627600613383)) (node (lf 6912860231) (lf 8855392010868080934952) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 134148203995184) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957189) (lf 3457393) (lf 8707664933691781955620) (lf 1140957189)) (node (lf 1053944579064422562) (lf 1080943082922934288) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 1117005965339246644) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192107217) (lf 6789068426640514777096) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161436819) (lf 105564055535640) (lf 891806191687614506) (lf 14161436819)) (node (lf 1089973376620322978) (lf 1080966172666970136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433477) (lf 1135043453861691468) (lf 7852433477) (lf 7852433477)) (node (lf 8121032761) (lf 7674737322161552801800) (lf 8121032761) (lf 8121032761))) (node (node (lf 14832345243) (lf 113260637044788) (lf 9002956961756329164850) (lf 14832345243)) (node (lf 105565532897448) (lf 9150449837458353291292) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556749) (lf 81370236190740) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034753) (lf 8707664920497642422284) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 9002893894868871446548) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 8855139796094808195088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 663623) (lf 1116988373152989230) (lf 663623) (lf 663623)) (node (lf 7181262891) (lf 945863686705791044) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3375485) (lf 7674737337554715590692) (lf 5301739535)) (node (lf 1351139265060618252) (lf 783712100156669976) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 936862535504150670) (lf 954863182198439990) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846315699) (lf 738665112659066888) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 756694358065217564) (lf 882806686598234160) (lf 954848892909928580)) (node (lf 11363716797751741530132) (lf 954876376337989656) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704470204565) (lf 9298276023513268551766) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315739) (lf 6272559594774731063308) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 1135014320695902262) (lf 8117477220718175928376) (lf 188431)) (node (lf 16845856923) (lf 9150666010240467468316) (lf 16845856923) (lf 16845856923)) (node (lf 1135028616763703452) (lf 860278799299035172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3457297) (lf 9002893890470824935436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677795335) (lf 3293515) (lf 747687701318516772) (lf 1677795335)) (node (lf 57727649128485) (lf 6862972500923845558288) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 1080959575597350958) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 990902975072010314) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398541) (lf 783715955024183312) (lf 1062939679261524004) (lf 44533509398541)) (node (lf 1071961176664260750) (lf 963862685005709336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027448465) (lf 981890277923455040) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 8707628889501600137224) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677893641) (lf 107213658423336) (lf 936857579513495600) (lf 1677893641)) (node (lf 135801968418967) (lf 1135026961187029016) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 891817738707189768) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245789) (lf 7453223273088327909388) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 117660831105100) (lf 8707800059272789360708) (lf 4362346525)) (node (lf 516143) (lf 954855485616848936) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 90166933577764) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 9003074034455920082956) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 7748398204264028389396) (lf 1138823)) (node (lf 55528894308389) (lf 1135024766928781398) (lf 1062960569982451786) (lf 55528894308389)) (node (lf 1663171) (lf 9150449844055423057960) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 107764957872176) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3277149) (lf 936838887815643172) (lf 9597722763)) (node (lf 101166412513416) (lf 7822257235954015617040) (lf 101166412513416) (lf 101166412513416)) (node (lf 59929625469003) (lf 1116994970222805044) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 7231754255613330292744) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 8707664936990316838954) (lf 1204243)) (node (lf 62126769446953) (lf 117653515960344) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933445) (lf 963886874261880908) (lf 5704933445) (lf 5704933445)) (node (lf 16712130743) (lf 7674674271766769500168) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 963877534318641198) (lf 129749620686896) (lf 51129237020685)) (node (lf 66524816023605) (lf 85767007666204) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126020867820241098) (lf 891817738975625228) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 115457138689183988937637950) (lf 828739301008605196) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 7305712375291212873748) (lf 2483200005)) (node (lf 56628540137479) (lf 927820693310210064) (lf 56628540137479) (lf 56628540137479)) (node (lf 56630151012359) (lf 9150548923247225389096) (lf 56630151012359) (lf 56630151012359)) (node (lf 16577781959) (lf 936846585403932722) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167620109) (lf 3178869) (lf 8117396144929766834212) (lf 5167620109)) (node (lf 3288686629) (lf 8855364976076177129488) (lf 3288686629) (lf 3288686629)) (node (lf 44535523139655) (lf 1117009263874179124) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175169744) (lf 8707529810309797806088) (lf 16175169744) (lf 16175169744))) (node (node (lf 29139004497941) (lf 113260637044760) (lf 8707800044979138199594) (lf 29139004497941)) (node (lf 31339638579237) (lf 954868679756480536) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 9150539936938691559502) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708437688) (lf 8707773004689676255240) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506840682637) (lf 117660831105076) (lf 9003074055346641010738) (lf 121506840682637)) (node (lf 1116998273120780456) (lf 981870486714155036) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12839492372788973043788) (lf 882786897200971796) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3219847) (lf 7453313345080875483148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 8707773011286746021908) (lf 4765048839)) (node (lf 26940786663461) (lf 6862945479326081286160) (lf 26940786663461) (lf 26940786663461)) (node (lf 581641) (lf 7822257252446690033710) (lf 581641) (lf 581641)) (node (lf 15906726059) (lf 107764958167108) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 3473789) (lf 8117477209723059650596) (lf 9731956875)) (node (lf 26941189349415) (lf 85767007469592) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 8855392018564662329398) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 747672308155727880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558702747780) (lf 107212853116956) (lf 990893079265738800) (lf 116558702747780)) (node (lf 93694038668630720082395158) (lf 1135020364117164056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 860268901815189512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298289549712696230074) (lf 7748299120674179547148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 927847087293972544) (lf 9002956965054864048184) (lf 1319063)) (node (lf 16980123835) (lf 783718699239850024) (lf 16980123835) (lf 16980123835)) (node (lf 14832771233) (lf 882810541331480612) (lf 14832771233) (lf 14832771233)) (node (lf 3277077) (lf 9002902897670079692812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751602697) (lf 3539277) (lf 8707610890496253411364) (lf 2751602697)) (node (lf 31339370061833) (lf 7822203192758487072784) (lf 31339370061833) (lf 31339370061833)) (node (lf 99739700883462732043010058) (lf 7896161322331974303790) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957302051044) (lf 990906273606893648) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 82209907429036952849072140) (lf 819744752043212816) (lf 828753594659766310) (lf 82209907429036952849072140)) (node (lf 4362477615) (lf 1134999473395925016) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 7896134310629814681664) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 882780298319101960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 878307491728326696) (lf 1098987168514752560) (lf 1269787)) (node (lf 9076653869361651925142) (lf 6420223628153316507676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885273) (lf 945830694914506760) (lf 8120885273) (lf 8120885273)) (node (lf 16980599005) (lf 738667311682322444) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805813393) (lf 136352529055820) (lf 990899677141106756) (lf 10805813393)) (node (lf 1564847) (lf 1116985074618105896) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 860285396503117862) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 6789140490831622602772) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 828743699055116308) (lf 1204363)) (node (lf 92370051022980) (lf 1117024659922944112) (lf 9003074072938827055186) (lf 92370051022980)) (node (lf 125908377182341) (lf 1080956277062467624) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 115461539381296) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3162467) (lf 1098968476816900132) (lf 11476787339)) (node (lf 3959775243) (lf 7600923328666862616592) (lf 3959775243) (lf 3959775243)) (node (lf 59928820162629) (lf 1116998268757737524) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722499121) (lf 8117197971152999383048) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 828755796904312874) (lf 10134659219)) (node (lf 1466419) (lf 138546787024920) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 1135023662652096588) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 9002839845076273135624) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875817996) (lf 1116999921649516590) (lf 7305739413381651562546) (lf 10478164982626875817996)) (node (lf 35737953443865) (lf 7084369465202851627036) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126020317460381850) (lf 1062926485121654796) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023663) (lf 936825693676109836) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 8707664924895688933396) (lf 10000343173)) (node (lf 96218610196615) (lf 1116971880478343184) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583311200390) (lf 9298140890235679752232) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 936853738202202168) (lf 8121098345) (lf 8121098345))) (node (node (lf 702640716170477700) (lf 3252619) (lf 7305793448880598712356) (lf 702640716170477700)) (node (lf 7315218469) (lf 9298113855443775946768) (lf 7315218469) (lf 7315218469)) (node (lf 114912858300615) (lf 1117024657037197364) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 738665108900970504) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 116561319460888) (lf 9003074050948594499626) (lf 46732801187861)) (node (lf 64324987412517) (lf 1135012667535654936) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 8855401042256591503444) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 9002956938666584981512) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 138549404860468) (lf 7748515317645549535288) (lf 14832345229)) (node (lf 11585104751532957909034) (lf 7822347314543632957468) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980353243) (lf 945860935041040404) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 8117513229723985657876) (lf 13355786375)) (node (lf 31339370061863) (lf 7822176171160722800656) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436383241) (lf 7600923345159537033262) (lf 5436383241) (lf 5436383241)) (node (lf 16846250155) (lf 1098986074036666436) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3383707) (lf 8707800041680603316260) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 1134992876326060056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 954865381221695546) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 8707610875103090622472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 891820483057057840) (lf 12282159251)) (node (lf 101717107957927) (lf 1117009263874179096) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151175) (lf 860278797419986952) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366109) (lf 9002677717688710758412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 1080969474624847936) (lf 7674737355146901635140) (lf 1269903)) (node (lf 16913006778) (lf 8855220874082240544808) (lf 16913006778) (lf 16913006778)) (node (lf 1704096) (lf 909832139095752740) (lf 1704096) (lf 1704096)) (node (lf 3424537) (lf 8707773006888699510796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454789) (lf 3539279) (lf 7231889378995314442276) (lf 92918464454789)) (node (lf 89462576903014139050622984) (lf 9297942718657935556624) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 129207314768011) (lf 9298113871936450363438) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 115455701016658) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 878307490117713936) (lf 1098969576328527910) (lf 114908697059469)) (node (lf 26941189333009) (lf 864786790262095896) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953392339) (lf 8855392024062220468288) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 945830694041813000) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107389979) (lf 1080971124227833896) (lf 1098989367538040880) (lf 6107389979)) (node (lf 35737953558581) (lf 7895963154052764991516) (lf 35737953558581) (lf 35737953558581)) (node (lf 991257) (lf 1062924286098661384) (lf 991257) (lf 991257)) (node (lf 16980484317) (lf 747674510937079820) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319057) (lf 954876383787122766) (lf 9003074065242245660740) (lf 1319057)) (node (lf 11806492703664705568800) (lf 7822239234749645635624) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 1062954526560845862) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7748371182666264117268) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 936830091722620948) (lf 1597587)) (node (lf 1368103) (lf 702640708586242064) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 8043708250025619996712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 129749620351024) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453286336677250744356) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 9150449830861283524624) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928820162573) (lf 136347495530548) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225344864161882050265136) (lf 6051198663690790535176) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 95668450738200) (lf 7674728333653995716650) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 1080963973643681816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 1080983764853276748) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658034805) (lf 7748515291257270468616) (lf 8658034805) (lf 8658034805))) (node (node (lf 10537361557) (lf 105564055535668) (lf 9002893911361545863218) (lf 10537361557)) (node (lf 106115288719529) (lf 837755297698627612) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294557) (lf 738671709124853780) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 1062926485121531916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 9002839851673342902292) (lf 11074117765)) (node (lf 100617059360903) (lf 702640710196887568) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436399685) (lf 819750793317351470) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 891820484734795844) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798148) (lf 3449251) (lf 8117450188125295378468) (lf 85771571798148)) (node (lf 7315267597) (lf 9150666003643397701648) (lf 7315267597) (lf 7315267597)) (node (lf 131405666967695) (lf 864791189114060854) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 7305649318299359805448) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237060) (lf 131952334995480) (lf 936846584397054000) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 119852807847960) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 9298239993616737894484) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599027) (lf 1098953083654569992) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 963877534855512118) (lf 9002893914660080746552) (lf 270351)) (node (lf 12550824091) (lf 9150539909450900865052) (lf 12550824091) (lf 12550824091)) (node (lf 139103053766813) (lf 105013293416468) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 7674728317161321299980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 1062930883168501780) (lf 13355901063)) (node (lf 57728185999399) (lf 9150341744470226436112) (lf 57728185999399) (lf 57728185999399)) (node (lf 860241) (lf 9150449847353957941294) (lf 860241) (lf 860241)) (node (lf 68727060930637) (lf 108864469794886) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 107212047581200) (lf 8707809048879858073636) (lf 1187857)) (node (lf 131403384971407) (lf 864783491727163416) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 9150539925943575281722) (lf 5436448785) (lf 5436448785)) (node (lf 112434676543674628493180980) (lf 7231889363602151653384) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 1116999920441557020) (lf 990899676335603760) (lf 14429905047)) (node (lf 135802102669479) (lf 1117010363385823256) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254360342726) (lf 74773166424072) (lf 135254360342726) (lf 135254360342726)) (node (lf 14020102025499227553884) (lf 6567779557548658819084) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 855771900466610318) (lf 113260637044812) (lf 8117477227315245695044) (lf 855771900466610318)) (node (lf 16913006748) (lf 837761893560385576) (lf 16913006748) (lf 16913006748)) (node (lf 1892581) (lf 945846088077295652) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 9002956940865608237068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92368171745412) (lf 3293523) (lf 765702103586127908) (lf 92368171745412)) (node (lf 101716168335525) (lf 954842291477315600) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173196812426) (lf 9298239972726016966702) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 134153237332072) (lf 16175194347) (lf 16175194347))) (node (node (lf 114909770817677) (lf 927848735286345744) (lf 9003074048749571244070) (lf 114909770817677)) (node (lf 62125695688721) (lf 963865983540641816) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361377491) (lf 9150566950839874437184) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 1098953083654111240) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 95668450787374) (lf 1062963868517138480) (lf 14698127515)) (node (lf 35737953558569) (lf 9297915703657241051164) (lf 35737953558569) (lf 35737953558569)) (node (lf 104575551798932480008470554) (lf 860280996711710732) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 6789167508031340363788) (lf 1056879) (lf 1056879))) (node (node (lf 352291) (lf 1117005970372755534) (lf 8707800060372300988486) (lf 352291)) (node (lf 106115624272032) (lf 837761894768394280) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 860288695306485802) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 9002749779680795328532) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1204357) (lf 3375405) (lf 6567806583544469602324) (lf 1204357)) (node (lf 1466531) (lf 1135023667417153620) (lf 8707800062571324244042) (lf 1466531)) (node (lf 680003) (lf 7896071247040891846696) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1098983323848310826) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3539291) (lf 882795691481890852) (lf 2885787659)) (node (lf 101166412513444) (lf 7822239221555506102288) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132458688581) (lf 1080963973643681844) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 6272523563778688778248) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233932) (lf 981874338628845584) (lf 93465468076074) (lf 936836693155233932)) (node (lf 7583834161) (lf 105557411659800) (lf 7583834161) (lf 7583834161)) (node (lf 8929206034056095482002) (lf 981897974504865868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 9002812823478508863496) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 95668450983982) (lf 120953259130928) (lf 8043618171440365453450)) (node (lf 66524279136281) (lf 8855220867485170778140) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 860288693293219852) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 8707628891700623392780) (lf 974959) (lf 974959)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1098959680723877908) (lf 1409392645)) (node (lf 30239724199943) (lf 837748699420622864) (lf 30239724199943) (lf 30239724199943)) (node (lf 5302181895) (lf 9150539916047970631720) (lf 5302181895) (lf 5302181895)) (node (lf 6912794663) (lf 860288695843356722) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946296333) (lf 3482023) (lf 7231952429390097743908) (lf 1946296333)) (node (lf 1053937981793255562) (lf 1116971880478769168) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344827939109294114947084) (lf 963886874261880884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175186156) (lf 7231790284410349322248) (lf 16175186156) (lf 16175186156))) (node (node (lf 7748434236364146507923) (lf 107215269134360) (lf 8707755008982864412714) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 1116994970222805016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5704818709) (lf 7896161339924160348238) (lf 5704818709) (lf 5704818709)) (node (lf 113643749955258445950943288) (lf 891787499989942280) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 113262784528436) (lf 8707854092572713254962) (lf 88521223348365)) (node (lf 1116998273120780456) (lf 927827290380402716) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51132995575837) (lf 860285395295158292) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969217) (lf 9002812825677532119052) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 8707754996888236507156) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 9150287701274697891856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094343) (lf 7822239238048180518958) (lf 7047094343) (lf 7047094343)) (node (lf 16040960235) (lf 945863680263340100) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723147) (lf 3391869) (lf 891802893152731172) (lf 5301723147)) (node (lf 1351139264657915916) (lf 85765396856856) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1071971074416656526) (lf 981884780365316150) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16309182643) (lf 8707601867903835865096) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747794) (lf 878294296783290396) (lf 891813885987192880) (lf 116558702747794)) (node (lf 11363716797751741415444) (lf 963883575726948376) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1098999269653364932) (lf 9150666044325327929434) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315707) (lf 666609713886167052) (lf 16846315707) (lf 16846315707))) (node (node (lf 778255) (lf 878307492936286266) (lf 8707773031077955321912) (lf 778255)) (node (lf 102816351084699) (lf 9298275991627431346204) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 860280998322323492) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 7453376395475658784780) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1677795333) (lf 3391821) (lf 6567788577942053109796) (lf 1677795333)) (node (lf 31338833158153) (lf 7084333429808762830864) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033081294923) (lf 1116988373153185838) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091621) (lf 111057654505546) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398537) (lf 878297594512916496) (lf 1098968476817358884) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 981877083783626776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178595473) (lf 1080969471202000960) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028069) (lf 9002776794681489833992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825410069) (lf 878301994170105896) (lf 990900775847247920) (lf 3825410069)) (node (lf 135801968320663) (lf 1117024657037197336) (lf 135801968320663) (lf 135801968320663)) (node (lf 712789) (lf 891787499385962504) (lf 712789) (lf 712789)) (node (lf 16980599029) (lf 7674584201973245181964) (lf 16980599029) (lf 16980599029))) (node (node (lf 2214797329) (lf 119857706909772) (lf 8117513256112264724548) (lf 2214797329)) (node (lf 1581247) (lf 963862685005807656) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1062939679261450276) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 6272631656766815633428) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 8707628896098669903892) (lf 1204359)) (node (lf 6778429477) (lf 1080983770423492698) (lf 9003074068540780544074) (lf 6778429477)) (node (lf 1728707) (lf 9298023796645367906344) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 107758515421232) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3293533) (lf 990882084149395492) (lf 10403029131)) (node (lf 101166412497032) (lf 8855274904083629555728) (lf 101166412497032) (lf 101166412497032)) (node (lf 51132458688525) (lf 105558217064500) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 7305541231908302716936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 1116982327450206224) (lf 7231952432688632627242) (lf 3422724115)) (node (lf 62125695639569) (lf 119852807651352) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433491) (lf 981901273039798348) (lf 7852433491) (lf 7852433491)) (node (lf 16577880279) (lf 8117396129536604045320) (lf 16577880279) (lf 16577880279))) (node (node (lf 10477894764999764770828) (lf 1080959579020197934) (lf 134148204068912) (lf 10477894764999764770828)) (node (lf 31339638497305) (lf 954848888547082268) (lf 31339638497305) (lf 31339638497305)) (node (lf 990912328639266970) (lf 945860934504169484) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056439) (lf 882782497342357516) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 7674647256766074994708) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 954842291477086224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 9298122875837170237480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 105015306682418) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3277173) (lf 828752498369429540) (lf 86321394720907)) (node (lf 3288686605) (lf 9150512881256066826256) (lf 3288686605) (lf 3288686605)) (node (lf 100948774286038799349235726) (lf 1135023662652096564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 9002677715489687502856) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 113262784528408) (lf 9002956957358282653738) (lf 46731190542357)) (node (lf 31339638579221) (lf 963875879145439256) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 9298113889528636407886) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905708437688) (lf 9002920909869565952008) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537312397) (lf 119859854393396) (lf 7305793459875714990136) (lf 10537312397)) (node (lf 136352328261800) (lf 1080949679992700956) (lf 136352328261800) (lf 136352328261800)) (node (lf 12839352759550854397980) (lf 891794096455729172) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3227907) (lf 7674674273965792755724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 936830093333495828) (lf 9597689991)) (node (lf 31338833174565) (lf 7084306408210998558736) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047012361) (lf 8855274920576303972398) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 107759119622212) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3506557) (lf 909817291662245924) (lf 9731956871)) (node (lf 91276186993368266130636814) (lf 954848888546885656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465229) (lf 9150539923744552026166) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 6567788562548890320904) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 878301993364799516) (lf 101162049536048) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 963886874261880856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 666607518017028104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 8117234002149041668108) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 927848738507571264) (lf 8707854095871248138296) (lf 1319055)) (node (lf 16980074653) (lf 7600842277067709333544) (lf 16980074653) (lf 16980074653)) (node (lf 1802448) (lf 882795693293994020) (lf 1802448) (lf 1802448)) (node (lf 3293461) (lf 7674755338759085572108) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2751668233) (lf 3359055) (lf 765702099828031524) (lf 2751668233)) (node (lf 57728186064937) (lf 8043564121643404345360) (lf 57728186064937) (lf 57728186064937)) (node (lf 99740291179273090748661770) (lf 8043735274921919152174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554573168874) (lf 114356189388880) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 82209907429036952849072136) (lf 878301992559493136) (lf 882796790993518630) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 95661001654296) (lf 3288719377) (lf 3288719377)) (node (lf 102158438020456222141603906) (lf 8855365002464456196160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 891787497708060680) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959660571) (lf 927833893154439208) (lf 990902974870536240) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 756690502795198492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991317) (lf 990866691188293640) (lf 991317) (lf 991317)) (node (lf 139104664527069) (lf 8707601870102859120652) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953329821) (lf 138549404860492) (lf 8707854102468317904964) (lf 12953329821)) (node (lf 1581121) (lf 1134999473396023336) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 860288695038050342) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 7231862348601457147924) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3440943) (lf 882786895388868628) (lf 1335435)) (node (lf 125355601207458) (lf 1117024662070427760) (lf 1062970465587101788) (lf 125355601207458)) (node (lf 125358554259650) (lf 1116985074618302504) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676901) (lf 115455096930352) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3260771) (lf 6789203550022498926628) (lf 11476885643)) (node (lf 7181131819) (lf 7822284257551779889168) (lf 7181131819) (lf 7181131819)) (node (lf 44535388872717) (lf 116553870311476) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 630578721601978376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 107212852920344) (lf 8707691958588081111082) (lf 10403094675)) (node (lf 32439284441139) (lf 864791188308672536) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 981902372551442508) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 7305793433487435923464) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164980977407000588) (lf 1135002774548742190) (lf 7748461271151486107698) (lf 10478164980977407000588)) (node (lf 66524816023593) (lf 819740899189112860) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 1062926485121916940) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 945832893065068556) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 7231952420594004721684) (lf 11074084997)) (node (lf 127005338443943) (lf 1134986279256260624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 9150666016837537234984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 945860937456959544) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79174300680324) (lf 3375481) (lf 7453367401470543560740) (lf 79174300680324)) (node (lf 7315218445) (lf 8043744265628499492880) (lf 7315218445) (lf 7315218445)) (node (lf 131405666967755) (lf 1135039055815114804) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 6567779555349635563528) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980732527781374738436) (lf 117658683621400) (lf 828760191729549360) (lf 83418980732527781374738436)) (node (lf 64324987412501) (lf 113254932774936) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785941) (lf 9150548947436481200212) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 8707854069482969071624) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117288054694580748428) (lf 138551552344116) (lf 8117450199120411656248) (lf 8117288054694580748428)) (node (lf 11585104751532957909018) (lf 7896134290838605381660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853149) (lf 945837291984273428) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 9002839847275296391180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 9002956945263654748180) (lf 11208351879)) (node (lf 26940786663433) (lf 7895963147455695224848) (lf 26940786663433) (lf 26940786663433)) (node (lf 860229) (lf 7822284274044454305838) (lf 860229) (lf 860229)) (node (lf 15772246187) (lf 909835982755938374) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3408255) (lf 9002947946860493013028) (lf 11745222791)) (node (lf 91277957943849737030778894) (lf 783718697226534936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465169) (lf 1080966172667117626) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 765686706665242632) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 954870333855924252) (lf 909834881834975280) (lf 14429642899)) (node (lf 101717107957911) (lf 1135023662652096536) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 860280996443275272) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 6125057699778824273932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 891820485338775620) (lf 1564827)) (node (lf 138551351525532) (lf 9150368779262130241576) (lf 138551351525532) (lf 138551351525532)) (node (lf 942181) (lf 909817291058266148) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 9002920912068589207564) (lf 3490073) (lf 3490073)))) (node (node (node (lf 756683911430455428) (lf 3162451) (lf 7305676355290286866468) (lf 756683911430455428)) (node (lf 89464347826477860678582308) (lf 819734300642934800) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1053962173398212802) (lf 9150548926545760272430) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 120953259155548) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697059465) (lf 89619861962768) (lf 828753597881057318) (lf 114908697059465)) (node (lf 62125695688745) (lf 95662612267032) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605092925651) (lf 9150539929242110165056) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 990866690986606600) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537361555) (lf 1116999921246863400) (lf 945870276460675120) (lf 10537361555)) (node (lf 31339772813353) (lf 8043537106642709839900) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 860268902083624972) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703836) (lf 8707610877302113878028) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1581217) (lf 963883583041880142) (lf 909835983359918150) (lf 1581217)) (node (lf 11806492703664705503264) (lf 8043600163634562908200) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990819) (lf 1098983323579875366) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 8117306064141126238228) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 945837291111579668) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 756683904919994384) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276495052932) (lf 8855364989270316662824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008066820014244) (lf 129755190755376) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155085) (lf 3375473) (lf 7674647265562168016932) (lf 1155085)) (node (lf 129205167055019) (lf 9298023783451228373008) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 138546787221556) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991998988336) (lf 6272559592575707807752) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 107214061027352) (lf 882798992432857130) (lf 14161207443)) (node (lf 102816619585683) (lf 1116992771199516696) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820741) (lf 1117012562409111628) (lf 6241820741) (lf 6241820741)) (node (lf 8121131113) (lf 882780300735184904) (lf 8121131113) (lf 8121131113))) (node (node (lf 121506572230805) (lf 107215269134388) (lf 8707755013380910923826) (lf 121506572230805)) (node (lf 136902151184567) (lf 864776895462899740) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605901) (lf 860278798225293332) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 1098955282677366796) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 7748515297854340235284) (lf 13221601413)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 127005875364007) (lf 127005875364007)) (node (lf 581701) (lf 864786790262145070) (lf 581701) (lf 581701)) (node (lf 7449976939) (lf 909834889686761540) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3473785) (lf 882795693897973796) (lf 1171471)) (node (lf 7315169293) (lf 9298239956233342550032) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717255) (lf 7822284278442500816950) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 7453223270889304653832) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 131954482479128) (lf 97863514603568) (lf 117108525670547)) (node (lf 64324987297813) (lf 131948912148504) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 9298276022413756923988) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599019) (lf 9003074032256896827400) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 981891933365026870) (lf 7674737348549831868472) (lf 778273)) (node (lf 16845856947) (lf 8043744272225569259548) (lf 16845856947) (lf 16845856947)) (node (lf 16980353237) (lf 81370840555540) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 8117450174931155845132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 1098959680724336660) (lf 13356032135)) (node (lf 57727112241161) (lf 9297915697060171284496) (lf 57727112241161) (lf 57727112241161)) (node (lf 663561) (lf 9298023799943902789678) (lf 663561) (lf 663561)) (node (lf 8389533805) (lf 108858631249990) (lf 8389533805) (lf 8389533805))) (node (node (lf 26939175854093) (lf 734172510832263184) (lf 9002956954059747770404) (lf 26939175854093)) (node (lf 131403384938639) (lf 92364077334552) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 9150666026733141884986) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187076642734132) (lf 7305676339897124077576) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 963870385950048390) (lf 1135014318951071772) (lf 107759119401008) (lf 963870385950048390)) (node (lf 135802102669463) (lf 1135024762163740696) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211594469526) (lf 860288693024784392) (lf 118211594469526) (lf 118211594469526)) (node (lf 14020088513050675347548) (lf 6789140486433576091660) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1318945) (lf 116553870311459) (lf 8707773037675025088580) (lf 1318945)) (node (lf 532543) (lf 864783491727261736) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 990896932388569124) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 8707854071681992327180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92368641532038) (lf 3342675) (lf 8707628904894762926116) (lf 92368641532038)) (node (lf 92919941079177) (lf 1080943082922737680) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 9298276001523035996206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 134148204068959) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817673) (lf 954852740864573456) (lf 828755793683021866) (lf 114909770817673)) (node (lf 4362477609) (lf 1080959575597105176) (lf 4362477609) (lf 4362477609)) (node (lf 8929206034056162730178) (lf 9150666030031676768320) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 7231925392399170682888) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 819750800632234030) (lf 1098992666072973360) (lf 12550627475)) (node (lf 35737953558553) (lf 783712100559470620) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 76970042195980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 7231889365801174908940) (lf 1056863) (lf 1056863))) (node (node (lf 417827) (lf 963886881576763476) (lf 8707809067571555745862) (lf 417827)) (node (lf 1597507) (lf 8855274917277769089064) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 882810541734133802) (lf 7315726437) (lf 7315726437)) (node (lf 3375401) (lf 747678905225494548) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p36590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcaa192c20706490ca6103832885570814155443b881610ea21bc40b086d10ce2058432886b102c21a447b881a11ea23ec40d08f914162078504a65b102c996531b8c2e4ae2980c205260117e62fc931a8433186c10c5299840e4a6293dc3eb24f52176021885ca69702a464e53498d061aaa3eac8bd0fa90b9612082470c560b929a3c5ab19394d1608d814aa6870b8406b934181a201da99fc5e90de1200645e8800906322f4418533d80ae077299dd3370db54ce634186a6a66f216445847ff90261ffa99ac7cf11614cce30a841ea663199433385faa65f1e6c16f81dca65b017c318843aa657035c06a801ea653002c2f1887aa64f16fc2e8532586020c0c54d53238a1e14a4292903e8a07103c281532187da03449305313840200dc98585dd10f542ee0f2816f03251f8e42887e29feb3fd485d8fef0a2e42f220ec03908392fc633f867d0bf522ee45e88ba962f2c5c5f88add07022b6a5f8c399070e2fc258bc39b070a0e5c58b4fd78912128c7eb52d58c3a4b528f5d0450a2247aa281c6c70a05330e6619312a63f103c204854c8a070494281531d92ee25040348910a63717ac0098246a63300dc98bc05300ed201642188049987330c1ca837f17f5330e606838319854c56022841ea6272c7c575837d16654c4608d8504a61f002c0098076a61b4c24985c053048d4c26317862b0f350c6e0ff831aa1b30bf462e4ff5a1b23fd42898ff6a1b314b428d90d8a60f103c281530581860b52981c5db04621eec44d53018cae026c15452ff8f3a1b3c3ad42e787da0b9a10dc2010c36086a97ec2e325f71a2c34385faa5f32b4c0538a34a5eb05a40b28f489fa332d465992cb19713efe7e892f51f7e12247ef52f59fa24bd42438fc2a5ef080413e836d04914bd62468fd19faa3f4424f8fbaa5e740540b28eeaa5e33b6c0b29008a5df48cc97792f119020e6464452f186fe0e1c64a52efa4662c4c5828381160d4bb60208142a5d71e3c39852e9a1de097c8af52e787d21ae435e83c8a3df123c24591eea5cb00ac97152db84024b6a971c609082521664488858a5c3186c37847cf91221f3a96fc03d04294b761cd86daa5b700f410d52d98c261dc437852d790b61f4642187d0a5ab011443d52d38bce17a43a652d18bbe17843a64fcf8c623f3a967c13503254b3633c83e505fa030c16952cb8f3e1cdc32e859f0eba1a7c964c8c711922282963c0d1020d4b1633c865f0d3d4b0e3d083f4a5834ac43cd520783ea481a92bc1650a5204e2410c6b30a52043c36e92570639042e4608820820b042c0e78104a57f059480b42198402010410c52bd83ee1752081c0d302050d461f18350a577102c02c80d908754ae601e887aa56f19cc00f817703b94ad6422881391aa204a959cfe904a23ffa3edc8c90fb54ac639f873d0bf548e60f9920781a2042205ec64f0d1d02e605c8005017909161018244a3b7024c23d4fcf840648e21fec3e7073e0ff27decfcf23ca3ef48ed4fcf9f9e122c2448fd89f9f481c2518fcea55f0f9c1fe52ad838603b2955c1710afd3ef624884891f79494e06c9252a553024c23e52a78e8a13ec2c852a587c6087c33c82d5038a0d4a951c03b24b2007a950c73b02ea0eda94fc67d0f354a762e085d08837010c20d529b83ee0ff294cc6c7024a0c9a94bc0d103e6040294ac6b70bf61c2437a5293872a0e0c65e48c38c0a08423dec7ef11861ef2948c6830d514a3e01d8142a5170464945528d83121712945c03b035e050a944c7430f354a1e0da80baa50b1dd433752838bc6177421b52818782077293fc1ab01f202ca93ec1a103b949ee38b815d06d949e62f285e107760ca242fc85f1182214a93bc00d000a01e293ac60d005e14c420952738a3a044409d52718e2e05742b0526f880e1ac408884f2a4db231c46487c0a4d704ec934c7f10f9b22743e65267807e106a932c6810d51498e0e781cd05ce1e541b752618d060b9a0a6c7410b21051e0a68007028d497e92f82bb05723a6292fce85057a3b1a040c091016501fe040800300fd496e206925aa4bb49640a1525b8cae026c23d5259822e04540ee52579042230445652558812185420d52538d1a131a928c3ed05c9493e34684caa38b081c8e247fd8ce607723ddc7bb0ff94926460885e90f7080410c4869914e21a242ec40924911ece3d9887a8f5b1eb442e524d8e3e3e7a925c61d248d1fe646187f8a49318642a2841c85c30fb417048658812106a3dbc7b710c91fde46087f6a48f080410d47c5914e1f12922c1ed016206da339c15702b6007a337c6730bbe19ba921c15902aa007a920c741247f05f42c8523d81860be4077523b8cc602ac253523980be091a91bc83911aa23121fbc3df07ed48d608c83268df301cc03a801e8de71be42f086f2a46748c4919839306f62c5a919d23119860de45995231871a0dd41c58b1ea2133e1c7bc82bf22113e1e15d82b9055a3e1a917cf5b21260adc837522da1d2425415e8f70a4570afc15d8f9ea38b046435e8326a36346c48db848b238946c624784a12361471e91591c7094646c2915c491091646ea914c52b0a264732913c3550751489610185e9064209224c8c99113ae23d417e8984932348944c882f91219489617d831111cd488e02b922180b6077290fc2fb062229ca90ec03f083d486e286851f20a9) (ReplayFast.packedGroup 6 0x22a443588a1113a129c5c981f10cde42b43ae8783271e3f42253ccb5197219743cf84db0b561d7439a87830e723f446468185015a12a425393958822119465685b30b254e4e0f293918f4e0fda9c7c5b723114e363c1869ea71702fc0688c450cf20a4c169538987ee03bc9aec7c7109915ee2bd938526b94e1e0689250a70b170c9af5383806e21ea9c0c0d126cd4dfe06284b09def423c9618ef6a6fb2294350537b82de06529bcc7410b254dde33b842309654dbe42788aaa6bb2e4c2bd8bed16264d749b98a81060201a42cb81e126ee07dc64a936f109a1f1c9a585cea6ef4c9c65685a719394dce2cb937183ea17429aecb1326e601fc5408bed00de15ec9b8935d1ded4dc65898b930b7e051c656812f26e14dd6056866105914dce0fa8bed0af64dcc2e984e9196a18e41819186a6e716fc9ac47d38fb61f4a9b8ca811726327405480b906023d1a9b7c39506160fc29b6c1f50ba94dae3eb884c8af715ec2cb934726bf07c42e852ab83860ee292bc6712671200e986807a8af74d1c0f88bed16264d1c65c9257192a0ebc3d0839503d222d44268847108622742bd92df16262fb41ca806f2556382c775880300fd4aae18582f326ae2a049638c44a4af4d1c1f38bed162601bc95783730756495c4018a8100fe4aac77b92d50b823bb465684111939200e5f68b1300de4d1c65c88030ba606d40d285c1020a4c346568c9d00fa104401b8039210d495e1f3830124ae0bac540835b188a4d7c068927d269d4d2e266934aa68f4d1c1ee536990de1efa9b3c68324a14d963469250a68f4cbc9a383aea6af0c341858cb509d22a029a5d34b01e10b5633d82d4900713a42728cb5194a32743cf86390cba19dc13d869b100622aa9a3c3fb172632e49a39356a6c303bc97e86a0a6af2fb465c936116262e4c2ea85d126b2133403781e10b6632cc64e81710e6e4d5c54080a9032a03c49b1c7c50fbd4d865f6935d150217549afc4e9060632d29aec30117d94d6e3d98856a6b315c46565357899a13a42728cb5194a1e7c31c865d0cee1a64964875ca6ab227444c535384be4242997c3e7253542b62cb85d08af732e485681b50b6e06cc2e08f5f19663fb43798cad193a1cdc859875d0a3a12442bd532583de4aba986c04f00a207723dac7b50fd14aae76181b525563a12982c0ed0d3e4bf63e488aaa5ef003403b52e58e6e229a971c0c501dd4b1634086aaa58700dc10a52ab81563272952ce891df60adc76b529f9f36463415b9106a4ff197c0538f9ca4c71a0c171525785d60c0c1808c45196a4c84540523d824a1b1c19451ef87da4cba8f5d2f704890b9610182e499870fb497e4b1784064c32410c1ff1041236617b92a491af4c8c8f548d58046495a469c79f2589232617f9324918f12448f748c389464b9239fc73f253d23061f29304917b2c5c66148b587be4b0a457c40125c5229e2e392aa91270744931489183f2230a442c03324fd0fe61ef83f885a70f94169429b83fa0a6a428c1eb24790d4e1f18352846307ec118422f83f608ba16ac3e505a90b3e1f282ce88df1014237434f87c60d3a1a6c3e306990ed61f083b485af0f9416b42d187ca0b42108c1f904210c760ff831c87eb0f7c1fa43f387be0fca1f8c3df07e1104e200841289e3101c278442f880610ba277c40709dd15f62e3857c8aff171c2bf44b18b9612c22bdc5c70af51f9e42887e6909f2144427483790a220da40dc8511035204642888109007214440147c990a21f220e4c89303911f8644987e090d7224c4354873912621ca421c89311091f1e44987c68faf224c3eb4001908600023fac8430fe9209642188248f6b22443da488f9122223a43ec89110f9229645388a490e3229c4384819914e2062406c8a7101920ae45e882a913b232446348679192219a41dc8c9107520a6464882890132324404489791aa225a3dcc8d50f71220646a888090df2354437483991aa20e2416c8d51059226e44e88ae911b2274446488b916a222a430c8b510c1207e45a881e912b230444a47a991821ea243bc8c110ed1e3646c878c9133235c3c6489791a61e322edc8970bb5225644a85da8fd7226c2ed47e99132176a0e4c7e903911f9e3f581c88fcb1f9c0e447b98fca0722000c7b900011ed63da80008f631ec400047af8f5e00023d5c7ab00011ea63d48000a6a3010c2a0841e87670f841d943b787c20eda1dcc3e1077112be2e584ae8967172c259446d880a11b2238c40508e111ae202846a89e7101c279521b8a4e486a999c40926654c4e13f9312883b102420e531984fe4c62985c20326154876204921ca62b102498a5311881e4c4296fc20125bd4d3e0f992c6a55310349545275880249d294ec1f125394d3602a9282a5430f8495051db881a476a20dc4090835499e2049266a4c30fb493052418b7a4902171c3ed05c50ba61f682e8842b080410a42178402085a151c20505450a9e10282a6854b081415244198812106220fc409083d105e204841688ff103423f4479881a11e223bc40d08ed48d6103923486d70fac1b5436f87d60dba1b8c3eb06e113fe20784fe87930fa41e442478406091a121c203048509261018248855308141544323840e0c8a193c207064d141e20785068a03103c28042418406090221cc40b08710da61f5836886db0fac1b6432b840e)) (q (ReplayFast.packedGroup 6 0x1f743ec81470faa05ac07087b91fbe16cc0b88d46a8471b142c85421806a01e2a0fc2e1053a490aa0ed30d00f1506e18f932aa8330c5c9505417862e0eda382c1530e0920de08c83228f1b05742b147058b920f84382831706a220dc3c64c6b818a030c635541585ce08d411e83aaa8274cac173458f881e10342c75411a1064e748a0540f81b20b9aa06c70506a13bde2538c3700d2082c1808ef6a817003c0a154098fce21d23e1c7c302d5501e1ce92aea80b4d5c0ca47d382d61f4c0cc54038e6e2aeaa00c03b01014ffe11982e305c21e540ec836ea7fb0c941918121254d4d9606c9364a7f707c42e953f9806a4c3400f4803806a200a9fbc1d502114fd601c8418a7e7195c26353f18c5a10e29f7c5df0bde1bd29f6c61b042d4fae2ef82a6a7d300dc9f3c617248d4f9609781908aff210c2bf53e387ee06549f0c7e110994f7e06280eca7bb3bcc8ac845b22f54f6e32e8cb4a7b305dc0bc86f8a7af02c495b53d582ee05e400f486d8f9221b297ec63900da1a7497e80f0a7a7227c34f53d18c7201b49b04b938f422e4a9e7cf991f1e121c7c953b5891645829d7c70f0f354ea6233939f8cf612c29acc6c10f354d2e33d82d2a52301049234d7f80aa01e265cccb90942123c8ab4cb9a2ba122c8b74cb5818619e49824cb38f420fda656c16f0e720ee2652c64d054932763d08c9587ee1d74646c89d108d2e4e0f5830501564ee2589c1f10ba606d49a744a7894e2c4c0f885d1094e17049ac4a818b6e1742354c06b01dd129e65c84a703ea327454084db099a32d42e987750d512a0665c84a703ea2a0465a84e90ba61dd43564a81972632e42538c9d015a07d43308a810ba61dd42df8fd9195a10448f28c89807e1062540c4a7193a19845c984e5194a19dc5408c95060e31163d393ae9503129c2728ca5197232745c980ad03ea0f346468b1303c217440b785970b6a065465987d911024f123bec2e105ce1a1c15444a79502129c26e8c9c894f32e45c98a81014e129c9a58cb50efa0c141778c95188a0f9c1e681f7191a0f8464485d30eea4a423bed34b196a32e45c98a81014e078c2538c9d01723e546bf8d8109c6329406280ed0f7e1f14437884b191232541e983f70e861df4258846508ce32cc2da939e991307dc94d8b13073a4ea40a88c88a69732e45408c9d0cc24ed43ba934b279b07dc2e847c38faa1f0a9a5d34b19294f2e0e193b8a793204c3df53c78b6a17429e2c73b08ce15fa9e0c0cb09654ede26685cea6972e4c2e78311272621343e381e5269601ac589537f8e9616529a3c67726fd3e0e06284b3089e1a8265cd3471726129c64e8cb907ba0f6c05683e703ee4a6c1ce8b13191205441f18f83150202e49d48f9505de4d2462253a983c2138c9db8ca50f7e172c06287b902e215c465993a90ba13e0e64e8b93015a13a435693c101a2033406786ab0cfa19fc33882a70492185c14480f31ece3e0c1568f94a787001c19353c1820e042403a80bb0d5600540c180910f2219f41e48671277f178419353bd85f2030c9dc53bb807602d29dcc3f726ba03b29dbc4e3194a01ac06280e8a76319e417d93ae9973327465c8cb50cba4d1c5c984a707ba19bc1ed80ad03ee4abc1ce93b5276245f47ec82f1188a481c0688075050202ec14e82e0a76b32745c980ad150202e41848f9ca76332745c984e5194a4e2c659874b030a4ec42c9859124b64ece94c83c8a7632c4c2d99358a75f4e4c9d6d36f0d3d4e2e32e879f0b5605c439b84670eba4e2c2bf53a191021f629cfc1850b254d5e3f188d0a68f327426d93a119691aa626686a90d02133c65252ad857e3e0a786c19526c603b2658c31f06d12fb602982448af74ab40ca44a7894e2fb42bd939f268e4eb464a8cb126ae2a040368f0ca6af32545f6936d196313a42719357193a2a04652806d03d6031407787bf0f8a204c437884b07e20fdc1be824f0efa322446084b109660fac622846708461a0c6598cb10e821c5c3cd53ada57a4d1c1e88b93079a32340b781f7273e129c5f684e9193a2a04056830103c601b407887c10fb64e268568194a68f32e49c493a5268d3c3658983af00fe0e5478653958c2a105a9c4d39f094e2fb427484e31502329403680c5272a32543d0935703d64e229d5d35d07ed4e565f6939f094e32742748a8109c632940629395172607c403683cb191a198c05583010e7203ac3e0889d0ba2165c0da81b30b821d7c7a3852919594e5603685ab03c602a407487c10fb6219c0ca816d02e205bc6598c8d0e96198c91d939509514ea62d98caca74f07c42e185d2a73f4e7c64e53a583e217529cfc4cd273e129a9d1c4cd25794e86266939f899e4b14652539d8c2e085a9cdc17d0b254e6633b84b0a72f18c421c538f8e6e15fa9c5c843119d4aae0c283d291a71ce446986790526227c409883925560b4a7e8c1850e96164a351c7950ac5129e25386a3270a2e4a351cbed196a0c0c31c8c9d09b61a8c64a939310962294330869c8d472fb465a83030c72327426d8661015a1a7445487c70d462a040f1806d01e11a8e1e68c8d17da32d41818c9d0cc218e426d869d114220241628293188a0a4444f881327164944343868d231a3e6c3ba866d23b6461c30a9171090e457a34ec6a30efa1a72253cc9d17da32d426d863919720c0c32e879f0d46) (q (ReplayFast.packedGroup 6 0x10e2a53c775036a0f62a52c71f0a521b6a99ac6190a7e4872195c3e907d60494363832aa5bb192c3344df799fe0e1c6604df589ce04226f7c3e907da37b26f5c3e907da32926e2c38106fe37121c2c6b3021e0e1418d882302161f3c45692dd02710e161c183851b8b04e499a86da9af706bc1e9420d9bee37bc1068dc5294635ec3c983e907ce4b6c1e9861b036a1dda6bdcdeb1bde37d415e8d7aa9470fa41f383d49bdf0fa41f383d5041a37bc6e254a18d7a0c926f7d49b07d207440eb83e70eea37baa4dc61725b537de6fb83e907ce0f4a6fbcdf707d208346e280410f260f9c923861703661ddc1ea4df7841a37146f9c041043537c61f383a8841b37cc10684571be137be0db83d29aab1c7c253420d841a08246aa82889bdb02441514d55807235544324d9f827249a44484d559bd6185415d8df495b71ad408984f0841b08346f6949b15b5320644d87f0841b08346e283eb07ce529456dc3eb294e0f9c6408bdb07da2b6a582c74f03120f5a106d4a707d60fb41f38b05293e37b496a8df1041a529c1f583e71bee35546cf94b3005e14c46f78c810d660c6c411810b0f9e22b409c86db07325282a4fc3e907d60c9419185e1000e21ea6f7d49b066e37b26aacdf707d20fac1f38837295637b41988def29520e9a106c20d1bee183c30694b8841b35546e28611041a37c442e8d9e9aab529c1f583ed07ce2c16a518c8117b62b6ea4f8c3c841b52f46aa94a707d6059456d820d160952f62fe93831b8a18446f894bb80722192a5ccdc525aa37c2a53c3eb07ce0e94a53441d8c321072a5bc6b30db552d63b883d4a9670fa41f5810d021e0c8c6f654b18d764c42a53d4a707ce37bca57d4af06fa0e0c58354af95b20dfc5ef54ad87d60f9c1d254ab9bee0fac1f38df32952129c1d387211bdd52a63cb872aa94f0fac3cb83e7293637b4a538dc5294637dc1988def0e560e9aa53d49b1bda0fac1f394a5865a5282a51d49b1bda0fac1f382191b3e0cbca50c3a51bdd527e1798deaa93b00dc30d887aa9370fa41f58325064620dc2f086bd000e367c43d8df7067e3712a4cc3eb07da014c12054278cf2509aa4bc4e30ba952561f08739112d524e4168844a9231e9c0f583112771523e102820305c54d663629358a91b1bfc18b837b069d522e39c875ca91302a40f18194a90f1864933548583ea13a42e954838dca1bb497d548189ca1752a3fc1f509d21752a3ec5d5039e131aa3dc64d0cd14e7e065939ea8f31e5435347bd8f7a0842a3bc1850e961642a3ac6e90e5d51ce06680cf003d51c69ae83f8a8df07dc2e9546d8e2a0dc2a35c4eb0ba951a60f9946787464abaa32c3cb0ef9518e418883ca8c320ec44c545fa31a3cec13190e4a8bb099c848545ba8b651748578263229d5176138826b2109516e7758f1104ca3ae2951c091040a4a8aa2cc0910175515e7898165207551561c381510dfe0d4aa29d453057e0af484854539f360aec7b65451a8a23e3415d8f5ea8a30afc15e9084a89f3ed415c90b0a89b43948c682b91fc1512ea2591d10e464862a25c71f0e4a474aa24c6351875511e32f8760a3bb05742b241239f7e231c8ee84a32415047e091811f03b9511601c807ca87b50f43308b68a8870af4871544189ea1572a1fc661168550f6331865f167d50ee0568bc4a873000c00680baa86b07a4a1a543783e217042e954358f420e2c1fa529b87d60e7494d54338f421cdc2cf8c94a8630fa40bd81dc85d308cc17453f3854e1a149f9540d856637220a9c153281906a60d49258a81f02449edc64d054d4f4e26686aca34f204c42283f8a15b05c42ce92ce9def078c3cf80a927b5365644b93d28af7078c3e387e10af533f606b823d05cd038e01980b281c313d42b040df82de0f840f180e1031e037c07187e50faa05aa070c7dd0fb21f543dc80e102d50606856818106452a066ca874f094e2a0477b8ce90cba503c8d385970b3e33f40be94310e96164c2c8866f01563e740d78093204a02dc01e803321260ce4105833322a230348a0929906aa0a22a18cd9515023bdc3a783d4a85f184c3785429809608c28d3d1a719d1508e3379188a81f0c24540540389d64ff6346940ea15b4a64a1183249def0f2c77b8309215a469a950c6550551469e32e874f0cde46240da94289def0f9c3a784a719b23bdc2cb929b0cde0c2432f91a719960c5c8a08323000e00540bb8119016e06da8d3c4a7073a305c5a0820b00d2424c9618efa9def1d3c253866f0612197c8c485c10de6344c36a91909503365467f83cb1a462a042d2929d1a752a062538cdf07ce4a6c3a7866f1a46198c0558ef719a20c5c1b9873916ce0544540875d0ebe1dec36a83511a7620bc2e0883b234e4a849fe8d469503231441c92a11502351a77bc39d186e2d9c1808ef7036a3e7293fc1c1077136566ca8a9d19fe0c2454e8ba519fe33a4054865d0e9e50926cac74f094e36543cf927f148e2a9c32e85ab017219bc0568fdf146a04b40f081991ea61f840a388cf0b66500c3ae542d825a07840c9527f9b2a1d3c05c866f061249faa15c7370eb949fe93f8bb10cba50a60558f9ca84f0bf434f5425817219bc7ce4d97866a3bf26cac3e70e9e129c55e8bc51a46078c05485ab25360dcc05c866f0cc6365c6ca8f9d060230dc1ce8b6719a204b40a881991ea6) (ReplayFast.packedGroup 6 0xc404585090c8a322c6c28d77021e0ccc1118d99045249a414c42238d660ccc087820d2972088a645cd4b0116322c6e3855107d20f9ca534cbb88ae36f2645cc8b1bde36cc7024c8b9bde53aa582cdc51b4e0cfc71943a7874e37041998e30874f0e9c15a8da0874f0ccc15a8dfa863336e424f8dc085330fa41f583e70422092c1ea86e9074d08a628483e907d60f9c09d81890451089e04585091a9619147148d891b5637bc6ff8227056a3942114c3d70dd20ea2113c10f066608346e38e550d6653f4111408b9a96022c6c486451c5236ac19983ed044e31046f78dff29de0832111c02d0c1e088c10842279b5614a42918e551b363922045cd4b0c8a022c6bb85270c8a36141138d7d021e0ccc3088031080208341f483eb07da32146458c410632087c10887ed0fea08a2113c10f0666149c10683e907d60fb46428c8b044e3102045c08b0a3e022c2938db91b3614946e1422183ca4f8a045cdef011636846f78dfb06660882111c3e907ce1fcc3f887cf113604ec58286dc84430fb41f38c9118820bb46fc408b8442022c6d38e33067e382410683ed059a3102110c08b05323714110808b055a388a110c10f0c2200c4200820d03f60fa41f686b31bbe084465d82210446087c6268295052e1ed26efc6b3021e1fcc3f887cf1136376e09c85750db50a661568da2844f0a641134dc5866a0ccc6e1408b87d20f9c6e2808b056a0f543b88dc08117022c10683ed056a376c199810f19763104113c611006210040fd821f044e534a65dc3e907d60fb465d8293188d376e1f483e7296a38c26e2cdc51b8e0ad47344dd581f6381a6e3c3e907ce52d26e2c2b51af236ce1568e1e9b3f00cc05d4d798ee235e26c7c1131b1d366e1f483e7036a1dcc1eb4d8f8d6a13ca114c20d03f60fa41f68229044e1fac3d4863d01060aaa6bcc6130c9619c26a5cdcd08ae378a66dc7a507f130f60c483d28d5f06d41e946458c8a1abc6bc832b07d20fac1f683e7064620dc19280150bde1af41558dc707aa376c6e68d9b0a361e4c1f483ed07ce0f4c0da92411bbe153c3bb92a91baa15e466d829318dd1abe1f483eb29960c942f086af25b63662357c3e907d60c8c19285e10bde0fb400a82ab0d5e0434a788d8f041a352c6cf92db1b1235f46c082cd0a6200bc19e83eb07da0f9c61e8dc5187d367e96d8d769a970fa41f583250bc2527c6a592db1b11352e96d8d4b1b0d36463e794e89a970a0c6a5845b1b21363e3228d8f0c1a181c6e68d89293639426c7c64507d20faca798609294237a46cc949b1d01191618a86450c22183c71d46458c8a367c73e8e4529e219146cf8d770656363c0188db3041a52e61268d809c7f003405b4e07806652e26dac0071b53005405a4d9f87d20fac1918d4d800e005405b46459c8a00c4a78832b041a19141b9824f1a9a36d4a658dc31b52146435882110fe2226ca704d4d841a19141278e4500620ce410887f111363534a7d8d9f0bde1af471f8e23055a381aa7dc5311b3e1abca70c6db0e365382a7cc7750ce135361068031049e0ce410887f30f9e0cac6c781110a3653a2322ce45006253c4322832b29f235346c78d771b6639f6a658d989a9b3534018832b299639cc73e8db3867e53ec1084d4d88b2353407d84511b6553e6106824d04960fac1f383a51c153916a78832b062a08347228dab005a53e4a7994fb042253f61268e0ca9f71ac428e81110fda1fcc3f888770f9e226c27881390ada1b6aa7cc33f1c7553de36d94f58ada13c2a79c3151c7553c61f483eb106d3976108824d049e382a71fc3e907da3972322c457062a0fa41f58645106e38ec19f8daa8c8b0cac72284071b1208343128253062a07ec1f483eb07da0c8c41b83251c76043400a8dab0d5e17bc016851d055622446ff87ed10ee225427986430c8a15dc72892a91c7d53be1668e0ca9db15e423854eb85760ad46fc54e982ce04e2a73c2ef060a316aa72c2fd06222bd26d4c33b067e36a2a71c5dd248d53861f583e725dd537e1248003248d52f62f386709ba30fa41f583ed1aaf0a94a5e82a2841b355c6e8820c8fcb20c43f254dd8bce19a2a62c1b3028952bea578bda9c5f19a4715c5ef0de135961f483e729b63594a6e94b51ca93596a628e2b1aca378a715c3e907ce38aca5a8e2e9cc7000c00781489c5f531473184411cf938aea6d94c5066a38ac2208e2ea9bb373419a8e28a9b70fa41f583ed29b30c9419185e91c9b003c1244e3b87d20fac72a94a11c5137466e88e3b1c99397604882aa9c77531421f8e5c9ba3531422b844b1c7535962208dd09aaf08346ab83ed07d617741248053298a35926b8c643112935966b2844d08c639726b2cd65089635c2a6bcb41299f533c66554d582ca3632a69c7a90fda0842a68c5e708f5533e1bf838719d15336124800310c9355e1068d5710c9532e1f483eb2941532630083372991380639892ee8f5b1eb43d54d9f87d20fac1924d8d821e0ccc6cf4d57a98a0fa41f583ed0006001401c8045007e09242f382ab1b1a355c70082b31ba1355e1f483ed055611346a882b31aad532635994a4a98f1fb43f987a90f9e028c09d4d8d9b2236342278d4aa98b0fac1f694c38c62017c12454c1805a0ce40b18d9ea97f11dc23c94bd8bce003412452a98c964aa2a5cc0792967003405a54ab80aa)))) (q (q (ReplayFast.packedGroup 6 0x284112ce9d057e3ab4159864d1d3d02864d484710bce1ac401c8045014208943228877115a53247624225857e00e415982b91df600e43268ed681430284115860f008a00e46c78d910c7a1ac4284840710fe1fac27884290006179c2a9843900723ca432682b31dbd0286010822b0c1e142419f80450072363c6c8863d0d62101c3e887f524e604e4108818d05660ae40508001044a176c44d87b329ed089612585e7009600e4001822502ce0a6c3f4864d08de3cda3f4ced91a963b2a237cb051df50a6e7878edb160a3c4a115c0450072363c6c8846f0bce18f435885090042001c2038ec71d7e3adc32680891d66191443f887d0fa220140008d9b0fd208ac75c833d29d108ae2f7863d06520c9c1d88355053608ac7584d9b8c023b126ccc089091e53b2322c50900720114001864509e136460fc81fd1d8e19347594d8f856e17bc01c8045000e0afc75980a31d6d361641d83b688df11bc01c864b0cae35f615f8d7985663b92237c0450072195c325846e8c8b154c2aa864490b3216419a83371d392166751833f1d6d11be2378ec68c8b10e475e4471807201147648471057e3cfa238c03908e23cbc0228ec913521424002864b08fa15dc32288771b1e35e2322c9a9000a00e40228ec900863abc088804b004235f43e585090276063432244718072010c75780451d9226a4284804b0042216479f8d8508e219163228f3888e30224088818d091e15e409d87cb249221dc23885d98bb213ca6c2c039008a3b240218eaf000a35f61998d799af23c1a42cc039008a21626bcc2bf05663cfc773864d187935de21a8ebc9abf10dc75e4cbb87620eec75b8337063930f61dd82a8960b1dd43e649a98096105a2c6c7410b19207e2bc8d0e8f9b1934338465b8c9a19b2322c2b329f2193477344158c9611ea1d3c2a70bce0912032c65708f9012e01f8039008a010c30c8615082a012c28883a700c910ae0be8594874f0e9c2879060874f0afc2878ffc80cb143c7aa404b874e012c231806481470eec19440878112190440f40659d5a3a7415f8e82809717842ef85fd0bba008400380050006044404386b1009601947638e85085621dc45680a30c870cdc75b83290c670eec237c2b71d6510ae20384f109e6154c2bb843908fa3af475f86230112190424889df08561ed2032c6b10222101c0fc833f00ca3a6423784f109e6154c2bb843908fa3a3c74886230c8215e42ed8e9511361f3436e92730e9e4a32237c33f03f221fc3d988770fea22b444886dd0db618cc32d85da80cb0cfc358806510fe21dc3fa88ad112218ec36d4065857e1ac408884f10aa610e42aa8f28809704442f085fd0bba012c032846f067e357a237c6b1022217f4321846f066e32ec322446f88c2177c2ee909f160a21e4430846f0922427423d84b5135111be230909f0bba113c84d8437063212ac84e80890c8211ba582c4f10aa610e44d4c44f2135191645880a28c871ac485283370c8622c4a524643822232ea032c5fd0c8a01942f093bf0652097c13989a906aa516a032c5dd0bfa191435881110bc2019419e83270652190c43f84f10aa610e422790c907761eee15b90768c870d243dd864313520d5485882b7077641ca4d4d06d056e0eec83140658222101c4d488b111661f3c03249a98bfa028e35894a480cb49cc09c8065192e26a405180008c8b044420381f9067e09ac322404b8d6204442038c3d00962c146afc26b04221fcc65dc7cf11a92c1665d8b049a970d541234b058d62044443f8b0509e132ee20386b1009604443e888d48c871894a14404b867e0cf419383291ede3d7c1a4835507763d5c7ac81fb0c4a097c0258643260530f661e8337067e3d7261ecc3d04e209ac7ad4c3d8d6204440b281390f961f3443b87f109e22244582c553087208c62278f62810f17840108007010e3dc474d826b046253547d342319ee208c47f247f989ca10da118c32907760ad47c44087822217840108007080e2c148748f3f03f209aca6091d3187a46b4193832906920d541dd90fd226a1894025808704621eae3fc87aa8c8b19141084c3d84d60084a6a4b0588c6216615f8ec8903f124423747fb86aa0c9a322c7f30f9e04e464b8065298d0e9e2f085dd0042001c00183a70c891fbe43f86b58fa204e2322d05d1ff20afc7a843a789da0e9c21c855324e21fbc35a8f3b0c8a48623f7cfe31d2e19160b286448d6b1ad40b282bf1d891ad632282bf21cd191608886b109e221fc3e88139066e0cfc19390a2874f0e9c7e490c7057e480a1d3c44d1e763b1415f8e9686971c5c8ee43198bbe177425a84370533003423d4229903e1fea113c0150175088e3fc87ee827b15ac09c408b844e022c6a58645044604f42848b0506961fc444d87f30f9e184401883e907d60f9c65d83d307aa06243a7813b021e38cc71392ef0e361b7a09ec61100620fa41f382291bde04f4a5a83a6827b1844018850906961fcc42c8413027a366c6dc8319090e35e46d8413d80620d2c3f987cf07d20f9c14c8e27187a14240b3813c869718440188e5d04190a6608780310a1208343f687f302161f3c09d81390d6a0d2c14c831a8d6b062422c84511abe375471a42998d6a074414c8c8b8a6a174214cc1671c6d08a6284820d1b0a35dc6c3810f0666093c1088d910fe5088e6a582270c22) (ReplayFast.packedGroup 6 0x36f2a65c2db0f221e541ea83dd02f606aca6591eea9d35164a5354e1a94e53567248091079602ea6d4c1af1b52050a3dbd4a701a204041d481cd03da1edc1b854d38bc6177ca5380d11c92024405d81ab2862490c1d454cba7c60f22a63c1b50171482e2cf84672415530630d94b98f2a1caaa5ac23306dd43362ef85dd0f325004080893901a21a3a85ed0cd217a123485b50cd8912127c86654b1860a0c0460554a781a20b82a52c8a50d31527e16d8286a933340467f86cf1925517631a84a6a89b33fc1768c7aa88f0c1c1788c5ca85330dc1838c0ca82b0b6c3475409812202daa00c1cb03aa0402907d1f5241e122c7f253e3823a0c9a9e7c0fb279700cc05b53c5982a198c61c53bf896e476a9dec055086d4ee6359831d821e0c729d8c4b926994dde2ef85dd26ed4ea60208214a72f07b4080537d821e0c6a9bbc2db048a4d4600682a6a6970b6c1524e7d89c239f22bfc7a10afd0e1619e8384a62b1e44355530381ae505265ac2fd19694bf618792fca5db07ac9dc4f1b83d63c6a36bc6070dad36360168d8ca56b514ca2652a98f3e511a77bc4df1ded4a363d393b0a51307ac9de4b17a9322c5a410c3371041477617791dc9bf718146fd487d805621f2939c3e9251119160158644a4d7032c9d4417582ea4f12934c4d526ed32ce0f28cb291871004461524b8a7a52c2920c1cb03aa041a072c0e501ce3a128f5c2ed05d625aa8eec2eb11c546ae1ea91a387ba05ec1e450fda8b609841378ec4a18b160423e50a58efa0a8a84ec04129891e3638b878ca0c71bfc1a850538b6e4fea824c091011a4942819c05d086940be0e981cd036d3e9e31484369f071e643ca815b0ac63ce602c81dc9e5f09b4139945c9e370be41f892b511813b0e0a481b69d7f07b406781dc9d473cbc7518ec3089e3afa751cf2f1d463c6c2238f1e9e5f3cbc79c4f3f850601fa797cec31e5e3afa79ccea31e2d3cbe761846123a93afe75f91e29d8711547614f258882114c8624f0f8c4a08ba773cee706660cfc8d14ee7a0a60cd48174ed99db20cd419990489db340b419f91a09d973b2c8d5833f20653b2e19a833320bd3b0e22d844323f53afe230844923ad3a8e7518f3108823c92751c453087a3c9a74fd359065124e606981dc926f24dc49c85fa9d3b07940f581e9143921e644588789d372b4c0998bbc97172e2c74d8c91025a2cb274dc135025e2c1a5c5cacb171604cc5d04e81862e0d1273ec677018a213442587c710e622947c180ee8d0b1a142fd4e698cbe1e7c34f4e5d860e4e4a72ac0c509b219dc2594e4981220aa2722c7910eed15fe2cf8737285650cc46781b90afd38ee13e939c86371acc18d4e37835e500271ac05300f138ce35e86f09b3300b493582108bb315e42ec8d989c630a0c03e4e298c3214fc20f4e27835e4eea36dc51d0db5381600783269bf709ac1084de98dd20f726efc281261537562f785e10ce1371604882a6903f144c243881e9b870d541924dc18c2a499a6b8c61d25b507f60fe85ff1ae136f619383c88daf1d5436b4db98da234f26d9c015028536c608c81429b57187498a4da78c9a0aa26d0c7730ded366ea0484b09b2300141544d8f806a0a046bec05300f935de35e8d5f82320ca26a8c61b1975028e35e80a2997700dc92348618c3252ea3d7c7af10c2021a65cc5df055132562ee94bc987b18549a8487d8916104a42dc5e9064d20962f785068d6b1ad442d4823801a47aa402c09b0cae11fa3f5c6bd06510116022924a8fd311bca4d81b68f9f186c96d47b787760f4a322c4a10825190e065934a8c7b123c0c68baa8c6718041fc46218e765184a0c4601a6fa212a2edcc8d0eb513b608c92ec8983185c9c14471867e0842237c617252110b602a8434885316ac26f80a903c61e7c18893cb27c5101e3d0873719290a6e65c93ce844b3d1c80d848b202d04f61018201050d028602f9396809704f401c804500863a7423889a90142089419e8eb910b235440258007000a13b42a5829b1d7e11ec23e85890b76161c2dc84070c6619c4763440786460f5c1ac835707f60774260879a853700e402280431d3a089419e8eb910b20444358804b0042001c001840701120a6c43f88790f66209443094f91d8e181c3208087085207ec0fe8eb11d660d5465d8322885312ac00084290bb50a6e022803900863a7411281110d62012c00386450bd2190ca7c8ec6844b011401c80431d3a04443588509000a000c1128ec7053621f43db84f309e215dc2a9847d1d7e021c2aa84ab1aed10a6310842d1abd0896112829b9162011401c80431d3a1ac4762822b8c025292112c0450072010c74e81110d621424025802100061f3c43e927309e206342a98ec30eea19a432285550cfe3af421a84e30d5504f614d8021044a11c44d4850904560cfc05086b1009600e4002813d0c1e22c436e874f0ce230f46be413d8d6214243e7887d02790a6e010822508e2183c4d4850904560cfc05086b1009600e40218005057e0acc14d86db115a22c443b87cf027b04f4278429b8c1e142419f86b109da152c09c882311621b743a7829b0ce20c746be83b105510a6e7828b051db104e63e7887d29ea04e2115c03900860ae47504225814200e402180050226044475182b3187a3a7a050c039008a010c05081110449028601c80450086)) (q (ReplayFast.packedGroup 6 0x53dc04883cb01c553de86a82bd1ecd3aee14192c297ab344432f8d149023204422f84511d75204685c84591d811ede5ea830705e20c0c5e540e7902222aa072c0e50f6e039c14485df0bba5494a8d94f728a6371487154f78bba0a24a7b9524aa27544c30f55258512177c08295612ab6371422f9566aa2354ec86654f7aa360b6ca2950d1830a0f2262dc03f2a2d039e07287b70bbe17740738c5b0d1e2f541fd90cd2a2253da62dc0e701ca1edc2ef85dd21a20fec94b8c5b2af64ddc72480912a560f2c7b79522a1a3177c07280d10f6e53a4a5390d12a12178c3cc87952aea18643959525219a0774048803f24860eb2a92c0fd21c74ad4231925ea1a31e5408281091c920734a9250bda17a4344860848721c555eeab382712adb55b48724c5ba9ee43342ef85dd2ae2529ca958e492a1a0f349e24bd598b6302c1768bd4aae7017c122556f9d62096476254e98bba4ddcab794f481cf03943db94930bbe177407383fb219a55cca4980e707f6433407a85dd0f3255ec01f95170832077494e94e92a4f016ca93557b8bba55eca959522aafb116c860557baae2524a073d49306060bc418385dd179655c407355758bba187ca91952b03da0ebc37383dcaae71a3ca88cdc50972514a7b7c03f017512f632f86611831039e0fa952b18021984a8640e58f6e12f407280e71ede0e8c55e857514653dbe3db80e501ce0a2425e8a9b04662a941d487950e561b9c3758a7f14662afc1ee8ab10266198ca8840e7897a52c452d93cd298e55d2072c7b7097a177c7b7828901ca177c14495610bba55ca072c0e701ca0b6cab34f6f860212f43ca94b1279a3054a6380ab256a3dbc9e287730e5648b438f8c36aaf31bac5748133184955de7fc86931ff512f625e9492aaeb4ad4138925eaae7546ca9482890bbe177454d839d28a64d4412455718bba4ddcab7d51b28a7559ca8682b120fa113c83b44bd85e20c242ef85dd0f3255c41fd956f07460e74144951b2a521a3c1248a73097a5434001800d00b618d4a29953103b941fe83f82af1edd55be2ee957106060bc418485df149255bca95950d0d260ac432f945320fa297c1e68e48aadf17749bb951b2add55c618182f106120c1c5278a670512546c16d956faa1a1a4cab6c2b120f955ae86a8cef057a39247b354d381aa534a072c0e501ce55a66e295679d8e55961588eb29eb30af41588f58aac721647645561a1aa33bc15e82db1b8a3d9aa2ac7a503d25152677d0d5056241e2556ccef155a133c5524cef860a135c677555b8d1a0a2411a82db1f4e5434158907d20f2118475954ef8f2253baa6ad5090752506c1ea4db98d9e36e2a60d061057a3d523dbd4c10bbe17743db83fb2ab653d4aa790cd0d1e00f496f80f504fa5354170555ba57a556c275868d283e55842ba8abcaac30bbcaafc57518f554260ea950905c12a065408d48aabb06140be83daaab70e8c275868d14e3556c52d82eb14e1556e177830117a9507e51982ef15fd310e53f82ef188549e61de83288f6f530430d85df0bba1e5493c81f52a9e433434792df0e561eda900c423240149e630e94b1153609f434692792a95506ea0d81d9283d506e3cc879503ba506c1b85559992655561828a7ea4f31a3430d85dd0f2a54ac21b81cd039e003c170927906e25472357c6af0eed553641587dca9cf324c1768c429537539c54d82ed14e1316e17f82eb18b552c6a5888c914b555262338fd4aa5b4e2c55d54e18d1a1e6421d92bb001a54b28f2c69323c9414633080ad1ea5413e828904ea9835524109827d0bbe1774a60954d07f65554866954f29c1555e22b8f20aaab0bc4184955314e615d451055538d1a13ac95e55518aea129aa95c68d2a555536a60954905e20c24183861b0c3a55343db94470aea2bd2aa7c4e529e91ede109827d0f2a1edaaa6c5df0f2229e45338a9d0d1a18d454a921909aa2a7c3bb85b50b8611dc54984eb01723ef2828c6970d2a4172827d0510d26413aaa4c30305e20c24183821500064b7c30e85dd2a920fec8668a490d1a10dcaa5c4eb1d45486632f86cf2431552696f8a4f2a8f07d48665545a9da01faaa1c7950e615506002800d00f954fe9d88562aa7b014c0288370aa770924001805b2a7552ce00194b2aa77545c49c5539877654de0aa8328aa6b43948648441218154ce1dd8e48aa6306840594da9807636a2a97c4e5257953de2ef85dd29ed54b602e877d25020b82a95cfa70866003406b8f830efa0f0417055298d1a13aaa8ac07d0f3200349869515294d549e1ad8246a927549c34a9492aa4f439434b90d4aa47548c75ecebb087e3af2a91c44d2a4554961dd83710749548e22c90b4aa434a741ee551f8f2a547639583a8aa3712e4a8cc05f086d545e04781a1017554561e0877caa2700fca7555119ff6543e0d9935eaa1b4394a828ec6a9271a4c8695455a8aa524c1fa550b887e431aa7ac1f50bbe177490394f4aa130f0404b877caa0f0f041545505889e4322a81c799064e0c941de811d03b95386a70868eaa0306cc0a354d381220b823dbd4d30f6d53fe1e68328a9fb07bc05c54a58f3206bc92e48bfa94a22fa866d0cd29f7076408054f7a47253d608494f381a61a3aa78c44f08b64762a77c5bf0eed53ae3c8823305b6532c3bb81b507a653ac05d54ed83e64abaa75c015011e) (q (ReplayFast.packedGroup 6 0x3abc1998f06a68707cca7680330176545c04895612685566eaae8592ab3307cca7680d12ac25192acbc0d10bc617743cc81ed015e02c40d083cf03ba08f4a14877c832f065c0dc8198a93f1b3c3cf87dd0fc222ec46792ff0ec21e04a4f5595919e50aaac6c0d10bc607b405780b1047a0e92abfc1f5262f13342ea423d8f32490ca1881dd0efa05dc11e801ea46f038c91b9317049a0aec7c382b926ee3ddaab6c59727994c5e464956d262e55fc15d82b9265a2de4574812d1ea6051c2a193ccaaff55b430c820905760ae495a8fc30d2e3f6422d925f276255e62208fcaaae33d443498f52a62f55b453888c903de4abc1e586190412177c15d8f8705724ad47e182a9000a116c98b925eaadb4cb4ab5c2bb1f0e0ae4ab583bb1fca0cd47d2556b8bc2177c15d8f8705720aa47f28015066a0ca47d2505fa0c21a4c82f532da65a2faa91bd23701c555863c887952a6f549c8f75237a46e54dc1058a7eaa6f0c0c91bc8c91b5254dc91b8beb05760ab405c86cb0bbe0f441e58c391c922ffc80787392af20ccc1da8c3710721e74aacc8c50eb148dea9b86cb119236a42ef932d05760ab418480b907a20f2c52f8e49149a1e7c807873906661d6491b83b4aa6f36a42ef953717d60aec1569035a06a0cfc19991352a6646b281ad061201e0cd472483bb206954de05c932d1192177c1e581af1c920aec156900f067e44d2a4fc6930e4d29fe1808a7ea65b0c2452552bb86060c2451c50aba65a4aec1704edb886e035c170426faae6017c3468fa681c7038c997826e904729dc18490aa84df09bc41180e31db654dca4f80731eb2177c2ee8287256a0b6c9a58249077649ec21c956aa93f3b6c071882304de54dc7ac949f153554de3ca861b006e09fc396955925de55c4a849536aab31e5439692f72ac20c1c5b385712ab234eaab0cb330ae233dcaacd4ef2a4153ce2ef85dd258e53caa9bc5e30bc21e54449836f283654dc1b55531aa62565caac5531860e0c24aa28a8506f629e276dc8232afe03ec137807301c63b6c2ef85dd050e5584ab68dc52a6155b6143868d05b610dcab684472b1955fea9d8822aab70c1c1848a96aa8b0c1c1848a9c9db7563c76d552582fe1be276dc27f1db62a6aa25c63524313b6e019952500665024170426f9046038c76d95450f6e23243ca92c31eb24ad4abf937704de512c9d895350c321cb4916872120fd512e0689493020e224c5fc52f79f6e512c38f82bd1f653b6e41180e300663b6c46487b701e603e4aad4edb80664abca7692f711090956137825520d5208e0718edb1045551e63d82ef157929deaa38a7714460dec5124a77870e0e4c53b55479516129c1bc8a3490474cbc41154fd94ba0c2461b4823aa8e0a342ef85dd0f321e54147861b0e5a565486681cd03da0f4cacc957129fa0eec41182a6ab3308cc16d92ef29f9565654d823305b65654aac94fd2b2f565c18283751511565e67f837b198153f6a7e8fb5055e445aacac30706122a1453c8a9d06f63edc36786d1153e53bc54b4fb79f6e0af48e95547aa8e2322abfd451216153f615e82b11ef93b6e0718edb255e53b4a7e54eb947628840968a60a15742ac2538c87070e2c42855d0ab07260dec58e50ab99a20de45b34edb81c63b6c8554a9b95360c1c18482f114cd3b6e3ca828f0c361cb401e861d051a17842ef94eb1b8a3b6cab8d5712afe539aab8c30705e255c2abfd57f05da0e3463d557f96620e4c67f5571a88e2bd41c98c3eaa7353a417f839b166153a65748399181550a602d824697f32ba4605837f17f142ae07192df215623243db95430bc6177ca14803f117a565407e95712afd42ae3db88c90bba3ae485794e908c2113c85590a901fa54aaa14c7b7119217843ca9429117a5654ab8836f06d654e4a53559591921edc068810929d2224aabed0e52afa3b1aa14d0a71d72116c85751158ad215bc5a7507fa8520bfc1818cfe9db73c4c15891151db6116c8874f13a3a23c4c22d91ba9eb33d6483f531787f61e6498b80772a124c32abfd509294e506c724422984520c4a9a7c5df0bba4d3ca79d4f3020d55ae225952881cb2d6c2118b4881c7039475d80e32ad64ec4abf556b81ca3aec071956aab27339c1768c649e1f01347875591866e3f9a071c0e501c6563e07d80f90ba954c622e956c9fe3432c7f883372135038e072953101c5563683b82b1219154c69d8953098fb31f41778abe95032a0455e55319d7654ecabf54b1811e54c2071c0e501c652c2ac5c093016d560655e830519fd038e75d82810bbe1774ac080e32a764ad422384532a52015403c80392b13560c8605587807201e2a9dd277006654c4a9d55819d76524c54d868d2b024ad4a7b8447277a54a2ac0d5092a7749dc3cc941d80662214a0e54b181ca54ecac094b0ab0b0bc4181863517ad54d6a9492b5088254d4ac1c2bd1ec1560675d93b101f655fea94957588964ad2a94cf63057a4322a58d53b2a5229c6538830905e20c0c52448c9a96223241838309149d54ee072953b2aea177c2ee957f0d1e0fec069810700661e6403e9517261955fe9a780332af703441fd955aaaeb54ec07287b701a21a3475d85df2ad603e4019951500a655847d3845d088a431aab5d2b508ba53daaadcd7d2a2954ee0728ebb29264af4a58552581aa02da071ccef2ad6) (ReplayFast.packedGroup 6 0x449a601cc0305e20c1c57a4c0396620bb457f41558bca038c11494cb0412055414447bdaa120772038c7bd00e1055615d82ad02a91eb6140807501a210bea6994650175100e018841281071774041868d0bca038c114802105760ab415c8403277a563c9bb440384120a240aac2db1da9020e60185e501c60ae415682bb03f2008411485e10bbe17743cc868f0956034ca65807300ea0a040aa81f3073a540ca0d8f771fc23e1ca798fa50c4a0a9415393b10796060c04180151f96050c0ee815f080601347a98553005a043c3d6842e82ab1794a6580210bbe055407182b9055a0aeca0d8f87054a0eec7d294d5099a4d4430c8fe5066a539aa6ac5e501c6008415d82ad2996506c15c8fe108ba3f62a0dc5df1b8a506c22e9132a997179407182b9055a0aec10480210452177c2ee82891daa3714082951b246d3b562ee8ee52266113c76a91272a3644b2601c5e501c60ab415d8209004208a42ee945d0d1a0a3c9de8c02a8bb1794ac6802098070a1c16d8f872266449c07d87ed888e44b20aac5e501c60ae415d822900421774ace81550746563434687ed277a300c9bbd5151fc1300e2f282290042038cac683a32b1e1fb610485e10512532c16d86e72a263e1a0aad59d0bca038c15c82ad0576008411485e102aa0e749bb87ed18063f8434b945d246a18649a854a5a4b2057a601c0fb2ae91fb610485dd05121fb410e82db2a36538460153778bca038c15c82ad0576082401082290bbe177434795112b3e0a24a0d84e526ed506e07d8dc522593b0e01d94a482ab56742f280e304520084ab895850752529c0688209051201d42f285e30bbe055407c94d31c92490cad1415581a20824144807505720aec2f285e30f323f849bb945d01fe5424ab594d503ba506c376877302aa3b0c1e955858bca038c15c82ad057600842ef85dd0d1e5614acf84e5242155c62f2802104520a04ab8954eab471e643ca83712b430f1c0ee559f899a1a5c9bb8dc5226554462ef85dd0d1e07cc1ce879905025442acec7950e625672a65c2db0466532c7c3559d8bca0084a76830701c60ae415682bb041208a42ee828f050e563434682db277a445c3ca81670aea15c42b581f50baa174467b8cfb01f6157429b8f52ab1b177c2ee94810d1d553e2ef85dd2a9e1a3aac2c30705e218d462e548183ea5202abcc12103b955d60f985d4a38f471c7da8fa909123eb2ab8c2330751554e24488aea4f306140bf85048c4f14142b0402181c608a431380210bbe554c34682bb1f0e0ae454d82a5054e0f2c1dd8005002a3e94621814324f1554e07182290c4e08242ef85dd0d1e0aec7c382b905b6177495a8289277a54562258fca9e1f05741b7423d9d0e3e042278f848447112c8fe402185e20ae47c382bb047a08242ef92b526ee008434684b9054e49dc91b4021849608242f085df0bfa17743cc868f05b60b7499781f705123ddca84839d2a56540c9868fcb1f4a01e4787822300414dde7f086971fb148d67f28335067e3e9491a9570847b08f454d868d05720aec10485dd277a55d47e544259eee10947e54427801e01e2212c427084a08ba9a8cfd927624d3e7f095791f8508f61048f87047a2a6a91bcfe11d32113c7e5462781c6189c2ef85dd2a760aec15695530d1e37147728ed52b1a44b276ac4612265300e77282db1da92ab6199910c8fdb0a2416d912d0d2e44ca313c0e304521fb4a9d82ad0576082454d868d09d62a6c3468aad0c4d1fb654d80e3055a0aec1148209060e0c24a9d868d152a13542758627a25a08f616d82888453038c91b823d18061fb415c82bb1f0e4ddc7bb824d03e64d3c86693b11f96013431383ef01ba177c2ee822905965672114c229045d1fb615c82bb1f0e4ddc7bb824d03e64d3c86693b11f96013431380f729da08242fe879905e208bc3fb87ed26a24ad4ac2957b2a1200840ee83ab06ae3e929a8d37703e653b42f085df0bfa0e7ca818fa5004201f4a8a93508043008401a821124f30ccc7a9520da41a3f8424591f2983f048493c4c03847a48dc071879105763e1c15c87b726ee0b7434695091eee496c1268fd51806305460f84671862164c60a95610b6630949fa84111f85300e15c82bb1f0e1edc346925b1faa093416e8791060e300c60084d108ce3f6460485932ac24ec42d98fcb27ea10fc7e1559983ca22d2ab0c1f5020154be375872aa687047c282423d847a48dc0f994ed01c60aec2ef85dd2b3e54bc34793432ac2000c01f8fa72b49563625c94e0a40302bc0d0959897f35384772423d81c608f417f83032b4508f691b81f50f6e1a3407182ad0576177c2ee920123b6305411e936d01f6568211ec0d10bc61e4405780b1047a5634acb81a1036a30e42c98c3117f2167c8e7540582e25014a155201a46e038c15d82ad0f6e1a342ef83071806476c60084d12402569c01980fb0176024489655a783ea03442ee81092b435684a53952b012202ec01f95a5ab4a3ca421f8f20ab4b116422691d8ab43177410e93772a365684a70d127089e44ca900c68d180607d406885e30bba1e643c880af016208f4acb81a1036a303c0ee8593285219cc60494e1180e167c90055a38416324aad0cee526ee3b52ab0c0bb2a2e0244ab094a6ab3f177c2ee80af034206d4acc946f2b3b13943474f07825a05aa42cc20910b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b40f085ab09661f4a628c021149a293c63587c30d021a0c2f085df0cea4a6c53b8575145a28ac512926d07960f441528a27064a28dc535c293062e29ac3318c50a4db289437f80cb145602e450e80ad179628dc1e682a5144e3dee1928f7a97971e7436786630b561d8446588cf117621cc5e54ec1815a04b47604fa587760a927bdc293062e3dea782c6ff292931ae0108a4d0f861a0c510932f074615d45394c518d4a44323e1d3a305de008452686830f8631445278b0098a30bbc01086810d061f0c57c80c50b962bdc5778a4d0cea4a6c9978af106e60f8c37f8c5107960f445798b030e721e74367866326a931461778af10dfe2bdc0558aef158a02e40f18c5116061e7436785ab0cc6312c3b0926d01d131465788aef0bc2177c33383cd054a2bcc19283171f4a0ac47bd4c4b8f3a1b3c2d586630ec2232c45d84630e4d1f0e1778a4d004215d43e18a53094d1f0e34185e10f860f2c1e881ef255e519c1ce8c671896314463f832501560c5c3318a6b0d4a01ac7d2953b1e091f0e0f386810d064d8c035929b265e0dcc1d18c6b1712312c074812d02a21f0a9b1c0ab014e2e0a760c6630b56065c9ab876097a703a49b18196979753543934b6d802a003c06d4a6b8d5a51bc309861703663b9a527c795149d294e1d1932e949f0e8c3984a4d80421a0c5268a4994a6292417f82eb14cd29265298a4905da293a529c301060a0bbc5e54a4d80fe008434086830bbe532c526830104160bac5108a6b00de29a42678a5307960f441528a750cc63b04ab38ee525be0abc74c4a5394d228ec05c812d015a3a149d48e82949b01fc01086810d06177c5b68a4914a62f4c1e583d1054a29345ec829314a2133c33194e11dca1a9477054e1a9c2118c89954e18c2a1a9488ed12b08b64472749c15d06e12f4e010868316da29243408a530196287ca65807f0cea28e409681e10172294426780ad17a62f6433184b31d261a9474c4bd39492177c33383cd054a29347c382931eb24ea47a244b3815a133c2d5866303321f643ef886f10d212cc5e7c44309512db634194cb0d021e4433a82ef15ae2f3c0f3806b09ae0314a748b6d07a22f3405580e90f7e21bc258846508ce53845e954e9818a079c3c88675014e04b407487bf0f8221bc3ed84b10332063c232859702da05c42c98bd29d83185c3528ec0a9c316dcacd54d5889612caa69c6e70e55532ea65830105d62982a65ca4b05de2f225eccbd905de297aa30caff05d62ba2a2ec3cd0cdd506e18182f115ad4ec63fb87ed089e21629bbd4d30ef94d569aa8758a6a30c0c1848a1e9fe73fcc5bc523598720c0455f4b91a6a248d45c85351825a04bc655523582662eea310c3e30c414846178830914c1435e1198286a13f0e7c3965081a1020abc7b84ff386022912765c30329f91fde76587f72246439a773cee721ae3fcc19b909e90b32164ab15205986e0c0455e51ff84de54aa53fca7f265947668ec8f5f055a3df28ecc2b9055e41ca8cfca4505de2e1a071c2af1ec100860108ff101c5448e19b833f21454336178830914e542e6942946e94c70bc41848a629fe319bc798c77527993c0e19a8f029d3704b474d459183961642071c0210c261e543958ff101c63cc483fd07f16613cc601080e31fe22d9c2b78f3116a541fe1828a329fe3008430987950e56038c0108f251e6215d4ac04f3183ea17442df866e9e4b15d42b88d3a9b1b0e641bf8cd08447088c8694a99a8c20ed245cc5bf0aa1038e18380210c261e5439588b901c60c24514954500421e54337856d0ae62a646c6955a9db30ea41434d8da64e16fc0e6953f0b9d22e607180210cde0c1c0fa8613297222e426687750ba522e60fa86150c2e22e45998b290c6a36342089327165922e60fa85750ae222e276ac1570a0936368f190bf01f60ae47e048b9a64e33da435c223055a448c220911c84473c9485c40e38042184c32c879501c6088c4648ed9117207d4a7a90cd099a19bc04f82ff182a36345bc8f3105fe2ba476a886a9b1b1794acb486b83d21e941fa884d10d636349938c249dab1e541b994e90e5a41fa45cc02111723b6411180210c2e302c83f9539075e516a760ced504e209947604ed9860e3b627bbc15120c53b6611188c90042184c3ca83030cde3b64798c72b20fd3b660fa93270ade301276ad0d304c63cc26c6c4110b4e12a245cc6132971208615682b90479207644e88b88fef3b2c7fc47ed9db23fc23d6c6ff0f461a644518831117652341a7872710420cd47fc4425a23e0ab485f43138b6a164a114c28904660552111c0e30042185c14482330c261e54395861702ab0ea414740e3aa9e2a6a041c12d032d00862f280210fda51740aa822929da0a041f785dd0d1a4ef4165808301c60ae415d80dd0496088c5a48313103a1fdc3d68424844753b41ce94690bba1a349de85e104463f849a786350c3248d425342238bba1a349de80fb1b1a1a5c1114d8da406111490847ed8fda179407182b9057617740aa945d0d1a4ef49bb47ed8bba05542f280210452517434693bd01a201d4039808301c60ab415d824b0bc6177c3cc80fb01f21fb40488e4925461be40bf811f03ba047433982bb1daa2d245ad8423240647f48cf904723fe3634229851d23b218649024ed5860e2cac59784d5084647f23f6d1330fda) (ReplayFast.packedGroup 6 0x78406f84a7025a2a0466883cd2aea348c66f9567287605bc69d8147031e169c3ec888102ea351c2da905905763fda668c683178a129c0968021142a285c97d868b0d1a1e54ac68a95178313dc2b58d42952b35242538d3b0daa3ff2540d2db1d764a5a06fc37307de2af4902940719a2129c5408151025a0f3406f8cde8ffb2a5494e8575152a2f04010868307a256345898d91280e544c06884a703de4abc1b983cb0d161a3433a84171d363b2c0998d13140a333c69f8cdd0cc21e7c39c87051a6e1ff49de828301f6411ea9a82b9269d3b2e010952c9d3706cc9e64bc1894e008434183d12b1a0f2c1848ecb15822a44a03865f15160c5c94e8ab30de604cc36a91ad106e418254ac6830d0e008482895131d3655d4abd802120a23a6c2ba84a72a261a2c3468795152a04b44ae92fb09ee15ac5e04a9583e60084341957506061a2c34695c51d863d443498a950896411a761c1f301a21e647619259028601d494b55c598422dec61d8c172716565c6194e9b8aea129c34180211d36051caba952cab871a0c010958d2a5b3d44349841708ae410a828c3090aea1a0c0108a47094e04b4a9693cd0b7e5404523957501724144553552d948e129c096868d155e1a0cac68ac10cbe570c9e68aa70b6654b2ae1cac1094e2acc0a386f3237d55ee1e6956700160064ab5924705523162abbc6831e493d4e15d82b91ea53ff60a386f31ffa0aec83052019bbe0a0ca538e4925693646010868307a256341e594ed0d0e1a2c9008217252e31646c8957a9ea3008482e82bb057a55dc96d8f50993f197c3308c9eab8316fc9e651a9866646a2adfc12f17c956f609681e10f460c24367949f1d82064c0b88aa2ab7702dc62c553faa7e4a5aadcc3d1122d56de1848a34ab6b00f4040489385b6224aa27d451289d403e15d82ad201d13ee2dd84faab67027c94b49d593b20c1c50b48ef91de0e1c46e490bab66242c18289d4ab670c1c18488f2a65b4cb44eb830512194cb6183830911e94aee95d89d705fe25d295dc303060e25b253fd32d060629fa7f9d2bb1fe548167659204a46b48d4181830914bd56c63b886f6ab5f00ec05d551b8c52546a773c011086d1126773885908921fb2ad6c1e507e956ae1018201050913f62db84fcab5332ec14655a78bd217bc3475003a9de1a942e742cd859a400aad1c5b9254d567e0c9818f0936123c9cf559d83b20422acdc1d9020d22fe3d186cf0cba22fc39347fd8f32040405881a1015e1ff2acbc5b30ba15636323866aab0b19446e255758c8e19b2344c39d29d91a163448684aae321244158344aad7002c00c80ba89f713ec91f44fd89fa48faab4c5b3254d559ea4194eeaac704d40548f54aab34c9c1ee554f84660e84787553fa5b60a22a9dc23307420a3227bc4f702b715842ae815b086d54e6207840b0ab954be103840f0d8e17eaa03c39d280e54ae1198892aa5300cc03e5519a4e20e92a8ac34b081e13dc97d5513840a080ca5355118ee61bcaa86c4f70ab943f63438cef804219b2136d0fd04da516a5bfcb7f19dd540e0018248a407108c90140db81b6077254cc317153153f646588cf117621cc393844b278153d639c94950cc65562a79d4f306020bac53954f397ae0bbc52e54e98da21b3c61454e18716129a76ac5631daa1572a6ac095054d534e69286d1193d4d5e0998b72a00330440998be09f0f087c8004b7f85763e1a111c133025e2dfa010c22328fe00829aac6cd0d9e2c2a955c73702e21d6c936d35703253dee7bd8c7323971b5425351bf8daa4182782cf0511893e1e89682ad21a93dee36786cd18813d661cc88b49dcb184c3954c6b8b4a1b543b04083815a020a62ac83106a12a569de8433086e000c02c8a951f053146132824d1da52a56a8b8100949b472c8df844123651f4ea8d93bd05111f0e138825704c641aa111c0210d061e543e18c551dca088c3e982ed18d51f4e3ca8c51153d088e77280210d061f0c62a8a4f04460bb453987d30ae229b2111cee518aa1f0c5498a9d0cc61f4c53c8223152e1b5452684111ef529360108a4d0d5a133434086830bbe177454a82bb1eb23e1c9de927727ea4f3ca9a4f87aad2497a7acc0210d5a1a0c2ef85dd00c20a24a8d94531b8a4ad422795289dcb008434187c318aa15d45274a958042293435686830bbe3d6454a9277054e4f3c62c4a95a4be3b1c6e2886b855a3b92111c021149a1f0c62a8a930d022a5426786830bbe177430b86150d4a3e1c9de927704460a9c156886b22553e1e751951905113dee30e861b23e93d6603080210d5a1a0c2ef85dd0512546ca8682ad057253846e2923698bf15cc54b4c5580421f0c341830505de2bd462a8c3e98b33e1c7ac44a98b4a10442544c558d06314c055868118aa134c06281e70f2219d47bd8c5f00d603a43df886f096211942338c590b6a16f495585929ef71a0c7bd8c5d0fa615c462b4f7b98a61e743678ec1170215c494e8c5698d729cca698a7498a3534c54e4a778d961caa527ca2105da28a23e9c7952a5d16f62de939a8f874e8c5268a4f0fa6129c3e187d314d715d451147d3804229345278c6b0f861a0434185e10bbe19d46288aa7155e4a6c54587d307960f441528a91064a29ac56047d3946a2a2c0a88a7701962a9c05c8a47015a04b42598ac1079a0a947bd8a908967)) (q (ReplayFast.packedGroup 6 0x2bdc33880b90cc63f942b486bb02b62bf20bbca4f05de0c1457a40db81be00843cc867501ca1c144ea857529e6551c340867d04460bbc5578ac1019607dc94d8a8b094e12cc52383cb09fa2a443388aa705260c5c331910d064600540078177023a036a259d29b1516054499784a706e604b456084b3154d088e06f80e50e0a27542ba954701be1a040108993132a2fc463f867d0cfe1e543388c670cc6088c27b856b18ed27562ba89248e0b037c01087051536249450a8a3b060a30fc4c1898517e227549c28b8093ab314c0558189025a02e44ea814718ae1b44ab185a70ee63d3a51dca1501be1c144928a9b0042299c1cc81e90f4a23944738bf114c20fd442687e114d229149c28a3a948b04b40568083031e165c2d085a702da29bc9538a6c942b037c38289251536008417782ed11e623d45f88c5f13ab1b942df9002927b003421b4925924a29cc1828c5c924b0bbc1768a9c8e0b037c2ba95c1124a0bbc38249258ae22aca37ec0210df91ff61ce87fd255e07bc1ed490b813e50023fec795073a0c8495781cd06d9039607280df05e20c1c2ba8c5c8fa70ac47c240e581ca037c1788575279a16fc382c57118e5039606f80e505e21a44010958d0aea511c63f81f30cbe1e7c253822318ce4a745c485ab0106565c3f0959518f1088e25380df18fe00846398f7b0de604cc1119061079606bc94884fd18b11bf689a82ad055e43a496d8fe489fb19441524223828e088c83040e586120bc43488a9b219a03942b993cd0b7e29b2072c2f106121a4454d932f24220dcc53a8573279a29b42cb85c10b6656f451d40df8042039406f8683127a24fc97d868d16ce1a2c3ca84fd09ee15a45ad44fd8d062d9c2b78b5281bf039406f86830d161a340108307124e249459992fb09fa55d4ab386fc89fb2cac31a87952b1a2cd432f86fd09ee13f459746fd8ade2cb2072c6830042039437e87052a2655d43e995670aea285a3e9c68301ca3c92382c68301ca037cac087050df91eb600680d70ef91c16341890b265a008438286830f5a0c142b98ab08f5b1a0c10746fd81ca037c341868b0d1a00843ca86fd2a2615d44ea92fb178255da37ec0210d06563407280df2b021bf41828abf03d23d6442687e10ae62ac494e80b9148a2a942d580ad032a198c0b88fdf0b662ae237ec0df2a421a0c07280df2b02083e2b98cf481cb039437e81f5264e083a37ec0e501be1a0c010932d12161bf4382d5752acd0396072929d041f037c1838575041d1bf606f83070612317caa244fd8866480a107c57119ed03961ee80df81be4a7407240df804203940f792af041e2a0434183d12b1a037c34386f30dfa2d9c5888b691b723a6c27e8663167d1bf607283d10de600840f792af041e2a04341958d01be1a1c37e84a716d62d5474d865f0daa13f237ec0e507a21bcc01081ef255e083c54086832b1a037c3438e9b0dfa337c66886d109f91bf632f943e89fb43a415682b9206a3f92107c0e501be008427e929d041d13f60f792af06e60f2c1e886830d1a1e4433a893f127a2d9c5a48a3316222da459292fb0b960c043ce873915d2501c58e86ff0c421c145b084fd16b5083e07283cb07a2037c346867506124d4451a8a2d146e289ca0387a30b96197c9aa8739144a3c143ac40e581be1a0c345868d00421e543fe951329da0dcc107893f16ce2d245688b1125f61eb427b9575167e133c2198b5b01ca559c05686fd16d2312c3318f2923fa03ec7e547ad8d061ff406f820f16222b445b3802129da2a041b98b530da204d43d683cd164a2cfc05685a7032e1f744158e81068e2c74105940715d11eb6010958d1ff9083e50a95c101be1a0c01081472aea083c56984a716aa2d0409a8661082e1044821420f80421a0c3fe8a1501be0f34aba81470e9e33743d6820f19bd1eb62b78ace841f008434194072aea53b4540837301be1a1c345868d0cea18d47a89201256a04d491c953f1c922c6c59c84cd0fa60874a298661041e1eb266ec14706062b645618ae315be1b4409a86610b4e417ca889058942b1ff4a8980df0d1a008466e8a1512822d2c5698b6b16824bec9c58ecb16c528563fe8cdd0042037c18194ed03e62a04a89868b0d1a1e546c88ec31eaa285449092fb09ee2c362b48b0c9eab1a2c346879512864bec27b8b5f8ad22d7a50ac65f00421a0cac68a150c6a486487286f10d7a46a2765d55d2ad1364634583ab23fe54546a1c56915c9337606f814719ba2b4c2538b55026a570a66ec0df00421a0cac68cdd19bf15bc5854cdd8de6051c50a8cd1026a512c56a4cd1a8962d5a50ac6351ea11ff606f86830ffa2d9c5688a3303ee4cbc0f18301014e0dcc5749407163a2c4450a83cd164a28c49938b52946305bc36881351d0255340c74a158d061ff406f8a330d1a2b4405380210d0e56345b48a1515a228cc0538b49279a02e459f85b30cc62d8423b9548942b2d9c5888b690d9e0084ac68ad116a6051c37981351eaa4b6c7fe47fd81be1a34010867506124d4451a8a2d280e1e8c2e58a250dfe288c3fe83cd144e188451885b527991ff63468a2d143a1a0cac68a370cbe1ff49e68a2b0b664e2c51847fd946a288c51b86cf143a28bc0a386f3026a418206fc6830ffa037c94e8f2481bf1a0c2ba87fd265e07dc3468d330b96285c50a8021178a) (q (ReplayFast.packedGroup 6 0x182c30891f29d5f094c7684ea99d5214c428d91cc9d5346f428e91b49d4f3c747538ea90a323aba78ecf1d0a62146c79a4f1d9e46147478e51058d661b72881d1630a52405a29bc03b0a6e4d1280fd01f1df2440c75a501fa03e4d4c832501f84d60944879501b9df209a475a481fa036408480b881f203d089e0038226a20709ac1298ecca1d31ac436e50d99df63ad415a8ed6a0c345f415a910488ab4f7422a845308c23bb222acef908aa457a82aca4f09f6042449c87fc9f0710cc7d38f5520aa16147c14ee18c7618e46914e459c8a3b7477184531dc1391688e84611c893a1e74382b51d093b1e15991329af33a646bc8ec6a0bf0b6c11140bd897e02f282cd05923ea143c8f450598a1a149490a50559f4e3d540078504a0a33d842218f6297131b1c5c45035a9ee0aec7ec82b929ed400e84682bf1f293ff67fe9169087e457a7fec44b08ae45527fbcff71df211648af4fdf9fbe42427fbc46308ae3bb27efd107056a46327dfd101056a421a761d089056a440a5cdcb9b1d86457c21e9168973745648b2844122f518063d386012725111e5268453088e46ba564cac91735140608f850095930e645644f7b8012005c05d4f598c6a1a827aac7950c52056c5344f51a0aa14648204f4f8f4e0fe2794c38107322c62782cf9b0e423e7a765c7a70d3d3b0e223845322a93a6e74b8fc108863f22722c455223d37de452869a9b231e9c34d4d8d8f4e1a6c6c2d36f272134de39c816f1a6d351e3c8817f15fa0f2269bd26d0eb92e6e5cd837f15a534ce0f481e515a53406207800b0812007466fc1430a9112de32784b708ed317e62f906299bb418c668c1c1076d231e2dc877682473efc09188c7094a12848ef4c7f899a4e9263dc5b726bd31e603c828898ef1bc42a64c5f9b0a20ba625c65d29152ffe0e685d097f316dc9cd4bcb903220ca0ccc12d03312f06147835b051128fe0f481e1147d2a2e3cc8a8b267a092259acdb5251d2bfe57f8b34971304942824b698b6a1dda5b0cf15088646f25adc03300f12ad636786d115692d260e585d295ff15d457f4b35966a2d2467f82f918f52d2690f90d8966b2cd455e4aff95fe539451482fb14412bfe5988a3305f22bfa59ad21f15392cbe08d8546965748f46bb8548964b002400b80b495932b2c1c08ac8960711043f64b018c2619a257ec79915f30474abc4af581ee4db2579c569165d2bc60c1952495df07d406984e5020d2b1693883a895731e941fa4a998d7a0c9a262c0d309892a5658e838116612a466c68df69517016c5184a81950215ac2ba85711a6d2a0688a8b550ace2d72539c651055529be00a832894d318a42194a67839a53ea522c5dd14892986368935516ad133e4e784cf1395293e0e6959c944b1af45124199ab5a4f840cc4a458bbe1a3a51dc6ed1c8928c63cc879101bd289e35e92e0811f023c04681dc8f7b519405c42dd8f320b6c16e87bc932b1e6427e94d5250121ae09083bd06451ff602c84368dfb21ac76342238ca20a9a107d453055a0aec5fc40e5812e077206fd3090491036e06f80e50446036ca0d946081b7037c07282230dfa036c60181f329da0dcc01086890ffa0f441e684fd2aea265457f8ac515ee02b433092bd041e18d496d8fe0932b0bc458e8b1115a22c9459f80ad052605bc18b83b3107a210441887e120c606ec9c447fd980653b41b986750ffa2bfc5778b0315e21bfc95e84cd15ee18d445f47fd980653b41b9867505e22c745888b690dfe1b3c3ce92bd099a13945a48b3f0cc653f43b087590b561ce456883cb16491bf65b382f1160113ee0e593f681cb293c072870501b5083e3cc879114764c2451340e584461ff417580e501be00843c8958d041e1edc5f58c39186e085c3678995079613f45ff93c5182a1bf462c82930de21bcc0da913109f6167c618499584461ff417580e5186e30e4367879d16f23b0460a420f84461ff417680e501be2654a738a31253a083c67f4a319a0233fc3ce949917463b0467349958042088cac680db01be07cca768689148a0f2c27e8a4f01b6037c01087990f2226542e08a3118b228ec07a81a1261248841244a31a48e4b6c5184a4f844603947924a31a5223aeca009244932b265451885d2948b036c0f98021044656343fe80e50aea35245e284a7025a291469185ab0106565c3ec85d51a8e21bc26684e524d634ca522c4a71a92051c3798a951a764b6c36a94c09477316407d8288946306d462c4a2d8a92154435d86f0944f316407d828928720922512d52f0a99285633e867093ab0e4c5ef4995a48e4b6c03a81048ffb039406f82232abd1c160fa932689670734acd4223a8fe036e06f80db02ee088c17784b307a2288c50e83cd017228ac51384fd2b8202b41498a2f028e04d47a244b38446036c17782f114661a0451680cb0042236c46e8bf105d6287c51a80df02ee19d42598a1d265e4a6c1b98a2514461bfc51b8a2b099e2f2a259ca370f3a1a0451685cb07ca19d41e58a2714461ff439c8293144a1bfc54c422381be036c0bb802116022884180830915ae2bfc997929b06e62bc4577822307a20f34562936315e6078cae08a3115f5088e94d8af10dfe2bbc3408af90b96247448f8bf10cfa19fc33a879516061e743678223158a0f2c57994f515ed088e5778b030d9e288405381891606) (ReplayFast.packedGroup 6 0x548a52bd339192a1a0c67e843700fe0f9c93082e30f8603543e68da7254218541e583bb0f3602e438b8a5697cf44ec5754803a6721a0c3558c9509c64cbc71d84e91fc6012c0fb83e72a2a553c93082e32a121ff43e68da7254218541e583bb0f3602e499781f707ce555440187c307561c2c52bd52314ae2b945708ad908460cd47d14a578ad62f9c52b833500d63bfaaaad5550e1601fc3e193b115b215ac5f3555587564cba3f6c7f708961fb2aa7c2472a4e035c0ee92510782369aaa4c7130ac513e620784f926552c3658684a6aa7f4ec4253856f0aea2c2a950c3c3254144ee56c85750d9e2bb27d1cfa3057244ea7f7cfef066e4262a7ac68324c253d41715535a6b23a7c6e18325002a0b8c1ac82a90caa1e6aa97d359064954b621f8eee961b15d45864f019fd20cdc8414eff9e0210fc77f5525aa4a281c50d86d1136d54968e58a050d9e26aaa8ac00d01aa091c93051cb8d9a472a8b7d18922de12447cc550d8d861afc3cd45658e1e1e6c3618564a9f7345464b86cf1a253f8e1f386830d6e4cbc99c87710c264b64394879b0d731924338404b8d724cbc34193390d5613a471d93cd298e012ca7d8fe32a1a115c7e2550d8eea18543e694fd855a3e22a7dc6b926721a0c35584e9265e38ec15c804ba79a531c8738f710096115c92a90c2a9ef105492d80d524a1012e9e6804b29ee14cc9ca404ba1be53dc231804aa9ef115c8614e3b8d0638ec30b926105c619343e683cd29eb035415454e99a06108c68654bd83c2078c51546b9a6724cbc34183e70d56138ca7482e324a2015c0ea81d929ea53dc3b894fb0d6e1bc452994bd048d1ade35c86b70f3553ee0fb839f06ba1bc435c91eea9ef38ec8c7910b29ee115c8b154f7a12a37041598f9ea9d31a0c35584e329d253d63098615231e458c22d84411dfa4d348b654e983ee2c142e854e5960a0b8aa6ec7430791526609f814126550b5606582d4918319ec10f88c0a91f1c2438385faa8e3165c2e95461a6621c1c370872ca8a719dc26c869ea87f07aca1f544b8b7e173aa23c70b0e5550fea3880eea8770c447a752c589c64b12a0dc6e90e553d767a083371eb941c6ac89070a82b07b49fbc775036d4f76370872aa7a31c2c2b150ed8cf2030c896415b8bba17840ad8ed50a0a003c21b4269a316147c8b1424fa1da093c134825d20c929a62198a69275b18b43cd51c3a9d24eb25b0cb6123854f0605082e70d1a29a29dfd48f003e4cac02982e6a75b129c61386d518754eae6068a5d062230da87bc63517d50986126826121ed4e26004801100f54dbe0f5906aa6d707ac1fb4f598f463d629a9d47101d9207640e8758a6a34d4c1829350a6a74d4c54b5363860a2af29a9c30715614d46aad8cf4a69f551467f4ee78bda3b9a9a5d3ab01e14d169a28c93061229e29a2c3072aa94cf62f487fc8a5f14bc8ae918b0a624082996c5dd29b94c8e26c9490a1db453c8769084a55b309c31a8c24a4db078c0539404a48b010c20c45db8f42176ca1a522f8ca611da910c6490cd5487e186867709aa1a8262fc1bb0372317a668c849108a20c441c8cd106a148663c886a6a42b1e3c39547658f1e1d9439552038f4e4eb41f9511d807235f277bc6390d3929367cd82b3220d111e8af8f9b091645c221eca4d088e46e421e91c085fb0bf477b48d385e2234a7eccc591fb11ed6328911c8c231a943da46098c22182229bc1b10a6d28fe0f38a3e86271d0418952018e1a553a7bbc3871eed47fe387950ca3fb19ec9e051fb8ca24d2a6fdc0251bf516f63a085bc9e1f1c5c78751f58c6255ca8efc64f277d366e2e58d9a8273044409c512d89c24f4288acfb31f5611047d45109a29e45142209146a1e700cc07d9108849f43cc127909084df18ac13744b989723e9a876c25321d944269d380ba9f7b45448a284a31f1912567de84818902125424e84831f753abe7579115221233a288ac39707362ca2839c2bf20e53ebe0fa85d2892712842498fae8e471c8c392918ea2130e545a050d5800e003c03e4fd9a45e445488482b31f393d9e7b3912d1fb20acc86a5103a20614942939026a3ab475415f82b720e947567bf82b51ec109e613c880110913b1e3278476890b43947638fe089031204242849723bd12067e184811fa947368e691d50896478a8e6c457087e47ea8dec009002201f28d6c0551f4d46a621f845708a247ea46bc8d72646149c2869056a26b1854a5d5131a6d60fc225fc629097e4ef2445c5ad10ab222c42a452f8a5e409c29590168a5f14bc296916285e70bcc1868c70a25b3d9c896501f81a204023e1c7c3203d3b4e7698f4ea23b18aca0a50799d1211647c74f679ece0ad49564f679ece0adc83c511795be30041bf8bf2a16342c47da82b3222d445691782b52211443677d826b21253a1e74382b7057e3aca347c62909721a3a835ced3272140f6745845b1f513cd652295749e473a3474784411d2d3c7631d86391a753b4e9b78eca98a33d6c7f4818d211d1ed630a9574809b01343da47c38f863144ab74eb197a2301417d8c249d5f2b7c60b8399180109ce81b903d0a3240e2133c60f2321096e12d82671d8a3ac412e8eb884cf099c134824f1da5099e7578f1084b73c74139825b04ce41aa78ecf1d20d2097c8574f1d84d6094487b46098c12180c8724ed18c0a)))) (q (q (ReplayFast.packedGroup 6 0x172c18b89330f3e197c33b937f28a64c1445188a9113e0294415883110e652541a1834d1caa1c0438186d30099534e06894a724a207743459428a94b0f445ab934316aa07bca338ae3255e0dcc1fe8b1b07962c8c5858317059e2bec1da829126ca2d14105883f101a2294a528b530f3e197c33b9453059239a4517809f099a4b1aa52d34316aa2c2c1e58b2303de0ff458d8317255e0dcc41e883102a62d3c1e88b5728ce2b8c1678afb0d06494417181d91f9e4f421dac3d116ae4d0c5aa81ef28ce2b8c1fe8b1b07962c8c58583170e72082c1da883f101a0b0c3318b38859f1ce4175821f05260b3c1da8787107e206416853a18bba17a437b537f89be2ce29a1c3d116ae2c2c9a18b1b104e0f2c5915343a64a0f445ab8b0b26aa1c6c379839d15c6082c1e583b916a64d0c175804b15f54d0e84a939d042a4b7c8c89339000a3e7c15b82a322150ee6181865f212a4e748c842cf8e720a4c16781c3038a0ee4a318352a4ff036440bd50d26852056151809501c90b3e1498739059e205c40a8831107649fc1a94bcb97960d3a9adc39f1d531c3439844ff8b0613fa139cea904e54be6a7d91cb29a527264e589c9003d24ae4958929003d49b693694e1168149b61c68399161147fe5948cbd06f2323a8ead4a503b944ee2f985e50ce144861028fd8a23f0824535919d0666411288dc4a70aea2c22876c65f1a2115fe233857e9db319843318d3c9ca319843318d489c1b17c42f186689bff177421c4def8f1a47d47874dcd87421cc26c4cbf10d4d1eae8ea912121820acc7e1422f8f5608ba66ece0d19ba39446e68def057a36226e6ccdd1ca238341588dfe99bb38346f58dff055a37341f481d103ae0f9c23783d507a6526c9fb4cd1a4ee1052026c1fb009913ce088851d0d6213ca45bc04b09d522d65748b79025a2faa413c37b062e1ce43ce86cf19ba209c46283430eb222d441e82b5076922d636787390f3a0c5c1bd8cdd118a1d6c2cb86ff116e1c9c413834319a2317c45a83490e3620c41a78f7704a643b410e8209279a3b62876d3cd15b9317e1bd831718bd3376416883919b9433e8fa80d900bd42063ac87830d3541460e692ae9fdf1c2c2ae4fe38dd61b8c2fd4fa387da1a2c3cd487997e21aaa2d6c8790b5a4edc646c53f1e052f1e0198bc68e8b17bc37b4593991a0fda239c7450bf611cc2c94f278b922eaa0ccc38b03313c0e30c84169bb710343098dda9c4314847104edd800a36ca23ac4f523fe51042af878f0e26074c33985fb08ea16522d6c45d0b5a21e4a5d845f1ae52d260c2937e8e9316d45a483128e8b1d143a485fa9d7b1a042634e7f8086107a71dc03d016538c62908e4a8b5f11b40c68863111a16ba710c5291b75376e32585fa9b87179c3364bc3806e38c22d6cbc310f218542d6845d1cf517f615c8e208b5b18742fe845d1bca117c6b984cd27ea16b473a85330b9d16b628486b10b5a13bc73b887f10ee15043e888ad1b7e00b419f81111bb52226235888917a516b624c85ac88db172c2e3846c97a7171c5e944ef8b8e172435884ee90f3114422e8e4e8b5b171c2e486b10a2a16b443c84ee8b5b171c3aa85150b592f1e049801e915f171c2e485190d622f1c4574bd38eaa16b25e3d35b09dd02360468093098d11ae2e585c70c8211aa236c08908d92f0e22e8e7e977b142420c4bb9831a16ba444d24911112d9630a841a969b15049224b15849217a41924b0f801e08e41914ad587d61c343cd4ac7860a4daa55dc4e90d552abe18587a721d9019604d80648c63139c068926100bf017c31845d38e161cb2264c6810ba6073c2644a5780421aaa401d081057253f238ec009002e02da0cbd2230491012e0fb83e70d064cbc7f193390d56138c2748e3b10060e741d1930314ae012c1e58c952a6a10dc0cb871d0ba129ae7f7833f066a40aa3eed11b223e113c76e471d83661704a9f41979bbe49dc6d382e28097295c341932f10060e8c98193390d56138ca7b84e9099a3f8c025837301724f34563871d14d61f7436781970aea2d0a0cbc6cf032e15d456a41978d9e165c054819714c22d342d98aaf16c91f762cb8abb0fba2dac5e3819780d6065a3eec6d50fb92aee5a08bb11a1652f403580a7025a03145e947dd8fba2d5497c8b4b0b662d8c2338fd308963f1a3eec59703ce01ac0cb8bbd177202ac2d980c5178603a423387c110ce48ea0cbc1e7025a02a40cb87dd0fbe1f543e2816b038a03a2557c4670e3e3f4a535ca6b0b2e28d45238ac1154e2abc0f0812d0daa2acc2d98abb0e6e119c0b888a72742064a535c6cf0aea28da38ec6830d564cbc40183a309d2129c38e8a6a958f10dc31885dd29c91c7699788030746129c9e6933914ae19647f1804b0b2e15d438e8ac7162a4d5493685b3161d2f9e05580ad1479295e798933890074ce40fb88030eea1742410d3591b8518c6318843690071a0c99c86ab09c653dc9978e3b09d23f8c02583e7192a200c1cf8cfd00fe10dc52b835506ba1e6c32486710c2a20845f38ff7276236a475e827100de01b41319051219e28ac24590be9d7b3af41328f0297cf4ce432486710c2a129c34186ab09d218ec5f38f1f1dff10fc7934be780de01b4511482197ce554434186ab26721924338861509c6325421b84e900fe4ec48e18da9253a3fdc1ed83c31042) (q (ReplayFast.packedGroup 6 0x36c330906b1d96480c0de88a906e648c443982331e1e0b0a18ac68d16961a0c5b38b4109a2129c33a830d0712198490142eb8bc219a2172c31109b241aa168c4d116810b26309866c858f02b411042c3a4d22d7214ac551218a153213dc15d0e2e49ec1b88233075d09d65b585ab15a503c65488b6681d703ac0de80f08207031499140a584163ad2026c10316aa07dc026946715c501360528a2f009a09d45a941818f020eda026c10316aa07dc585946715c6082c59c81f7014a28bc184804d159e029c26f9375101e17442cb857a8207040c5a980a5145e4e8c0268acf014e078c59c81810cc24bf45714181814a013405c810316a61e8c0528a2f06124e8c0268acf014e078c59c8661196a2beca038f9d0cde1dc40a38b0b0eea0f347cf8f471f320cdc2d08f8b03022d42081d3a3014a28bc0268acf014e078c05c8b3900962bec17781030f7e204c437827b15c64a6c7ca84e3168a49ac321939f16a20a44149846516461d2c5a48185276509ee0528a2f04eb013456780a700962bec17780b9049628bc03f806d1d11040e17780c301d9039e02f878c814b040c5aa80e7052207cc13a80d1270249445858b5301b64abc0528ae304f6082c14a4277866e4252052c27503e6039c14880d124a202941e68b23255e040c5aa938116a61e8c06d8675294e0874585940705022c6c91c948d099a20cc45282770d3d02960f9827501ce0a440689251255e040c06d8b0b294e4d945aa804d16ae1bcc53083db068602948c5827d0586425213ac0e715f60a4c591810316aa0f345ab86f326aa51fc13a42c3809a051c8138b0b0566082c1998f9f15c6450c113839d253217141938b490bde476a13acb5716a6197c178866f2321040ea348ae301ce0a440f983e71616040c5ab820b05862d4c181827501a2529c1fe92af05ca2c6c1e6827b001e0b1c191908284eb040c5ab827501cd0b0e0738291270209d61e68afb05262c8a0b9c79f1895040e081947f16a5040ea348ae31616082c073829103e60f9c32f830329da0dcc1cf8b1b02e6233440682c9013e040c57d80d1294e4a5c02982e48207087c081417396360dcc57183030cbe1e7c585820b009a2b3c1a180e7052207cc1f3948b0eba50ac59187810e6a2d440c283c9062a534c57d821f069e20bc40493751671040e33c83030cbe232c46288cd1002204c40688a504ea0b541648e6900c22d1404f84cd0205039e0f9817307fa039c5aa86f301ce2d5c9aa81f3255e2c2c1618afb01ce2d5c0b9839d15c60bac10583b9212a2d4c75d92df059f13a408242c381ce2d5c0b981f3280e0ff45aa86f326aa02965718b0b04162d5c1dc80a481cf05cc073868903e64abc13d83fd16aa2b8c585820b014a0b0618182958c6e424213dcebb03834b7c94b40e782e607cc1fe81730d122b8c5aa863b02e61a2457180e715f60bac1e684fd220d039e5aa81c116a605cc3448ae315f60bac33c87a30c6e2c2c10580e704ef198459c40e78586039c34d41c182e61a245718afb05d62c2c1e6820b0d4e4e7433282a520dd05ce0268acf07ce24c449a8b1b03822d5c0b98b5329da2c2c1e68373164605bc18b83b3107a20fc418881902a62d3c13b8351069e071410e932115f6087c571946904f60a543cd87130e1e4cc435342958cea036c169427b8ed6486213bc1c116ae05cc5a994ed06e62c6c58583cd16460c5c0268acf02de0ecc41e8831107e20641f386fb0dfe2d54a348ae3052a2bec341933903771dac3cd417383822d5c58d804d159e06eca348b0b15c60ddc181820b058e05cc3c3863904ee2bec1e68b2302de0ecc41e883f1002203413d82c100c256ca13bc21f05a21ffc13b42c796160c5c163417383822d5c0268acf02e605bc163c3cd164505ce0e08b57037651a45718303163607cc585837707ce0b1c57d80d1079a2c8c1d9883d10620d441a78173043a5422163c679043e2f2c16841bb96aa18d40f98b55255e0dcc58d82cf16462c2c18b804d159e05bc1d9883d1062418c0dd883f101a21043f088bb0f461bfc3938b39015a1984163833f031d0b3e0e083cd16ad07061a1947f16a61e7c58d81f3009a2b3c1f38931126a197c167830305e22b8c57d946901a22d5406d8b0b0dfe0dec41386cf05ce2c8c10e949f0ec2232c4188353037607040b9819515e2242a1a1c04d06862b3a167cb0b163651fc5a982cf15c6197c0268acf0f3e0ddc10582c31016201c40688091062204c41c88cd114232b459183430eba1e043c188d90d3e2bec2669239009a2b3c3cf865f068650ac5a881f3255e051c571820b0e9e0f9c16b955d29a60eec75d8f00868716ac59c42d7aada4aa2167c04d0e9e51a45aa82cf028e2c2c3799355104e409c8858b2306660eec8a142cf96aa197c0268acf0586202c406882b119a2c2c32f874f06f61b3c1a386f32552464484a818d29363e7a14bc0451dfa463c22d9162852b087c1a6834f038a1e1c16b4173829e0772026c1ef07a22d5c9a18b551616519c95783fd07962b8c1b98b1b16460c5c1678afb009a0c0c052c04b16a501361e88b5726862d540f7946715c64abc1b983fd16360f2c5918b0b062e0b3c57d873904160f9c1da8291052a0a5c9b28b45294a0edc0e181c1037205b40b994d3145e01345a9868324a20b8c06b82471042177410b9082809b) (ReplayFast.packedGroup 6 0x492c47e8194921315b44b849018ada129a0cac1950bc617c492b419591c2029c0c48019001602cc2cb91070bc617c43358901280e06541848f9d0f73197c4f84195814e0624206840f13f627040ca8a0f16920f6a0cac3e3018a172c0f18171032a1f643dc8151127d240647081890032002c05993290bc617c433580a712020c247ad8f9d0cbe25ec10589b6920325d488f89b291fb3c8c92581890032002c05985e3003217c4005890091d710247e1840d1faa103c5938a0108ce27d2470c04b220e23f42f180190be2002c47588e10b8623e61e581b50ce223e2475c5e3003217c40058189016623ac48a8901879a1dd447cc2a9246123ae0058189121a17d400e85e30be21d3c32f88f90cd62404475814b0dee04d48df48f98b6623e49c58908a49f197ca45524ba79a3c8a920c5e3003217c400583cb035e0aa43359231a48e3f624f8c66113e1484e204840d081e14bc8ba918b230a15e450051e5803217c43c88743055249422c6c40d081e163288fc301014e082c7ad4fd3916e4d224d7c467135d3c8e47a9107139e272c7918951223e274c23390c301563eee204840b081a3f1c7dd84411fa53c8e4e588f500260064204800b0816062405480b5124e01e40358f22a3c723d44e580190812002c20685c30b6a16fc4a880b513a62744054846708223eea8edc0a926f5146e28d9212a23f16dc2c751078d1a102c20680d9099543ee38595388b1f05f42c750e591ea0bbc4c250c581b2493a861c019001602da860c39f0e1a0db40e683fca16f17742f48d88a0df322492281b6a0db1b3c401506381424ff4216403180620154831900101a201fa831d06300fd41a63fb84570f45418e02f80552a522bba800d3fd1f4e0b9a7edc6131ca93dd60f983fc806300c403f4f65aaba0f149694f5791b20dba769c3ab29d923663168717295512ce3b5932c80630154a948aef00aa10dc31685e90bba10b401880db237a43548fa840b09663b2c1f3932f0f360eac3f283bf065112ce274887880630154259803700f900a60148f65005642da014c02900623eea259c2ab1da612cc07d805509721edc1f3879b11b231643b5866e91b3550415584b300aa12e4130879a855718b438594aa84c319541e182aa84ab098412a88d89e030154a2249a98ed63252132c265049a26a2132cf7504ca3d5a769c4e90967015476987b707ce07cca769529178649042598939164610b421b8fa70e5617742f385e90f361d9c37b80e125a60f0c3348c589da71aac535c68123591e8e53587a29da3191c324879a9d971edc46480db101d1826304830f061a28a2749c30d152d395697d85fb0c9a4942715c64b052a184c6ed86e50ce135ee54e82ff14b932d61b095a095a32e44568813516210c2e1858ae8990f1c34a3a4c6b8c8e19349c34bcb8bbe38aa150c2a10d0e4e1a58ecb1d17960dfc1bc8c92861728cc1858b308c13287c56e831115d117fe7688609218217fc85f4c4b8dc21b9c2fd4697839e494234ac6950d2e479234ad1e30d2a47ca5e5cb1106ea2cc255ed3ab157a0c3c1868a9c957b2af41858cfe96cf4d3caa2936296ab2ac45aa8c2496bb4ff492d4b55861633d25a7c30f062230125a5d00115bd2c766438b1d07163302596d0450a424102593c50d1fb52c8e316870b08752c7e10d873295a70a0ca4e42f78042491a12cc2f704b2099483642f7a1ca093487d42f385e6315c17b8cf494c30084ac64a358a865402415c64d105526a612c8f6c926707641734931839e0b9a485c0d3019a11ea46cc26120d2096485748c581b61aaa130c26504c1227e82480ba907f013459641398a2204e2415cda7054a02541734821a53244f240cc70b0e61203e06882e6901b01e401b8286901726a420c48078e161582400c64d1c91131ea4b84e3039e131c32592648fff1d5c964869a8fcb1c5c74947a9a2860ccc81347a3a23e430a34fc5350d3d1d1601b8d7c8e0712d402f47018b6e051a2c3c587245d0c6618c84b510ca000c00294d1086d1b4e30c88648d3f1aec2c085048c8b07ac053934a8c434d74075455982a21f947bb43b986fe0bec76943b58b4650121a7c5df0e890d3629f9510868f14fc6d5434387d207440eb83e707a64fdc1ea431b8a561912168c3e907ce35ea161c581249508b608581fb0d66043c44a87a9045a0c6a13ac34316ce56dc13a80d124a20b9c1a18b6707da0c0c57582d129da0b0c140929720920c56950879a85a30d0c1688b66858709d4068925105220b9c16183d129da0f3456984a7164e05bc18a434380962ccc1828a3504ea2aea18ac373043a1bec1ae8b1f062e0ecca31834e85870b0c51a8309060a2d9c0258b32858709d455d8b6705860b461838b3285872dac0258b670f3e129c13a932f2606034492882e703ea0fb41818aeb280e0a0458f9239252e13948248b4b24b64a842e586770f361bec16183cb036a4e6c593862116c50b0e5a08b6b15a60f6c113938b07822d8c0ee85950ab2057a13ac0db05862ccc3418b6705a209d41e88ad31682198405693cd0eea16fca8095111f3a2d54644910285a31a0c5b3868d05a22d2a13acb6b094e1a0c5b38675062a2d9c5b5879f168209d4965865d16c61a7c450889d18d62d542d99422862b19d45a092cb18f62d8a161c68316ce1a345a58675094e2d04268831515d6))) (q (ReplayFast.packedGroup 6 0x235a2c6c5090bea178c6d04579a63e26aa267c1b3028510ae2a1842a86d71c341b544c5a8d201f2261c01d0016050a215c01d0016531212ac54d0ee61522127c70d1b990656182864482eb095412740a5814a276c2c680a513b605d400c800b270a02d20bac8f5014a276c0ba81950b86130a0cac06908562644204840d098905d605289db032a274c034842b1322103420781751f2615e47cb44c58536272a0bac17500d210ac4c88f9882eb02944ed819513a601a4215899113ae261447a80c30b2e170c2df89cb12a2274426f81e302e203b43e087db02e9130e4e580a912a110ae00e80130032002c4e4842b014a276c0b991e3139d10ae861806908121034872829a814b02944a884c30b8210aa261c0a526be2542052c74f014a3834261947f11e9130e207840d0e9e02947068173139e130c5a489c700d226140658659139616ac0f180a909a6476c3ec87df10de1f1443491fd179e03a2261c9d3139616ac03489850956119c972888310e2133c93540a59396062400c84090016103405289d709861254a3f80b4898701a44c28173139e032c4e585ab03120064204800b0816103420784cd09d223d405a81e30152048c7dd846713a62d242d989c713a2476c20887df1f721f1422680e882e7102c206868109c6130a052c069130a102c20682fd11ea02944e784e50989029603489850cba19e43cf85ab081a103c9c584d113a62d244e38173119e233443988a523fa112c34c406980d20d2403480a50b1e1664207840d0b7a2d244e9895113b6441c4e7801d0026006400589d7271627222dec0a500d2163c1eb8599a9da16f406885990bf20b9a2dec0d10b320b9c0058d7d0b791666009800b2ad64a5c03e81f30b320b743ca801d0026501ca9c815e8b3355ac34185e32b1a002c918458f814a01a406885e3003217c4005840d081e163c92391e5079a0aa42cc877d0b2a545c7ec477d879a0064068877d29da07cc1f6801d0bd6061c0ee95270bf30a042ded56b252d16661e680190be20aa49c085e30cd9163e034858d83ea17442df842b93a215c449341958b6a16320bad3e5124d0296034834900d2029421589db02ea441c4e781ed01a2178c00c85f1081a103c4eb866b0cee1e7c32f858f0466529c407877d0f2a2d244e981950b2e50ac1dd81b5119a0dac08388a50742133406d8e688b1f01a4052842b13b6275c32f9107139e178c2f8866b081a103c95d858f1692274c4e5846722e5163e95d89db13ae1e7c33b89c71396134473492cb1142274c44e858f0b2e493a215c5e30be210ac3368069003217c42cc442b80d200642f8842b0b334e041e782a88857441c03480a5139e10342de89d31396119c0ba80d10032275c3309173079e4aec119877c82eb01a405280d10026178c00c85f10bd605d44b6824726524c843be89d725760f3c4ed866b133e197c0d2c20b212505d603480a50bc600642f8800b081a103c0ba82a916920f3c4e99247034a0d263418aba834b01a405289db0e6e441c4e781ed0bc617c4204840b13ae19ac33b879f0cbe06542cb81b50eba4b1c46684cd114a411c7344195881a482c4e5417580d203442fa801d27024e1c1708791032a05d40bd8dbc832b07b42f185f1036a040413f8fd90eea19aa0bac069014a271c206840f270e1e4421589d301a20b8410e93811372441c4e7899f07aa506441e88411062210ca4689d9032a1ba44e889cb0b3205d20cac5e30be219b43bb40a583da03442fa85e3003217c4204840f07a202942c79465034a17e41e5946705521bc40ca41a5814a163c1e885f50bc600642f88409081e3dd437883cb055206569c093872482036c2a795252425029605280d1003217c4a328195270e0f2c154419583da1e543c894ed06b606948f740a581a200642f5946529da377c0da929680d3441c791924b11c20654034804b014a0d244d389b309b21ee44b2830f11d622a44d989a70cee39a42e189b691d713640628873273216dc4d789a28f7323841a489b303de17d42f185f107a2519c4db86f10cd60c2432f91910b8254921a4c8e1220e17d42f18019001616dc2e085c30dee383405b8349140e278c501865f015623aa1a4ce0d081210341a48a1913d61b54331920e86931ee4204840f20b102961a480130bd6242412380a5128d24262fa801d0bc61024005840f265e0e8c4ae8917028615cc4ab85bf18ed23e60598fd8814b178c005887b261e1f0a034c1951e46492c2f180190be2002c03480a511f2245a47ec35d048d0296adc806991c2029447e8977261e2434034839f121101a62f1800b10f600741e8894d0286251c034838f1d4a3ae419f87731e2924361e8895c91fb0294205840f12120d2c1e888fc92130f444a740a591c217d42f1800b248e2454052871b0de224344849407129e178c00c85f1036a259e1e582a90ce23f62484c3930e36178c0059247261e24244b383ab00d2082c75c49098816103c1a5897b00d224224bdc6cf0bc6002c92385f5003a3b24105894703660f2c1948858921b102c20789c506962432052c0a512ef501c4a789c312eb07bca3340a5922a238498780a500d24c744ba8946814b02944a3897712eb259c0f783fc814b178c00592470602029248ac40b081e25344cc81ef069626b42b683fd094d24362b68a0c91fb15b44ac41959e46) (q (ReplayFast.packedGroup 6 0x144481b45f1a072149c8da45eb8f4a50fa2f1c1f10b8206da2edc70d07490fce3d082ff07e516f63b087790ebd16561d1807e863f0c7c1e44385805e18341c2458f81a637d22bec093277515e635286b68acf00e403d450b840e08143a583c8899f07940f188f2898b3e4c8ab84a322e5130e5aa8b4f1d262952215c7a70c650c2e304830a881f39f4a1d440d8f462c0c3fb440b87460a1a204cf0b08823c421ffce871af10d2e22d9124861f029c7a342fda3623ec2163c1710b420b1a172d20f1fae47842488fc484c70dcc997424d81b61a9a0ffcfe7200e0cd4808414fa3b2053a0b9c38f0736129a0a7d0ff210a0acc7c64113861e44b2005c21d05a90006205840f0016157c0e680010ba1032662a883c814b486c820851123cd007633b82e4801700049af8001003a1024005840f19be02944ac85f10bd6178c2fa893700020074204800b081e27fc0a2812f24364104063c50b207d029600080a51a02133a052d35f00030294ab58000814b06d4000c0010bc6002c92340698f4250fa014c45d23ad006621191fc80271e9c17d86a080030004205840d003205cca3f84cf0b8216cc009856b122e24ec49788dd0846119c0548fc68033133c2e085bf0b663834009856b127e245c4a1893b0cba1314233892f220e520448f82fd11b9004e00e80130032002c2b5892a800310ac000801d00260064005892b21f615d44f64001800210ac87d85f50bc61024207802900d238340528917127e250c2e0865d126a1bbc82c40a5a1f602942ba84c2814b38342fa85e30812103c28485730dde286c2b38a1680d34e142df89170ae2255a014c42b000243ec0528571018e10ac00080a521f601a4014857514364e2c50b40a58312102ca9c8795081a103c2af81d90996074c3c78595003a1024005893b125e24fc9c589430b7e1dcc49a814511ad0006205842b2a721e54206840f0abe076426581d30f1e165413183e3039a053c87d834b014a165c2bc85d528fe133412680c9127624bc46e81e300010326215840b081e157c0e6824d0baa1334a3f80a50af2098c1f1814f21f60d2c2cb81e100d2000401440c78b7e15d450240298816103c2af81d3081a54e43c7859521f615d45084001881210342338029000101a620595390f2a1034207855f03b2132c87d857513f900060b885c707fe0004441888710e2213c3f3939f018a239c48888ef00d100060b881ff114e15f43c1811315b6366c43f80c7019200022bcd0fb049a130c2ba89170b8224d2261ca050b822572126d0fb049910ae2bc84c3141a165c2e085b312b22794504842b02e227dc233938b25ca282c443947f0fc6522448244c38812103c3b984c30a991636a1693e1286915e64ff85f50bc617c42f58571126d159e32e9058899f15ac2b38934898b102c206840f241215548fc442ba20e52040b9898d120a0bf4505434588ce4b92131c40b081e43ec1a589230aea270a034cab900d109362b8856f128102962cb840908161034207858d0af202941a595390abe43ec3c781d30986165412687730a9a26ec502893514023ddc41a87e1270a255c0b8942c849b17d42f18409081e1bc42a689bb140a24d45008a072a4a3ddc39b879d0eb6227441740a58b1a02944ff856b1269029600e800b099e02920a9c263049a3b3a052c42b06e615e42fa80130bc617ac005931f0d961dcc37883450b1e02941d18247098a15ac0a98970898b17d42f187730de2004c005891b02a71f0c262930e814b02942ed8a09142626fc0a9882d108a56642e0895a8b331cdc3d0875a8b1f15e4215931f0d961dcc2fa85e30de2163c1b985f10bd617e449b85bd0b3202941d1820b123517e62bc842b263e1b2c3b985f50bc61bc42c7834506e6004c2f5859900d2029412483a30bf215ac4ac8971137a26340968f868bf3178c00c85f112cd0d161b98597073e02941a285db881a103c5a485bb07ad16662cb85770689163e98f85f50bc61dcc37886cb06e6165c00e840d081e0c9c194839f169202941a2c5c10b1e257c4a18a13025a05c41a2954d2859163e2c7873712b624ec09695712b31163e3d085db0eb6245c468884f2b3110ae2bc85f50bc617c42f5858f0b3224dc2fa801d06520eec20586450ee610ac2fc877d0f720acc7d583391e951ee68888339201517e62f185f1081e15542fc87b91ed241ec15b867121b91ee620783391e9a0acc80646458bea007419483bb081e19143dc85551fba437c159912e8f73102c7e690cb056644a2322c40b0c8a1df419d8fab056644423bec40b20ee3d8c15790888c8b178c2f8840f0aaa17e419d8f6920f60adca7c90dc8bf31024207843f236916662bc840b081e19142cc85bd0a861df419d85f88efb102c20791a50aaa4682322c58f0bea178c2f885eb126d1666205840f0b3216f419c85f9a32a15548cb45bd8816103c85085552135163e2fa85e309864c7c36587730de215ac2c745998816103c81885552059163e2bc85970bea0074206840f0b1e0c9c1948c871692283450487370bb64cbc052458f8af210242c790992326467419c842b2055163e2bc858f253a25622c7c01d0016102c0c4812d028610fc81645798af2130e0d984c28af3163c2c6857884430c1405382208b1f17d42f187730de243ec4d6856b12411636284801d0812002c207858d298a) (ReplayFast.packedGroup 6 0xd140a2836905f205840a985f100360024592836b07ca102c4ee8645125a050c240c12d1e8d102e266801b0022005c00484d31256512c2e789ef0b2e16cc2c6817113cd0f964f084d313e50dae2f9801708f60da417c85f7003600442f280090a1204d40a5841f044a4f4c4df89c1125505860a281610be1054e0a281530be10b364fc84d313d105864aa84d312a5054e4d284d313410516474834511be05840a2891306d217dc103801b0402179410182050012054c205890f0de2236c0a186cf025a270416681fe82a705841b488fb0be2081c0088201002e17cc10185ed11c6054c478850b08fe24dc105908b20ca12b410f908911da1f9421d415382a60dac476415391c60da410380110402080c004821f062e43ac833807702a505860b0834598fe17c20b0c8df099e23cc31988df028a244c3d0836911f6032c2f885ad07ca005c2f9847b11ee236c24088ff0b66241c1a281711106221c43887e3109e1f9cacf816107e9120659288f70b2e237c48985e500121424097841f0b8a120428586591a6e23c2319d3b70be105162f884cd028a512c47f414591f617c4266801b0bca005c2f980090a1211ec47b841f274e1d2446f8b25028a241c46d812f0b4e12042338775209515b62f8863311ee13644ee436b840e080c3f2836b1206236c2b6890e9383081c100812d12df409c80983351fd1258e17783688beb213443980188be317c44e085f5128b00441008203001231e22fac93706d2271c0619389040e080400b8205001202cc3dc894512de078c05380ed0f7e1f0440987db0c860a4c4b494dd02da258c7ad85f51f15271e9c4820104061f0c47149c18be227024e2d4b90d55270e21f8fc893832c942fcd13b0bf117c610082050e3a4e142f849bf8c2656c24dec05d1e7126ee183906a9373029c18292ec936f25b40db49b3930e06da04dc09b0cae0a9a468c677060e23424d7d439020126b68fa925300bd26ae2ae878d0e1e0c9a4d3c79f0cba50aa4d1c7950e5903862d985d1039a03824cfc629275900060008e54933700047ed49998002312a4cbc001216d26560009412932700047f1499180022f1a239c00108e511d60008474931f00046c44879800221e24c6c001277d262e0009498931300049eb498780024f524c2c00128c1260e000948e93030004578497f80024f62342c0010d0925f6000948292f70004a39497780024a8a4b8c00125f525b600093f892cf0004998496580022fc24b0c0011985257e00092c092bb000495b495b80024a524acc0012561255e00092428ce7000433946f980021be200fc001003d17ee00085fa907316dc9e64181909221144188839030125469ce86a6929f4334aa34943928648b24a6cf45067e3e224a4cf5d1ee1251e15c82bb1f85250e15c82bb1fc909de13b90829283092c1008203237a1f0a0a6c14d07ad23e60eb879a918f178447c440f8622103a1a2c59f0689004e33c80128687526c1a148c18e82231a361c1eb155d0bd617a88c085bb0b7447744f78e1e13da18fc17f063d13fe36184fe8637183418d493f83d650ea264c4e3099124ee38393dc926f47741b44935a3d60da2497c0912541249e2d68e12924716b472149218b5a35aa48fc5ad1cdd24762d68e6c923716b471649178b5a380a48ac5ad1bb124462d68e70921b16b4735490980020b2c1b4932a920b18a47c148f98bd228922d1c5a3255523d61f78ac8833307a40cc48ef8ca2265227bc5e909ed18ae3158a8a91d70dfca2a48e7a6ca42aa472c201040a2386830908c91bb0da4149899a91a31984835486989c64e9a416c70b28350dae1038203073e0daa3efc87323f91ee610082030f851df61008017040a002447c4761a9ba0f4a3afc7a1158d1d6e0f483950855103e0f587a7081d1bbe036806f11b5191647d80a912a900760f5801c8c67134426f88fa86d30da4274d51304064ff4102926305c2073ca35436986d213a42f985e50cda17e21b4c36909d2261c4c7866113060c1c2f985e50cda081c1008f7b035e40948499141066625f2274c98709d2239405586ef0c8a18cc3ad875f0eea3e5400b85f30012138c92a847b05351d7e32285f88eb713a447286450c66261c1b48983040208144cb913b17263d9c06284e3131113a632286330402081427494851ece1dd489d46ef8c8a0da44c18201040a0c1462c88e522761dd4a4246459ef61c740da94848c6713343198f7b036a4fea319c5f922761dd49db45f9840244822fac333031d0dde2cb935e86d325f41b4897f123a0ddc4c983870bf217d44c08317104e3ddc4cb882f07a220a44a4812d1d010dde1bb89610402080c205437786d225fc2fa89810c660ddc4be46338c8a092c319897c8c8b092c1b4897f0bea26044be83ab06ed0da648e820704061f944c58369073e15b44c94369840e080c82883688c131e7c32f875886ef0c5c1bb45f992fa18244cb86cf132617e41d186328bf317e4992894886ef081c10083770416425a319c961041617d44c08207002208041018009073e25fc18b90672106095c03e8eb68c1317e41e889488bf325f448e81890d96081c00d8201040a0024096814303fe17e47f482af1ef63d022fcc205040e1b2c10081ff066a0ab4809418183020d422fac3cb079a08041028f7b0be344ec7ec450b830a142a288c5f10a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216489a8859050227b44df83a1268a19bc3ba877113a6013c02a87ad05c20f3c1dd86ef0819274e9a293fd00f22d6c0038035154a46b420692990646274c1dd894c954b00d400383ed11f241a24f6c8590502036c1718a2307760f0c17380d7101e0fb403c80350cde1dc43cd83a9268a2364206485990b20a3c1fd8aa490b30a2411a8233046e08a442c861513da55d492881cf154b4a142e8485987da2a5442c8ab5154a19ba549d36500be2a4a55ac9e9298e36a433787710aa22abe2b8935090b32a541f680d110b24e5c1ee8aa58ed62a4254ac2db0d1a3e9c549d523055a0d2a548c79b0e160284545d52305722a1674d8a8388c6112c747485998d6034442c8cef24a12166337876b01a20fb450582db10021e6c1e782270e16057c05081dd01fa3a8a3d1c7a310b2116c3fb4a2593d6053a511c82b05c52876165836905020ea417187150e2219342fd49bf850226fa50dc2d913361cca50cd07d055e3db250bca85061233024a6c2ad057225324f6c2cb06d20fb432682db13d9283e5078a1715660c2469d4a17942e0c246dc8caa942f2ad453e4a0fa396283c56083091a91284e165836907da0aa43399280942300146d34a0f8da2472c65b8309150528361e083d294170f0404b8da69413252c1848b9115a2013243dc03710f600844ca82e7001e4d02503c02105cd28161788c3e9407196c9b248f780ba23da500c1d103b604224ffc1d3130220524fec6f912f60272176c2ed170d1e663cc86a68fbb19cc8194443a9e2555a1a5c7dd08860d2c76f44438882110c771473d8ce21cf42fd49fb93061cb24fcd03d1f6527de9e19246812b0b9c4ca81d9012a32c415449d793ae0c141848ce693a31a2c4e849f593461a9a4f9c61728f527c62ee824691fb18bc47e49ef8d4e27aa4f6c95f0cd527ae58e89e9060e0c24542837914f127a64f4830720fd27a651483091661279e1c9838b12c5279610e820d03ba255c0cb49dd807a034410e820d257217742ef802120924e1c05d82a913ba016ca1849e380424b6a4eec247130e255c0ee49db96520c1c59f49d9801e26320d6d57505c5068e0d681a303b926fe0688c6b137d275e55283071525274e7fa89b493a31e5401080db0c8e56344cc872c939f41249e549cd80aa017c800499b87da1adc4cd49cb92b24eba4e4c15f03b9271e309867112ab199c2bc876312a9270630a8670937f33bc17349b997be0c1c5f5495f9306257a4dac54f26a126c6ac9830705e2314a4d5c03f2811269635b85fa934317742f48878933b1774124497986aa530a4b5c033281125a6aa186aa92c731741788cfe92ab4c242fd49538e621ccc30989828f53184c33842778f5209da4a5c94b12a6288c09a8a1c92a704bc0998a3c929728bc53e812d148525162258f90928307b40bd81b6926f0ce419e9094925b42549159190925740d4801917c92333daca21908e922704740af40f195222a5407847a9867e1ea2487cec322d50ef61de8186920f513c48344718c1e00b42384907a8a24542481c015132923865bf88e091f34d6419347bb8f7623e47e582b3224d23e615a82bf1f0111fe329847e8b17162c47c48ff8e82061a2ecc111031a009c2ec87cb02751eee7b187bb219123ee0c1817f003d23de2ad93f08a7314e478148f386fe0e6466548f1973646b422a48ed83da50c2474c6150001238e1dd923c91bf155c2c1858511bb1e6c4de84b891b70cdc9be4887806a4972441c883110e415c295903e910f144c28a904491073d4482d487187fa55049508b1690d31a0c1f381f329da0344990886903ba549c35385dd0bce4c243b5867090d34e041e080971b4e4ce2072c3e706ba0d6c0728314906f1c3484f480d83ca0e2c78347e7818a19dc089426ba12a463c1358efc8fc703e4079819b03b91df61b98f2f04da406a0cdc19b24b91d264de84368e3b0c9c003821a8ddf000ca0546b5800609122ecd24910ee1762322c035028518ce3078335220917e631a863916f517de93a802f0d69100e306933b080517ce1ce88368be349b46748b290726323a2f6c5ef0bc219b22b6c0031c7d142e20c841700064a0a169c0c50cf60be416944cf8d1a0fb493f44ad8b6a3eba23ecce9060e348a205c7a10b5602a40cc4221a3ea1e320a2c1ab010102ce406807e8037187494840179356055c2af4011803623a40a2801b0022005c102800912c626d4110899d079a0f4446e894b0166029c7bc4221802e17cc1f782210f4e26c4340886909c60f4ca3e850b08f908861f783690186081c102936b108a204c205894b07a626e4a6e84cd02da072ca38822088170da41e788dd259a21a44d841458e3a1d3c2fc401b928a4e2400d86ef11c601ac48c401b928a051449b801a87cb12948b0436b867e40a21a2d13d22fe0cd484642cd9eb63e2c19a8f9e82c317942f9866c8037081c100801a82a7454c8428335226d05160a28945126d05160a292c5002105160a28369040208144a281530ee205844a0897311c625ac3d39289013e3f620b0c1530ee20f443be4153928a05144a083690bca17cc4b988e312f219e433588d30cbe1df44b4936f079625aa0a2c4cd257a173c9d2877307b900462f8814502a6004200dceb51b2e3ba2008c4cd00224af44e64011802e133400d80110012134c95e89c882a705142b685f1059a) (ReplayFast.packedGroup 6 0x2542e1932e8427208c10945c3812a0fb41d180db021a09f417380d52542203c98193fd1d76011438888b71d4509d697a81671d0509ce82e904308b63ab2109c9f9057a3c4a0d4cb6725ee058e1bd838d142d02560b1810d008a06b404a81a9079e4c04109827d046627ac13992db13a109ce1e785df0c3639245644213879e4c040228213007a170c4cd421385960da492385df0042240c15441a9812a058c4f4810d008a0fb41ea83bb053e0f0c0d48273008200dc109828d12660ea413a885913262aba13ac9e90ae24d442e0855084e706a41ea83c30782058c04a810d035a491c01082e7039e0b2c1b4899527fa27a4022940904e606dc2b885c126a109ce0d9811b133648fc40241a987aa0f040b1809513d24d140d6810d04fa08cc11a82d913d606a4020803d157604cc2f1935083530a741dd9345008a0b2c1b483ed248e007c30d81a904e609d47db4273835205140da811f04e626d204ac163021a01141e983dd07760a7c1e18095000600dc1098883051a4ff449983a9139e276a499c2cb06d254ec22980db12660dc2441c10d012a084c0b195b507a60a7c165836907da08dc16d89a51105025608681632b6a0f4c14f81ad05960da4923861b0042220c4f98283012a2b224f9c10d248e008430d888305960da44ca800f27fa27a402289db0aea2d9a4edc72b1646552a441c1ad021a09f41198ac884eb2aec19b9199057a3e820b1c10d01a2220c0b18275079e4e5c23eca1b25b509d60b1810d01a2220c0d682cb06d20fb41e9829f08fa010401e821313b60a3411b823305b617ec4af92ef0d6e09d24edc10d01a20b2c1b4827d05ce227e06d85b9927625c223ec3d3053a058c08680d1110601140d682cb06d2491c30d8021101e09f41198235003e227c23e873325de09d223ec14702361ccc2a392ef0b724bdc03291c708f9227e010889e82c704340688163110700dc13f8a07248d058e06883dd03da0f5414e829f021a01140d682cb06d20fb49cb803d13c61f3c0da81af1426203c13e8235003e047c2a780a113b627cc4418ea702c609ca564c73316ce54c497b4ac7aa1a047c9834275a5ee09d454a82bd28ad2a5697a8e8a91e723cc54a4abb9e920af481d4a95870e32f24f9d5a513e6198c87649f39a7a0c1c67c49db93b650f4ad249d7878206841ec49d1a38e275a34bc11f036a152a0d6c1ad021a185c1658369248e00144f98a2513a21a5c9574a2584fa0e8c06d82e293e727cc1e68da69413146c9788165055e3a2a4b5cfa9055e443a3d6d113055e3ec234ac5270a52148c8f8451b9e920abc80441ad821a11bc30b82cb06d20fb496d9247000e146c0d689d127fe49440ea81cf0d2a4a140db41ad8a36043430b827d03591c464cf84368d2b0f4c1ee88f929b9146e08686170cb5114e38a87110bf5043628d932f0a3604343d683a301b64c0c34a828127fa25ac03c80390bfe4ad422988b7206925ae06d896b05c5251e3798a0f128524c6504814713a5146e49882870466146c3d6944f021a27aa498c9470d2a043414093fd13d215c49a88993126251aa4c9c2cb06d21a2c34389932971273e16583690e523e8c4cc49779a9a02dc0af808e8ca7194c3cd4947821a1eb45b38947256a25dc392944e9337048c4eb497781b61a5414082e72a12251c0868b6705960da44f489770ae64d444c585e292ef043434a89e901b60a0417381cf16ce15ccaac9350928f036c34a810d139d1a563d690e30a37043405c8229836a4d7a086c2290d2a0434114807501a21eb4165836907da251c4bb8287046e08cc28d899b144a25fc0ee8a95205e38a43994a95a4b205242a28732944b3164165836907ba0f4c14f89990e65266e95a80ff08ba40d24a3c10d0452251c4bb94870e6525de140880f004252ea4a3c22901f2043403980d105960da41f680db270e41244bb86f9023e251c0da93f5290e152a4a3c0db209243cc1ee410d8452043434ad407133504363d6810d0bfe115c95a45ff928e5622086c229021a1a5407d85ff036a3eba34ac2cb06d2529c9c382370466377c3c8802112e2268c35e86e1235517fe0488a24821b08a43d680db101e08dc1198ddf021a146e977944e821b036c4078233045208dc6ef93870f5a17fc03980d104960b2c1b483ed01f603e404889770df2043408f8a95031206d44c49063087a03c491986952926413c15d8d990a5a146a54ac0db270e02441148a2580ea02ea114c7ad07da0a2411b8233046a2b0416d822928d24a5c91c8091125e1e6c5128f6f154a139402f422985121eb45608235051e2a5411490e305b60344165836907da00fc048892f003e216455d81ed035e06d420c811f0a952b069b2805f041d2aee01f9458952b0a2411a828f0f5a0fb45498a95154a028455a892f04522164a234ab5a56a497c22d89472b0655f2552d52305765692512c1f301a20b2c1b483ed0796262472485ef0e31288e37986f5079a286e2ef8e4893a73d4c7a082bd1ff52166394879a8f5b1eb499787ad10b20a041d180db28ba288a4cdd46903e6036c40782371bbe4aba3d6c99b13a61eb41438235046608dc42c8a1b16b6289250dc2cb06d2274450d499b8f5a0a1c165836913a208dc068899b0e66274a4f6c9ed057244524f6d0a7215e110485449d3937e2d9c2ba89e8937f19bc3ba93708f5b)) (q (ReplayFast.packedGroup 6 0x244c2ee85e70bd20aa41e786f127620bfa083c001119203441ee823f020e5504950827b05b62b5458b427b85960da413d82e6820f08fc00080e3020e00c406d8ecb060a33f4a2283498e8a13e211fc00111920344ab0810787ba0b2c1b4892f2872041c11f8ad504f700842dc423f87ba50e4083892f0002232406883ed01b63b2c11f80fd07a60f0438981dc847f0f74a1c8091017600fc019810700023b2c11f8ea306920eec13d84388693000404880bb006600fc7518ecb260226b2083c92f0002232406883ed047a0b9c1d28106860b3b2c1d688bd2626513a17bc26d089e48dc15d8f6284db0ae415e95a525aa4ad4a82925e82ab085410b800313e1041e34585e281c700041f6864d02aa1dac08383cd1b4e0034071865b00421e6c41588fd265d041e0aa876b0c9a0004083826d1b4e0034071426d800205543b581070cce085c16583690c9a0fb4341879b08a60d241d7826d26921dc41dd83cf06920b2c1b483ed0d061e6c22992ef00020ebc10b82f7060a02e4271807f0e8e0b9c06b871113da106c9d843058002085c34180d10c62208c001943924aa27b217bc30517be2b645ed84a726420874475410782aa1dac505800107da196c46485dd004203443cd82e706ce0f4c40081ed272e0bdc08343678cb600840aa876b0c2e1dc450583bb079e000446480d105ce0fb43cd82ff0fd20d9c0fa81dc9107089c947482385960da41f6879b05ce114c317824685ff26e417f8303192505560aa804b0cdd1fa658b87479f9e08f437793b08e3b287c1848ae882ab282c326800107aa0f741e1866f0ce2325434186170c261c740aa82ff060229e454f820b14f228a41c78747075e2a7436790b28e8f2b541d2826d82ea2c5c13641558002282c1ee83d5078619bc64a871d0c9a058c0aa430597be0c145254155800219bc3418c9507ba0fb40f886ab09c61d240aa8ad50e8e0c1450f85751af51d1e606857515b90556000807f0ce2055430983dd05960da41d28953074a22f45b0929d2396470c5f2471d8d060fb406881ed2642077491182470e270d9c3cd43498d060b2c1b483ed13061e6a071c2cb06d20fb4341866701c653d217bd30b01fe0d9c0ee423da612091a0aacc0f060a297a071c79b2612114c123409586923d82000c0950096000200bd299002d03560719074816f3d8c15790768003025499c80950002498c119823702aa377c17b80b726ce0354165836907aa4d244c293cf25de053a0aac0b7012a00049318233046e4d9c1ea83d30cca1dd41098155039e07543f44231847a0ab450c82311d0902de05b9339012902de04a800124c608cc11b80b71bbe0bdc9b3805703aa4e0434182cb06d20fb403c8b5b000e053c977871311f20f2205bc0950002498c119823726ce07549b282cb06d2017c05b861708de09f40229247035a001c1e4832725321c7400b85ef118e1ccc54040b780024d9404a926300be08cc11b936701aa07549c0868305960da41f6828f07521c4c1e488f9000e02dc92a84f88e271e3c77281ad8c921d1c2fd4001812a012c0d680952672199c0008cbb035a0b2c1b480952672199c326868307da1dac3cd8983000228743ba877129760a1c11b8967275e54342a38a80835b1c4c0d647ad80062762389c04b0129170e9d787130bf506b60008095035a00dc9238617267106b61ea83c3035a000404a83ed0b864ff493080d716b601e4388803909f1170e1ea829f035a000404a8683046e08cc11a8ddf16b6170c4f7944e8b8701e401c8b5b0d061aac33884e3269a13e22a7c5ef055113e627c82b90a9e3ee42258fc08a9f115c4e144f989f242d422590be89f3115ca8543499ec611047b641ad86920252000c0950d0606b400086a70c2e13e41e68a11248d13e634184f90d4d00060d680950b864ce430b864d05960da434183ed0ed61e6c4c184530ee21dd4237804507520a3411b82d9000254349d7854f1501170e04a9339035a13e630b87cc835b02540258289046608dc1478095035a4ce43268213075106b61f683d5051208cc16c80950d060a3c1e1829f046a0ea43538859288e27041a483dd07aa0f0c1d481ad1521084e34182cb06d20fb4333895e835b275c0d58d4d1391058e30a87cc821b28bc2ba8ab2812b04340d6809505ee170c022889f02c6501c512897507960f4414682370426036c92881d903aa01141658369007a1f3c96d81af121217841928823024e06a450784f911ce20120d4d1190562474a0b1c10d012a0bdc2e1889f035a0b2c1b4888327fe0a3411b8163035249443c88021134625c42f186bd235506a60d487ad13d227ac50447ad808a0b2c1b480411be6262c0d9890926a227ac08d896b24521eb20d4c1630f9e1cca0b1d34501b62d9c928816301aa240c0d48df3141227a2481c03d016d227e17b80d1270e278c9cb4883821a011404a82f726ca06b413e82e305c2035c7d3880586960ac4ad242f7806e09fc17b82e28b8702540d6810d05960da42e19407144a0a3411b880528ce072c0e792510042268c4b885e325ce0f6a402d4ed008a036c92880d51c76084a2e1c10d012a06b41e983dd0e86170c9ff828d046e178c9c39251268a075406a83c91c761c7439981a88e3b4b9c38e45e385960da406d86871332268a2e1c3dd021a0254165836904fa0b8c010889e812b) (q (ReplayFast.packedGroup 6 0x526c40294e3087105ee19083eb011a00f40bd800115363a8c0839247293617742ef90551b8a07b472283d318060ac4a6e84ed05da09ca190c08d008a023401e951702f602343e780010f6e2a6c01e8693051a526c35792470bbe371440286fd06411abe1f487930d5d1bf60a288f72a390c860468001153605ec01e949b248e177c6e288050bc21774500905503da0c82349c001043a530c1068ea301fa0aec40280911b8a0a8c2f383c1032d0aee10e820d0ed6545c2b3408d82f6000454d87b7011a00fca8b8289051e1a4c2dc835504762f0410e820d028a0aec10794dd20aa07b41e942bb851e0a244978302811b00043db817b05120a3c54d86930b72087410683a101b60d74132810706aa08e45e082030696028402f80d3011a03f40a28703011e26244d883d3110642f41e082bb201d02360008811011a4fcc1568e448d270004a61834b1b821126349820e86970004a918aa5055a503c1a5417b80022a6c224803d04020004a5183d507ba491ca4d8d7102f607b405785dd0bbe37144029055137a03d44c484388893000454d87b705120a3c10e820d0dfa2f0411d8355020e0f541ee817b03da06bc0a290551d46521c22446fd80021edc144866f2986083c55286939b8a00fc345c5df10c91a1e3b68741245e048a318c3eb28021dac30b846f2aea50543cd83d329ba178e1b18359051916e63b583028b471e3c1df83708acf4c240cb436d8c2e17b44fb42ed825a0db41768ba286db0c1c1788b8086430f4c113832729b90aee15682bb15590c0e10e820d06ba0e8406d879a86031bf415d956485c7010494885df1b660a9a137ca67272e07b41e781db102909963b6879a80ef37440e78076828b03f407a81dc820f539c1838a0481c70f7403dcdd128024e5c0f68077a9aa179c0cb40018002038c083807724c64e0498c868304ca01ec0198567006213e2083c00101c601dc0a2810700fd051600080e300ee0b2c1b488c9270e529c3c8802101b6051458b4107a70e529c0f994ed01b61a2c1fe8dde81c701dc9b2826f01c64e047e940e380ee4d9400080e306060b8c17080210d161ff410b820e81c7000403b80e304de1dac18090fd020d09be1378077000223249c394a700421a1c336830281c7038c137c07726ca498c02f8001060609bc96a931b060b0d2c1578a8484df01dc931830326ca017c5498dc1046308c415c82af143202dc2278eb281c701dc9b2800104de19bc18182e305c2036c34581cf0ffa0ff4071820e860701dc9b2800100be0c0a137c077000223249c394a714c209bc181cac125aa2012138c20b143209c474282af1d650c0603b83ed0ed61dc441b80db05c649443cd81cf06ba4aba12cc6650cce1dac11fc4530f3507063c783bf06d905164b8893b07aa0c848d1410787da0b8c92880570479038e10b82150bba0084001824705c5020602b824680ef0004040810701c6096411f80db04ca01dc06881c105cd01de06d86a7240a01dc0028033006a00dc4e9814507960f4453f82a9246a2f2c3678942828b0c040a28ff286031c741808303146509660408107000209641e5807f2a82034415494650bce4c2a132c00d0f590966000810701024b0c01880e307da0c1403f90d503e621a432289d30b4621c4a84930d288a16e413282bd04b116e695a88b50d26411a2d1c10701020004769807e86932b7c5b8812d17c10c1604080911b3d0bde8599097066e3fb2040c10701c60c1411f80db0d4e041c1828081047f430441b83fd05ee0eec0f7876707b502060838081252e038c000920506920b6c11f92351fe616e418083030b4628ca2dccff3246a1c742d1d3a914fe085c367812d0c3653021a4c001020e020494b80e3256a497c138834907a24a744a343498e3a48141a48a7f12620e4ca2783fb264d0d2638e8ff303c2481491a879d14fe251c367812d279a16cc76085a318250c16083808101c600041f6830525aa09b47e7834927fa54240f7821706cf17743a4434985b60fb47e793fd07b60f0c10a80030e210c1607190e285ff01ac52d423f879608fa16dc3cd047f085410b8005197102060838001125e020411f92df05ee036c67e89ab05b64ff406c81c085ef0ff41cf889315a903961fd80e4838307dc0e0423f8102041c06881f31eea036c17381c181ca4cba040c92f000202049fe81c125be08fc06b89ab05b7038c1f68711154908fe04081c101221ef408341c181025424497810701c600041f680d103e6070491c82e70f2a008446e82f68103041c071800107da0b647e782ff25be08fc0404145825a29fa040c081028a0b6a17fc2d9125e041c00083ed03e60b6ca1c823c85ef499c55242db8796068472481dd0bce50a204ad047057a0aec04a426d84da2a1213dd2b505ee497a083c10701c64ce211fc03f1549041e00088c901a20b2c1b483ed020e07b411f9397006209eca84930d288a21ec27c427b800223240688107047e4e5c029944500620d2211fc0011192041c0f683ed034202c411f930d00f908fe04880011192041c05882cb06d207b41f680d1034207744ab823f04f60004464810701620244165836903da0fb406881a103ba255c4979223047909ee00088c901a20b9c1d29542847f00044648107012202c4165836903da0fb406881a103ba19cc4ab81af1d9627747e792232852) (ReplayFast.packedGroup 6 0x7fc23a83210a361c4c146447585460a9400285df248d07fe03d83a7079a00041228a71051207fc5878b1488870ab41d943e194c618c20ffc001048a29c403d83a709660f343a3808d07ce0a243a28d570ee21dac98482490dde25344a482af03fd0e9e000824514e202343378321051a0a3ca61804505d90c86000824514e201ec1d182e5929e15d43c9427398fa0c241788a74848b023403d81f30202033ca0083e714ce24e40008273079a205412284250641091603d83e703e600040468a6704e60f3440a8101019e500449c9469048a011417283a708861eb21d3c08d00f60f9c0f9800114ce09cc1e68815048a011417283a70202033c05f9401127218d41f084438d0e1c4440243e199ae326c59f8cc9175e34241f0816f062e07842e5855885cb0234a00807b03e60f9c533893900020f3440a8101019e1dac388830485c72e445688b5284e701ec04681f30202033ca0083e714ce24e433783db04e6109413d86fd18b109ce1ed866f00f602340f98101019a033ca0083e714ce24e40009469048a036c02284750f72129c3d68e5105c60bb413986930c4e1c441d3874b08fe0b9419b845723350b8e022808d280201ec0f983e714ce24e4000929105c617741d3874908851ee6046940100f607cc1f38a67127251a406d8001048a11d402283db0cde040406680cf05da189c38883a70e9611fc31a871f05ca15d459f47ad98ce0bc46914367a52206741b34793a83e0c241788a208e8f48446214713a5221bbc4ce44b389661c4a3a2c0010512355c62c471d874627ea389cc43283e04b48cf46278c4e1bf61e187108c632a241778c4889670c2417894ea88fb0a3c146861729bd11d635b92e0884b023403d83e7008a085c2ee86170e920bb21d3c3a70fa63f821d3c2af057a44ca190cc5904621dac388424583e60404067940107ce0a2412480771fb212cc984408d80f60004046824506034a6c53841c187ce4abc0e681c10f360d8c1e44245811a01ec122868925bd091603d808d07ce038c1808245015e02c40d081b512ae0514a37424580f653b403d83e703e602340718301044e00041d394391eea036c12288830f860c8421283cd1d3e1f9427284350696521c9d84425800201ec04680e307ce07cc7ba80db0602089c1d39439048a0f6c33784e5084a00fc1a58711086a05742d14425aa2e02ec0a2809102ba40cc10743a784de042401f897a86030da43dc82f112e5091647e824506b61e6c0478145078a23fc7b242b180020e9c867820e81c70e74147408d80f60f9c000808d007e038c0088a71296235c4144828f29860fec0cb82b10ace177405c8977083e0f2c1e8847525a5038e0468dc100f607cc01f83e7000235c493394872a2e17742ef85e10bca065c6e282890f860c04190820f20aa1abc0a281570ce60c9c057888308c61fda046c08d00f6531c9e6408d811a00f4100807b03e6038c1e683d125b6526c23e85dd2872089c4bd84250211038e03d81f3011a00f410083e7000219bca8b92db0bba177c6e280e3028a18c40578673100a1abe4de84388c63023403d800125b6177407185df1b8a19bca1c84258ff22012071c03d03e60f9c527808f017606d4a37408d81c600040468a708563000ca58922281c701ec1f3800103e6038c15883cd07a253b4a1c822704820c8c3e18321069609bc25c8ed311061e8c3b388588563000433784250c6202bc15182b08c630d2c03d83e703e609bc337943909ca1c4449782b0884b0d2c03d83e703e609bc337842505630ac41804425879650e425c80f503e60f9c04883c103ba23dc18a436da4460902190cbc905e22faa158c46308b21092137c34b0002204482a82ad0bce371472240e38002023614494c3069501ee071804501c601ec000808d0f6e0a24147826f0462438c30a85b90f9909be00087b700f60a3c1448a9b011a017c069939707ba16e487140e380f60fac0008a9b011a04143db80e304de0bb41588321051a0284a8d87030e2e26c4132812286430fac54d940114ce04143db827d0742036c4d8832107a64e5c75f84bb0d0e1c42190c3eb0e860c84a6e83590f350c8631383bb28da1f9421c42b18002023413782ed1536299c03d83eb280204141ee83d5272e3afc25d84b9086e017c38a85a30f3509be00087b7011a2a6c03d80e30c2e0ac4923800527b618c2071c07b000202343db8289051e2ad42dc866e80f709bc0228001153602343db8289051e0874a61820d046201ec0718d570e860eec08383a92612092400686ef044621649d840e380022a6c04687b70512530c071823084df000454d808d280204143db815906420db417694c3051a09bc4d886af272e076c25d87fd0d0e267a357c3d329ba2bbc349c693248e000c003885b086d1a4e2ee85e11c0a10da137ca9b020a50041b6809b04de0f4c1f487430c4e12e44d8812304ca267c21c870b0751189e001800d27d6491a1b6c61708de491ca0a800507a64f6c1b694dc864300043db808d02b22a6ca008a67020a0ac417683d507ba0fa49cb81ed1d7e12ec0668749086a17742f385e90c5a491c1538007064e0f243a5929d0c4d0bb6ad282bd15090ac6a00928508de0f740bdc1ed036d0566000828929862a2a046c08d008a023401e951706420fac046803d0402000454d817b028a05640ae89570122)))) (q (q (ReplayFast.packedGroup 6 0xf2203dc6b7285d008603d808d01c600440a189970d4e0084340804525b6491c001843705d9050e03d808d0d5a038c00086a70cfa06b40e0820f028612e20e0c00100f602343569585044609ec00684b8835b01ec04686a70cfa1e440718011132e1ab40008289035a546c00682a7041d06b6144828f060609220a1c003001a0a9cadd408d82860004071808d1e6229220a1c1430c2606b403d800101c6023452483e705e219c4352864910b24cba0a1c08d273a01ec17886a5192a06b40e08245028618544328003288e10e20a1c08d01c6000403d8a4905e21a940e081ad106e325412194cb028609c60d4845701a9050e9ed864d1f4a20ac00280150f460f2c0a141c19b820b3a0d6c07b0002038c0468a4907ce036c35582710002038c0468a49265e01ec00080e3011a292406d94f312a206b40e08dc102b10706000808d01c6292403d80db035a2544a7994cb03820b3e046800101c6532c52483e7017235341e581af1d3e1e8a0d6c3fb07ce19340d683aa84e315e496c426f83521c940a741ff900606a4390814e838309c440186cf17b106b650594d502c607741af879a82b306a438f8802811b038c008807b000202341f381ad0ee21dac33386650e3a036c3cd845302b2011443282890006037a0acc08d01c6004403d81ad0cca199c1f3876b0ee21c7406d879b02b2491c00181c101c602340d683d101720f34000807b0cca0a9418241c1933e10e4387896682b3038c008807b035a1994333808d07ce1dac3b8871d01b61e6c22983d1017205620d6c001011a01ec17886a5035a32540e041ad992a0234000839d035a011430a88652a060a220d6c08d07ce00041fd839d035a07fc17787cd04de0c0400082ce8603526c182426f80f602341f382f10d4a0bbc33884c704dd0bbe04681ff07ce00041fd839d035a185c167c2890ace06840ac41ff811a0f9c03d82f101c602e40ff87cd09c60c14137c2ef00be000c136d247051107fe07180b9011a0e7430b815883830a3c957828d08fa185c0e581ef0f9a07041ed41ad992a192433886170512065c1e2955d25a1035606a82ad05723dfa0b1c3c305490236071801100f600040468163008a11bc30b8343248e000c00293db035a1dac182899f05de259c21c8681275d076ea869306835b00040b18617248e00149ed8007000611bc1a18045011a038c00883d5060a325433881ad087217bc8d183270e2e3b420b1c08d00f60004144828f043a08340b1876b0cce16e498494cd02b1058e00080e3051e0a24046801107aa076c30a8c95048a058c0d689792345076e00080e3051e02340ac83a102ef24942ba81768353286415682b91f090236000949b05120a3c10e820d03521dac2dc808d261206ac0d081968353526c144821d041a0a3c000940f00f60f741ea81ab034237041a5805f12f20284a6183c902ba4c5425d81dc81c7076c0d481ff008a0bb40ed940100f606a43cc80e314ce3afc35684b90d4d07fe07181db14ce01ec0d481ed0002316447786a683b701ec0d481db25b6008435341db80f606a435680e303421e640f6800103b61a9c1e587950f2213f446e820e83b7000403d80e303da06a405780b103421ab43cc814503b6163c49a826d0fba11220edc289178218ac35341a980f6038c0f6858f000206a4533940103b64e5c75f80cd27b60bbc0ff8045060908c62f188f883ff01ec07181ed0b1e06a40ed940114ce3afc1778001272e03349ed8230835301ec07181ed0b1e027c057949b016206840d781a903fe3704045814504da0f4464a8749069509b649a87dd069507fe03d80e303da2804a4d82f10cce499c13741a981c606840588001281e526c05781ed00f60a241478203043a0834911801f035203d40a289e517820aec64a41a9843a08341018001262a26840cb839d0b720c7c1ea40e380f6000407181a90d5a1a9c010867d042e07fc62c82a7000a003443284b904d907fe03d86a70042085c35680012b0a50e425c820e835301ec16780e300f64b7c0ff83e703e6163c180876b287206a2180c07b03fe07cc2c780e325be50e464a8dc1086e0d2a178c6ab14ae28520ffc0e300f60f741e989350ed6199c1f4943903fe21e449d88c485df1c444d4843683b707440ed8100848b08c40b18a8a83ff4c6c03d84e703533704388834a81c701ec167807b28720234353802101b64b6ca3483d300f60004144828f01c60e741ae83a107ba036c93940e394621a9a046d4390002526c144828f043a0834046876b0b72037a046c28907ba3254071824880f7000403d808d03fe07bc1e583d10cde0bbc1fe824514e21d1c139894f073a038c36784750f260e4c0d48df314110bbe03d81ff07a20f2c000824514e21d1c1f0827312ea253c41382b185622a3c1778c4e85630c241788a64848b01ec0ff83d10cde02341f381ef00020f2c533881518b20114a008ebf127220141b387490e2206dc2f385e90b6e1d320ffc07b000207fc18081ff011a01ec1f381f314ce500449c8689084a07fc03d824507ce07cc000808d14ce0f3440a8101019e3dd406d9401127231643b5879b0e2e1c5421d8230848b023403d81f302020334067940107ce299c49c81ff0cde0f6c1228425056209ec2d1899f0e91091603d868903ff023403d8001048a29c43a383a7079a12cc3c983e106f2) (q (ReplayFast.packedGroup 6 0xc561f383148e2b192c14a43b98cf20ee2389c31126dd1c3e1f58cb48dfb18e490f46b9a10e458415f8f8e8d6b00047f49025057e3d1a010c51f00411a5634a8b2c8d5f405c84383332271008629280208d2751fc03f468ba2c6421c19f901686fb4a4c1be46898d8e49e491e4687808a0a3a318c44d235d126e229863109363ea215ec2bd168111fe23f8ae286fb2ca41be8b188cd70e541be8b1a82ff05fc0a24183802a060c6de463188a646da1ebc3a307ad189e3ce86cf0e4d17fea61828885db265c353867d05d917de2fb8e9109123a622fbc4a309163cb22f1c6671396259a2e1c5e3027a17fc2fb85c28bff04f43cc85fe8bc71aac2f186ac8bff51e44cb89f50e7e26622fbc21d041a199c332895513f5178e3b889a281cf039c78745db873253822ecc0ff01ee07722e1c28727d20a32184c21d041a080c18445b98b861e6a13bc12904ed168e57e832288774ce421d458f930605dc3b1879a8aff0efc1924099813211e22bcc0b1130d159e1ee88ed07a9159689a8415088d15663b083dc8a3708741218517841a4c2227cc99f0d5d088611087e489cf145c2ec44c783a602744ab44b387d6255c00f81dd02420dc223ec6131b8e11f224bc5db0e55124e2318eee88ff30141bf8bf488fb0bc442c421f843e0b52222c77d28b50e6e0008454805347348d4844500510e5e2b295490bf50e460b9839707120e445994397894e0e6c1cb8b0688a7124c8e484971f610f6604e898703060f62224cf9f212a0acc885407187d20772012c02500e1110e15a82bf1f0910f689582b521a510ee10b82150bba1ad2172c00105c90d9e395879706cd10967b682b720f90f8634582a686cf1caca238366879300046c08e1f057e3722151c07d2a824c341e082a2874f056491743678f1e29a21afc0e70fc90d2e56c8add071a2baa183d0b1060e0adc83943079ebe0ad47be416382c60c1c1f4899f060e0f043a443439dd6451c227914e85cb0b948b0432180024362152d51505490c2611d823e860f0a9415185e712790c160008ffc86074d3465d43019f363e3c2208f90857337ac15c423f8cca199c4ac823e85e31dac35c42ef9b823fda176c99929710b960008fbe859f0004355868111e10af65a18b21104e2c6215cc0011bf250346c042b1843a083412489a901bd0abe8808f8f056e4582156c001254909ee022827284eb198c2bf427380023fda138c45d22bd09be225916684cf182c13340f9a9ae03e47948b28849b451422b914e81f323cca67403181f200c20b4c16702d23a82122c2751529083e04b950683ff01ac52e41b987760c942f78e48820f14c42fb40b7a70a0f52045c1af110500c607992590df1008634a905a80030084045807f01160084018800101f600ccaa09287016e51bc3db40b780620084019808b2a824a1ca424095a5022052018c0210116550400080b7020e316415385df006252ec04a41078042035604592c2816f022c01084c100620004aa093db016d022e01080d50372041c045879903fd022e0dc8021020e37049f4809f24ee07fc713808a83ff00cca589277283905de4c1872a820f06e406a80210002041c0bb86a72972550c5698c5924ee088a0bbc24d01a9041e0dc80210002041c93b913527b609c2083c02105064cbc0108037020e06e40008176837351fc06a410785062c7a05bcc59004244d405b40d581aa00840008107153616541f3873326b64bac6a8828700a6037a083c10701aa008403a81b90e664dc43988e290556086c27c410780020354a34802100ea06e475d8107137e2bbc000802118b24ad49b884570bfe52ec9fa8e290a82177c9a68fa50fd907063b886131da219aa0d4c0af1311035600082e503720354010800103524cbc601810713ce241c1078cbb0382186c97b944c8353008403981b901aa036c0008ebb18b24ad4102816303ea2bbc0ff83e7073a27fc38892bd279a03dc0ee81a9048a250c38f84a70fda06cc4434245869a13e20ffc00101aa06e40108ebb03fe4ad2107cfb3057a47420ffcc03038215d4a2641638caa058a0e0c3070c6a258a0dcc0212b1e00840198001153652c493b8b5b07ce221498641a9823a23e20acc74b21a10356010800101aa2a6c4a7815903521dc41e883cd27d21d1c6528793072607fc1ce81b8835300849f4800101aa008493b93db03520564137894e8353000406a827302b22a6c1f3894f01b6008475d807b20da1d1a0acc00101aa2a6c010866f07a2381a06ac021226a0564337876b0382008403a93e7004201cc143821d041a083a05bc1a901aa110405b420f81b61e6c0108001050e4c2412488d909f105660e0802100e62f0c337820f073a1dc400083cd194a036c1f3952f07a207cc3ba80211f5e03dc443824502b2129a122c803129a25241579070841f19bc3b5802100e62f0c0e080db07520fac3cd88d9226a13e205bc0b7055a0ae47c041c18382008407d90b883833704000802101f601cc06d8c03038219bc3b593e9020e0a1c6b289e70f364c2421e88d9049107060008dc1004201d403980db178619bc3b8876b020e0ea41f5879b11b20d7c1ac87e3081906e6010806100021e4c4a7874709660f840a882b1062e3ddc41a882f0fae20a441d816b068206e422141ad8c2615e437b41438c2638ba071c08f017502360bf81dd023a) (ReplayFast.packedGroup 6 0xca21bec4bd2789046624d84532365031e47c92990232152a052d21b014a148c063402180421a5209ac7a5234e190a099c13502662b3217ed0a315b6436a03ec07d2b1e01fa175c1ab24f90aae12e8723094d0a8e2ee933e844b49640a441b3a3620bf440884871f59067e3f1880280fb0004aa0807c82af3b4445e41218c9e11da03ec12121aa46f403e86450366227a03ec121006a43540a4807d00aa055c0cf87330a8a3ff20cfc1570242435432287ed00fe03fc01a807d0d260d2c7058f8d229e4c340cf914d0d1612842529145226a45420abc12121aa19143f6807f01fe00d403e815707ce067498641578242435432287ed00fe03dc07f803500fa0144a188149237a0ebc1d2870d2a7a11446bb8d5f247a067c2f094bb0a8d04860ab8121044a218439942258fda055c09094bb0c32435489a803925aa01fc07f94ad297226341518fd882af0bac155949d06fa055c03f822529da0e0a112cffd05d60e941f382ab02421ca4a4e837d0fda01fc02a84b904490bae3f6807f02ae048438682eb09ca10b47fe42eb87d603fc07b878d02ba49c402a84b905d617621bec2ab02ae1a4c3b885da85d7162c40b42ab82421cac1558ffc852b408c8c78337227d098680c887b22d905d60b8858c82af055c7fe87ed00fe1394216417388ae1aba0abc17502e604843f6870b04c20e141f287f902ad09860ba817321aa04843f6807f01fe03dc13094ed2a860a546f78f0f24f61fac3879386852b52741be426182ea05cc7fe8121295a1c2ca4e87ed00fe03fc02a84b9044a322c93842259f9e09847ec4175a1aa04843f6807f01fe15442a68733295a05d49c18bc30bc20154028930d27a216120bac12102e6435438d8175052a0e1411242958a9a154414a858110490896201874b098a0ca20bad447024105ce090807f02e61bac37484c10cb21fb42668693117a4b74ac6864918d6205443894ed02ea2b543fb869f0f5a089419c94ae82e743540908693288e0baa090c12127ea01fc09081732a224dc20b9d2c30d261fb40b983bd2206048403f87dd04ba11e41d54173a20604843f6869300fe139426087dd082a159434f82250f6e0cfc38a412182e6218434987ed00fe05cca4e812101fe0ef42729327179611ec1c2868b0f7238cc9a68ffc877b1c5488d87ff22bd048641586130ee228b2038c121023a01c419241738d2605cc96a80391afa0ef41d5825d02ea129c38a8ad917b60e1c8a743bd8fda05cca2290d5226a4b54349807f01fe0fac9868447104e09741d793cd0b8216cc1de44478e2a4ad20b9c44702e509764429085202a0cfc8a94173875615343919299094e209c3e9803702e635f412e8aea8e2b129c31d90f68d173b8460a8635182d111e1f587ed00fe03fc07b85510a9a047c22384790d1600dc9c1807d0bc20154986878d0b0b16142834479870a1fe423c444789821c54223868ba236216c22b868a82e705cc1bc8bfa90d30cb47f447d3a02a454c19b9136888f08943db869f10d2111a175c5510b7e0bac3e943e591a23e3c1f2915c91a3234424f84a11f3923468c484a31f31158e92d838487070df47de856307050df61be8906898b0eec7ec4385870a1312464c51f0a4e408244fc3e70c8a07bc44f48c7a10a40541999136917b1ba458046f78dee194ead386b68c9f193c329489f833a26da3eecc970fba216a228c3eb08a1125e24b83ae8807100c13b86b49127082c7f44885926e3fa419d902690f70cfc844485b90b64242228cd8f08a20dc22edc34f16010e467d1953686970e441a585db13aa30323f6d36d00fd195656a823c88a300d43f68db084e31144138915888a3114422b917a8ca3046c322438f8caa194442c438987120e3c41f4871a95a2162434c33f1aa9216e811833f231d20ae3b78142904f09dc4b746a383821caa1cbc6a3072d208e2af853326e120562f38c6b17d920468d88fa8900b20148dc843f238120162258457235d1f8e31d87e319fd200e3f18c0a90031e0c64e47ff9f36128c8c644798f1a2bbc54084790b6615423fcc4b529a24ef234fcf5b210e122c8454385870a4ed47ce438589120e121dccb9917422b3c5dd83b917090e162488f8e84bb09748af918f20460e1489f466ba6ca4c04862425d84ba43ac8778fff070a43d22b1c6b90a4e1ad2130c79b101e0982179c2f31d61100e881840308ae1ae20abc5630aba055c34f447f8f2a1e443648684870711fc3358cbf070620fa3fbcbcd1802305456f83b917e51fb60f6896c86fb0df488b426984d21494290915c880742448af918f227e1acc20145f98bf22f1431d8b788e471c8c8a7871f22a51fa64b882e68fc718e431a8c0c8fbb344c60886371a211f5e2ee8dc289cf452c7c69149229a139c80a42eb8bde0baa3e9c5510a9a16cc28347bd8f2a0dc23dcd02321220ccc89f47b7a2c645d42458f9e8f5b45247c6848b22891e8e27488e88f3b250c49647998002243a268c4d111a10ee60f483b88f2700047ef42d980024a7a109c665042501de16c80768efb3b9c3ee47618b3e269a1c2c53107091d3600088e4858f000416346fd8f4e1bf23a5c5ef118d1d1e0008e688d8b13a44b042c580020b122bfc6c50afd1d1626c93468e7f0eec2f085df14de0aa2392c6670cca51fc00885fa8a2f087428b471d8f3e1ffa117c1fb045d))) (q (ReplayFast.packedGroup 6 0x4e1c72640bb84ca0aeca3483d3003e02ec01f839a8177545c05d809129b9099613d8289003e13ec15d8265073a0d541ae83d30ab21d0c048905f0f35099600f84fb04f60a2415d83a903e648e4442862f09f607d47d792070c56099215dc01f257a0f7205ec0bd1fa1065e76281651ff102f631480bc82f73b645ea40e3a52e1e8a00fc01f28fe09ec144866f01c60d740dd80fd8c2209ca071c01f28fe1f5c2f6928501c650040bd827b05121a5c4158197001a003c0f993db0ff61562071c697003e51fc13d80f501fa19bc14482bb17820bac24980e290f700fc7fb42bb9056000c15d482b9462092431789308f4721ec1444697803e51fc3eb85ed01a21e8c13943c786ae0f1a228c7e502ba0f1e1e381dc83073944692865f1a45023ea3f943d28fe114200fc08f073a07cc13d8289003e04040a2c0771fb1007e047839d03e609ec144801f028a499c139401f803e09ca0afc0171225007e01f88f904f60a2411a808f01ea0e740f98203191221942f0932702be4a7400f818307b515e64138b0c82bf1a5c11341458bba187c62d8196811f20ac13d8289011e0e840a2929d016210641394145a87205141ee94b902be4e1a0a2d439242a037a047c82b01fa09ec144820307522f0411c8145011e15e405d8493807e09ca242c4850896124a0afd2150e561ddc38581b5141a089c0af814491f31e444979386905720ac0fa901e905723e4a00827b051207d4415862f0e5523e613d8289000223e425392b50e3e1e723d5c7ab202d18b62ab862d0d7e1c624c3ccab195e197464b498584fa4b7a1c7c7810e4d025e04b838f055125b64cf84388bef17dc4b64935a04624d4750497b9e3a4ab24bbd333083e3f642ef94d48fdf1fbc93749758c3239fa1e3c097078e153c1c147bb81ae01923d5d02308b63a82347c7bb087e1eaa2c4c477070902662c48098884b155c347414da8ee05321ffc42507fe113c3dd44859df211348b4444387ce500494b836c884b121421284430909060e048818292e700041c2496f84be463a2b1c0010ac63f624b6cf211e321244746496b949a424200bc78d002d259e309896691f309f4913882691eb23d447c45138a56144c8c249678bda1bd2378c6131baa1bc24b1ce8904be3dca4b0ce9d15950e1e0c6838692bf26644c18fa281d3079c0744519a30214648c548e9968a2d4c26c8a2e8d73000435c423f87d608fa339c6650ce5066e0eb819a8fd352cc47444e989d21fa223cc7a108f10f262a1951085730ae41e4407783aa01da1ecc00d07b108b619b822c92ab080c4e3495380ea27f24a7c1e31e1919ce10189548337072c0cd414183a60764339413f828204fc00f455b8ab607724a6c0ab147925265ae809a928f08cc787494392e249420bccaf9064502760bc809c927b0fac1ac8ed0926f145ca81493584be3ffa499d24d1f3524c60dd932c925b1fec2f48d4a924b1f94540490f95e62cca481c6ef2841109e0038426845f022411746518ca2151a47fc359077e1e6a47ac3e9064523ce02a84b891df115c7c748ed99ba115c70c48e9802236d44c848e7850201f2472c05516b505fe1f4817e91b3236422c952c91b33bb4226915491a317440e693d08b47151c2d185068d8b4d9436240d7a782035c06c84348d8b1b1402f85dd1db522f695f8eec8b472cbc2a842dfa9b254bc16f85a2913f15cc64b488587ce0e740cb828890f750040cb45ff873a17fa438d15b22c614548ae4065a6ca01948624117a51e045659a8115022e0512362d36500be1b1499e82e090b708cc144482b85120e840cb482585120eba40ac56b1a3515268e292990a9110c6218878c8d1f3b44347879a90234dc4275438d871a1582339c09d0ce5200e5dd8ba1148600745da47ffa89230e22d2c5a50b52169c60c45a596fa16945b847f789b61a723f6c78f0f2a16e23f5c0a901d51d2619295a72a5d055e3948156871b1e3c3ca87970b7101c603883268703090c28b8743043a0834121824106da145c006800f11fd0dee1bd8381071a0dd4667437b870232fc1bd8cf68703129c6488381190912ee25d87488fc7198c36e4299886610d42f382988fbb1f7474b84571d191f7622c84631f811ede59187308f5b45147c684a1229915be2b8856f168112f625e8b71014e2942387c0010dd7409480282b71e8d0a16142834a8dbf0a341a5438791ea2e5456583871749131e0ec84c68db31adc3b1899f0e4918c631886d90942128c8e746d99f6a127c7d846af8e860f4a34fcb3723fa2bda34ac6e50dda17ea318d1bb236e12947d442f985f2287a204c4090c623c2217ccadd05f22b5a2c6c85d0e45061e0078186848b02a4122434b8696163413986150e66193c349935f1bd2105a349c615088d16361a5873304e6521c96a80010b19193e30c8447279905a60b492f28bb7176c05680ab1485176e5d480a715410d2e000932f0696175e8a784631dd5163695a8463090d162e2c585710ade2baa2c5c58b0099130602f84c08b1715d4613458588c63c5a2b2c7231a2513067878433206618b41b744bd815a02ac51c449b8ee219c20c3c00d030e488a243cefb1d6a0afc744445188a22cfa23dc6df0bae1b6223cc00107ed114e0f48f4e88a3197c5a144478a7e105a204c45908111056000865f0d39100e1989082877b0344a6a438395f2) (q (ReplayFast.packedGroup 6 0x51fc1cd45e9848e17a410185dd128609021ecc00507b108c63ca82308bff17fc14741a983da06a216fd4db05bd1fb637487768fb307d4acb47bb8e822da2258c0c502e2119c07e87d910de22042588783114d1b9690c947f00221ddc372898e8f1f0f2c05c47698f3a1cf62b192f88db707840f181e514510e6e1cd91350db60004138439b8db6196c30a839a8db7008432d46d9812243ca11dd2250bf608ec19344e981a213a235fc1e922622032077c0ef27920bd2351c45f08ba3be2059c0b305191a4e07d80508cd74a9c239464581f6132e01c8d7e87db51fc2b6432d8002409a019c0332b150c2619681a685634ef4182405196b6381c02780510345015e10e820d2966015c02d81a28427132c022866729760a243ba85cf0d4a0c241478865000651fc15883ed046e084c45b83a889971dd400084cb28fe4e147fb84270c8a23b42a886d91ff9132e3528681000223c2224c96b0e3e112223fc47f099519469338ff68c570fac3cb83e71c0118a600089191f320afc8c4413b805e04ec96b84128c432d6c281c05300c9005e00b85028bcb0344315455b8ab61e6a1d6c35d11fa045c1d69439252d16e62dc935716dd16e609695be8b2351fc0558a4a822f1e3c28b81168abb0d6447a44078d621b6a13cc06f03d21e9c31c82790f790fb61f686650cce51fc00886a50ff61fb406b93fd0f7619ac11b8185079e1c943ba83cd0d7e053211cc02904723254271939500020e5e7fe93bd1fed08e601484e30cce1da42df841703be08e44cf8304847351fc008823908660c120efc00111d900a6a3f801103be00a4333876f0cca05da014c1df0baa073c4e28c951baa51fc00886931bb63af401441df83be37540008396805320540144397a8fe004443c861504e1077e0ef85d503a20734a3f80110cce19943b4944b072e23142dc939514d63fda0efc5d503be4af42cb86591502512c2d98001080e15d42b5855d1a35101e2c8890f080e2d7c5b5459196b215a45b1455d8aea15ac6a08cfb2866351228cc7ed0ab9144e324873c89771874a5d41438ee2050a237c6132442563442c8142884b03ec47241a78002450a0cdc6ef009e000c0cd81a726190ee6141801e835706ac25d82ea87070c44310893e85d325c453942a780d62942107ce49041d0a062e485c71a2d083e10781b683b7215420940ff90e2144c28c4065850e01f2010c00100ca03fc0108885126201f4140940280cb03fc4c880b9110a185c17493db0b220ba430980ff0042076c1348885153618544c885e10bbe125c03285511262263421385d103961dac153832707420e0c54040658dde508403242e9910a03fc0ed8a9b24ee24c20edc8851fe1019630a8a9b1fed008607f88850c2e184c212932f00422a6c42d828708de0aaa010c0ff110a13ac4c880ff017222143378065250a4cbc30986150c2e0ee439992ef028e00842ed8fb308ae3ea2032c8850cde036434683ed084a03fc4c886150c2e17942ee8233128e0ba41459277084e52ac6d38645218a019471585b503b651da212c0ff09250ee642d8651117103fe442928501fd0e0e3c6842524e103fe9e6861312ee03fc134c3eb29520ea207fc0ff12ee2214309801f075e0e9438686a281ff25dc4c888850c2a185c30985e50bc2133432c80fb01fe03dc03e8629110e0a042a8800104d20ee41d4892507060d5c4c085d8877352e41d082e700e20ee44138c9119564a3462049779322185c309885b01f603fc07b8629110e25da314c6170c260faca548deb25de0ea43144991a70a2636442866e931301f471a828692ef0004155c73305552566a108e63253a1bba49dc56d16b52216442861500023ff4271934c91df23bc7cd49318c2a3fda442c61504e5216e147834a90573234a234815a77a0e6a3fdc3ed0f3649cc4ac823729e9170e1d185c28f7b0c341ca83f88f4723e4221469788464062317c07d06950a9e15385588c5701f40844043808605242a093cc829301f41394043a752010c0f983e70002051c03e8149035e496494b89771fed010e01a804304e501061f394690de601022a7c323064a00542a742fb95de511c216401385f6361400946299b0e372c1598dfc8bc70dfc1c58c828b234a147ec449380fe0d2a237c0351c6903862d984f501c217443c78590855f1e6c1ac952e84fb0cdc9dc42398d4a178a100c45708b23bfa06fc0df1df1064667b8575107d04fe1598ed6822f0d7412140fd83c602a40c840e3a44623f2067c0cf135d037e0b29022819b06bc08b401f819a543c00f40cd803e01040a3946903ea5562020c493020a124c00f947f00821f5c23780cd03e60e7407140cd8752007c020846f28fe19bc3b5885b051208e407e80de8083010400f924504e50106249801f2802299c09f8201019a007c09f8041248e177c13e849314ce3b7427682af054e4a5c40787bd07510abe00f813f0036124c00082d908ae0aba0a2c1f3264d04fe2498a672802007c1448203027e033675f80cd272d04fe38282890926299ca0083dd03e60e740a281dc819b033409f46118aea205206fc79b06ba037a27dc44d08c647da249c08b003d0aee6898575167102ee0fa80d309ca042200fc01f01760412132cdff10c902ee05d81b5003e3eba05dc2bb04ca51a41e98743074209ec1448517017606e449d94b9064e) (ReplayFast.packedGroup 6 0x2b1a0e4c1e70d51070601681c0828b5204106405d87a2013400092df00fa220c02e81450f722c245f0800100de3be20a2c02d00ba0f44113804d25be0f341fd94ff06463a7c1ab85ed05ba1e4a02ec3d10172220c1139439009a4b7c00081c9028a24b4a7f811d0bde17b41a4805c839300b41e883fb17c2326c08e8637094e0e7c11e88f90701051601683d10172220ca1c804d25be0f3400088270ece05141cf86e70dc208f4274811d1bda2f345fe8349052640120a2c04d0d1502fe9ce82db05b101361ce83a307a20f3405f8b412b822c2458c8b21062e2b34000804d028e04cc36890132942409a05fc22d03e60f341e883a3073a0dcc00082b3017e0ad40a281e1171a2e7418b8c5f1eee1e0c39d8833175a2294256818f899a3d620a2c373073a0e8c0f980bf07a205142b99327175105161b9839d074607cc05f818f028a227a0c7c373073a0e8c0f980bf079a15cc15c932719a902fe016815107c60f341e88001094e2ec466c81e1025a05bc18b818f06a21e243c095c1076e051c4209013039202fc0bc42b599362ebc66b812d03c20ad215cc12d056b0c5c0c78f7685670e8c1ce8575199508b61e8822d14562b3405c80a72b8200040a381331e8d08b61d18001045a2a9c25383d1176202e4053812d1e8e57040a3422d856629ec00081f7270a4c9c5c680b9028e08b418742b38ae607dc9c280b9264e00045d485db028e120214cc39915710a56a3f868d0f6a0a1a13ec1e51651063e18b816f106a20bc3f088291076063c1a082b3076509a65848375163109962f191fe84bf0af45844253804219c2128c0f7274904ce0c4822d167204cc584422d825a04bc64b42198ae2338210ac02d0ded08361d080e683fb08e433741fb896a0a620fcc02d08dd025601682dd05ce025202cc05920450476125807d0217000401ec7c3049607f401e92df1f3500f604f81fd007a092c3e192d525d207ec9ce918d1186214c08582d90f86092c10a8005042e177c9d4893527da07f439f82a903f2047414a83b1063907f601e824b0f864b5422d92e883f707ec293893483f71f0c12582190a4a083201ec7c3049600f49f68efc807b1f0c77c8251007a258c0fe8efb03f61acc3588ee91dea0adc4718ed683fb1f0c125939c83f73be43e1822d126a094401e896304963b3496a8eed0a62180c200862503f6230c429810b03fa225476b86411de24c0410b83b104fa1cfc7744251849608543e1422d84964ea43e1420d9dfa25bc87a41f9a1d63ba412f913e83bf16d425b408981124e3a0ebc0a716f10286050875881e7074400080f301ea011422a41d183a20ef42f3800101e6034c3fe848483a303cc19080f511c211843c941b1851e0a242ff89790ab1068e3f8889b080d022620280890f5d065e36d8a3f12c1062e10e8288805b000401681970316382a016c02d03be0d1c01687cf03be065c70592d507d207440eb83eb0f2e068c2a28df1036e506c1eb41a3805a36ac0ef402d9b9200b471181df0c3238642318d5b226a499c70f82bf1b0100b670c8dc90346368c19f860f005a083412988910fe204e444d8e1529920cac70441a385a20ae20cbc3730c55062e1f3826882ff112c8b5413b9e6e118c90b411580da01bc5154107a8fe2ba2042c531005e1004359810f09460454461810702761d4c3a8885310ae07840c5810b1136236c13e94b702a232b437f883d108220ec41881c911320d4c042863f0459044608887ee8297142427f88d6823b463c359913e822b181c36e9337118502d6a3f832310d61d2408e893881431de41c7405d9fd2409435a82b500b9016602c8457202d0176a99900480b3016430a90250c3a3fa4225846320323a8415f86451e8d016622e901c80a3113474b40258cb204dc10492b50ff612240a587fb090605fc012803f026e082421e8091250d00960bf8025266a00048c7402582fe04dc0cb802527ea52ec29985dd00a206c402c85532955014607d8e7300a100960cb802500b214a40bf811500021984a63947f01be460c2998b5280b304dc0d88555000245a2012c1970a5204dc19f802d007e05fc30581f90ff610149338c890bba14cc13280a108720124006805900ba0094279811108d21ec444d866321d100967398f3321f2068c0b28251016a0374012426582fe32242998197026e154c0d88001230506c6294833f0c16044435884f110ee198c456851c832f05fc08a80012045045601f811482ff1fec2468001230d04de09b87fb091a12248f6804521c104de09b87fb0912052e000915e826f1fec2418137008a434a09bc7fb09221f8c09b80451d8a378c34941378ff612443f1803f026e04562a082d1036204540a541378ff604dc0228ff8826f018424887e3266a1fcc2ee85e10c3a439c6f181970a5211348638c890a66436c0888137224623543e5826510ee154c17e4137a66a439c644853321b61ac408885291bc6008c03082650aa649c4278887f0fa204dc0c48327064a4f8c0bf8db484cb00fc132843300ba01640d180bb29651fce24892670fc701147b6451d8a1e43a20cdc0fb03365082279c33f0c0e1ac428e84f310ee22b43f141398fe2226c3f9802d067e1ac409c84068ff700048b8403185a200c20cdc2d103350ba610282e88f7b07a43de408d87d20232071c79701c515763ca855c8737))))) (q (q (q (ReplayFast.packedGroup 6 0x525c63880fd18ea07f402040fda79a165c0fb8afb007629b49c293c718822e14637812d0fd605c43e087db01f907f61128c57279a165c01d8a6d09ba2bec03581fd0f3e19741268b850fd61f1c454938d04ad093632e822518ae4f342cb81fd107231bc39b824d04af1e7c46787570d96511a126c03b14da137457d806b0f8e02ac0754225807629b457d81e707e2213442387c7113a01ac12692e301d631a463080a9170a07c49c28c7b292e089463a424d807629b426e8c60844b31bc3b08c708353199c33283b681e711947e840b7861a09e2047c38b17c900ee01d80b7011e2b8c0f4947f184a1e9c0fa80f3108e212c44e88a5035230a4112824d09b63042126c65f0e8e1e0ca38875c846f19dc26a8c44844b51fc61284cd09ca1d1c33b8c1a83532b8c0f4947f184a1e9c9c28c1116e60b1c61184d1095a139460d40f388f23974614938516e502d6082947f0cde03cc084408fa8fe00ec05b8001011e2bec63881e9072a01f47a780bb109631a445286fc811f51fc00080b5072a2d4c04781a910962294a408236835311e472e8b57270a2b3a047d47f072a2d4c0f28acf270a2d5c0478b3909b63bdc450889d0ec231ec5a840b58352089405a81e903ca08dc56788ab270a213c1f98b56816b00047a7884b114a1bf431c80b51a0508de37e8b44844b51fc5a982250ad634d2112d47f00022d4c0d481f5044a3c942e8882b00fa2362112c0d107de017c0fa807d06960e940ae87e524e21a240ee41a989ca07d42f240b78076089405b8001035108d614a881e835306a47818ff6835306a406888e700e6400420e8ffc835310740d4824c8467115c8a241a9846a08cc0d4901e84670dcc08f82330f9e09da11ac373023e354486b41a986e654ac08f40b7844a00ec1b480b726d9047e1aa8b1b06ea2c2a06bc38b192d02de05b84e501ae0004a3f87330e460aec69d8d3309a234b206bc0d1003e4fd44e68304816f035c1f780b681af09ac11a80d128fe0f3c08f9397035219bc00f82330d0e035c2048355011e569208fc1ed01a200d41e783ef023e0a84057829d12820f649b285b708ed047e0f680d1006a0b84135827f11ce08cc11b821d0df20fa408f82b3270e0e6c950829f0c3e17ec00086c904ba1c1c12b42e180ea1062159d05f1a8d09ae0f680d107de203c1708795053a0e44039807504d60acca8f872d15010e4600f828c86ab0e2c1bf8c84852b04cc5d4427781a2203c14a82e084d701cc03a84b284af2c2c25388eb19090896630803b15f607a4a3f8c7109a2520463441fd98e615d457d40b58cc21fda020c56b18d900ee01d883f008215d4639404188a251a403e803b08a251a45e88c4128fe31c40f980410002082c1fe83d10796311c05a8c75189a0c5c32f9410808300ec228946917a207cc020809f07fa110c08e40418076310441f8b85025a051c228946917a207cc1fe804108863d1c74182571e85010601d8c41107e2e14096814717a24b7c0008892807711440f9883f01a200d4020803b03e60344a34807d020223e41fe842f2a2e00f61a3823c807707cc068946900fa040496f88f907fa00d4a3f8003016208f4170937700020e6c1e6803b007a16e201dcea1204a4acc1be4035844a00d401d81008083114441f81fd04d61bcc06881f307220404a76804107564b7c1aa82e100020f1c20082771202329a1aac1f301a2040402092df28fe19bc1aa800104ee261c0b28efa8723034403e8075072210bc47394ec87234fd4a3f866f29da01f4379828311ce1e749fe873c84d70344a3f94ed079a09ac36583b907a200041e694ed01a207cc080801f11f24ddc1d6839110f6545a135c3cd29da0344a3f826b077301f414188e727ea01349fe82e126ee0e6c2b1426b87a20f34a7680d103e604049bb89850772000400f826b0b710ee69f787711c92059419041fda8fe3c940fe8001079a53b4a3f83b90ee2408c812897b0cc201321dcc0d128fe408c4bd801f0772239c170937707361ad20fec5751a7e4f34000865f03fa409222accab1b7234ea228c19108a2051c5c583dd07a61d0c000947f19ea07d46708661290233ac22a870b26da08b440893c703be1dd46798467209911566758cf105721a5a228c00128fe33d49c28ce119f2136ca408ceb0cee4b2c63d8cf2887b231c273436b8d5e1dda19ac50328410bde17b8335065a0ccc0d34335866a0daa016c02d0d2502d601680b4887300b42ad4225805a08920d5c02d03550ee601683b8886700b428c401f805a007a066c02d01990abe01682ae880f00b44b643c7805a0f1a200c02d08a1025e016809682f300b40bc43eb805a23fa12cc02d04b1055e0168156818f00b40634187805a061a1f4c02d15f106a601681a885d700b41754121805a04821f3c02d0ca50f8e016865487af00b440b41bb805a06ea1dec02d0bb106b601681ac876f00b42c743b3805a13e203dc02d00f508c60168230876300b4388423d805a08f21c7c02d10b10db6016836c86af00b43394353805a237a1a8c02d12a90d1e0169222868300b446e432b805a26f2192c02d133d0c76016952e861f00b476842fd805a4752173c02d0a010b760168e9e85b300b4a8642d1805a1ada15cc02d14d10ad60168938823f00b408f42b3805a2572149c02d24b908b6016879a83bb00b40ee420d805a) (ReplayFast.packedGroup 6 0x53404cc0990b0e173419583b083b7118404941b78126172c2e48d27082234120d7c09307e6128c2508e7883371104049414d8772024e01182f30c3252ec0d782f30046193c42e86192976066c1f98093082e14fc2848539036e053493881db08c635bc6a783871ac1076e73b8dbf070e38e20dbc2f30046186420b853f26bd066e1f982f30126008c30c84170a7e4d7c01186192976066c0d7c92108c6247a0cdc0230c9e186420b853f0a1252ec29c885d158a05362e4814d1ae639dc6df844d0c7a397c0fd8e66829b118c2258d4f1ace07ec1e3409385e6008c1f9814d012651fc0118619082e1ba443280030a7e172c2e492eb0e621c2c203864f09924d7c5a38ced1a0a34c45558ca308162eda0a6c2f307e6066c179802307e6024e39480230c32105c29f85390c9e17449af81f5039607342b0814d0125066e0118619082e1b8c43280090a7e066c2f385cf103217449af81f51022072c23980928337008c30c88650012260c3984113896a0154150411188c6393a049c5c70b922efc14080a9156d021e6878571167900ce5db8d0501522aaa017c5b702fa07c40db402d8c960b24011c08707e600bc01f8bbd005e00fc20c802f004614cc016846304fe00bc0118533005a112c38f80330222024c6d74111805e008c29982c7075a09fc18c81111ade35a40d78d74822300bc32282c681270b1c01783ad04fe171c6b38e5b1cc212ec07d8755035e374c72b833f0fd211ec0c4830d116100b6163802f075a09fc73d8e77035e399c18c8e5f089a0a746b94023806600bc13f85c7005a118c6df8e7500460594088833f1ae23792016c0330a960b1c049802d1ad9024e163827f09de21dc456802d04fe1ac4019802f1ae6353c115833f1ae2354a019c2c7005e066c089853b012600cc6b64113991200ba049c46307b100ce13f86b1005e0eb46b98d750a1e1c7c2778877115a2d3436b8d6e805f09fc13a8033005e38c2019c033005f1164017403384fe0eb472982751c9606bc72080871b160acc049827f058e0eb472982751c9606bc7208755005e172c2e380331c7a12d42a88d290f7634ba019c44f1c9d00be1598275010e0eb413f802f1b16394c7258d63022606bc0198e40835f12344444113805e09d418d402f84fe149408982b304ea076c6b7802f1b5236ea049c1af0af900be1d682751cf20b1c017811b1cca024c3fc837483b70eb413f82e1005e076c23042e18566044c22b8da91b7d0ace20982b302260b84163441388b20bca18dce3104fd076e30681da85c303ec0008d5c83b7127c0ed8bd285670b1c0438d8b01f6358a13ac27505e50a7e22c8d7284eb0acc163802d010e110c6c5411b853e217caa941138886021e043827f075a244408d891d022624543aa831b008a248a089c113121a148422d888f11620adc13a891711c6246a08dc08704fe0eb4488811b0772248a08dc113121a14cc08d41138226248c15f80451229046e6d582bf1229044e0158480810f09fc23380870056128c457846f04fe119c08d80870056181c251841310ae223422d846b04fe119c08d808708d200ac30384a30826215c446845b07220b843c585c7037e071c3bf858108a2343c2e685c109c613945d68d1d1546044c6098457000216b43c587850b8e1dfc30086a104322284a33889d1a3e4bfc64c44698056181c251841310ae223422d85c708d211ac2c08d0f0b7e3482235c4571ced11a630383910839021e179808708ce11a402282bf1bad11a617984670632011415f8dd3089637921aac5cb0b92343468184b51fde0aea043c11b04fe119c17985cb010e218c3d984ef06aa0afc0228ddd0a664fd46f284631aa50d5624885cb010e218c4468bd3057e01146f0411b84fe1424234811b0a4a38849228e4a8237119c13f83550a4a11ac5a6811b0a120afc84e8dce88d7142429285291b5a36ac15f8d9c86ab11ac29283548903128c457446b8a122d34294846a88df000470b446b901636da234c52104fd119e1d684671ca611a46ba846b0c3a379c1d685fc88d70eb423394bb1ca511a61d684631cf5119e1d6846188ae39ea22dc4a517a511462e585c70b92341468384f51a05110e22b8d92886b112c727442f8d4a55d220ec4571ccd10062e3848f17710fce0008d8287b3000470d43c78b8e35a46b7848f0b5d0ee622b891e8637171c18d84a10a56222a1d6c0011c36115c2318e0f226a35721c8c48b08da217c43e4375887e396a1aac50f1c8d0c3644785b085e7000470742e180023842159c00105650b1e00089268567357422d8e1a8543161c1d8429f891211aa14ec0fb006509fe0008e248433172467185c719ca2ca4070821884ef327c64d8663196d02d603e81ed016904de09b920c84eb1d54290863284d70004a74914684af1e448ef8bf8849b34ac9358d38844b07ac9a94201992e32bc6548ca11922000413a41fd840207f4226844b1e3d07f62c291d681fb0cac21a408385e6130c165803a8083000457d80410106315c1c58c408107098c020c22518ae2bec01d8a6d03ee01049d1808318ea4e146208b8518c204b49e693c70b2e12c46374083844a315c02093a3007629b40628afb03921f043ed886727462bec01d8a6d279a165c630923b08ce31bc41c8b8501063102020cc6918c200ec536822518ae137457d806b03ee)) (q (ReplayFast.packedGroup 6 0x15ac5d4882d17550a86566806b09c2093c5cf800117660a841b9845300d2103c42380c3174e22745c1868d0ad62eac385822d0e6a29dc30442a197662b341278b9f00020a845c182a9172e0dfc229840f0ad6211c5d38bab113a1a3438585d3045a1b2c39a860885534804152c56b17550a86566806b09c2093c5cf87a70002030ca1f829f86fe3aa45cb424f83ee093c5d99327175215c4566429da6d2006213ac65f193902863cf82751176028439388cd0f0e37da13ac79f1146232c84042578e8e4b24954424f94a62dc4000865f049e233445292bd099a3bda127c65f0f3e0b5c9e6859728562eb42d98ba90daa2e3209fc0011d6a02d4744839b027d00d60a381ed0069015e5848661162100b6a3f893b005a09d499c824f28fe095ca5c80570f9e0a2202bca3100ae4d7ca594275a8fe02e494e856d2a5209d464481fc8503151c16c85a284ff2324291901684eb0fb425c8257805a1a9a115cfa70d4d086610c845908ae3cea10cd1f308c63c82103c9451f35014654180511f91078615282a883b71c943bb41c99f36118c74441b1a56a115c35c414d8f26118c19040b3a8fe053405941af8c222d042b48b3a833715bc15d4125a8fe076a05ec8f507d60b7205ac001090d028e26e81c910da12a200bc017000251fc5f5938517de1e7c1be866f016a01f41e58e1d099a13945ee8be30e72234c33b81af17924b2c37d929717d223e412b822c802f2b6405193cd0b66005a051c0a328fe2fac5f7865d0f3e2b645b781e117d20ed49c5809f15de2f8a051cad903ee4c9c00bc57117c900569138824801f003c3b987670ee2066c3f68ad50dce028c00a8017243a3f6200bc7730ece1dc40cd87ed001e2b5435e86e7040e25944b881b1024a48f400b80bd0a0906c63b387710336003c05186e715aa005410386bd0d0a3d54172843f0f31028e0cd86e70ece1dcc3b887ed1b56000465d8ff6802b1af41dd80a3002a0ba2007c77326e21dcc3b3877103361fb494c86bd27c6201ca5086e7064e001c20f821b001e101c1dd81db0d1d066e0cd94a10d7a0c9c003821b079a0eec3b9877103621bd42a483a925de499c18341b18336528435e8327000e086c1e683bb0ee64a648e287710dda18640d8937103b506c6052837b07520c1a0cdc19b03621bb454041b1836206841b1835904561dcc9b881b103421dc43b986bd0dea2cac1dd836306ca0d640ed82192b520a147ab868e843306c40d08359092506c63b881b10432076c0cd86bd0ece09d42628329001e101c18242758d7a081c30d819b0ece1a1415c87710362086465d81fc83631dcc9b8419b8e2e06843c69271247a1dcc35e8125033614147e884bf0dea1864139419ba4e21af409294ff0ece1e3419287170342081c0cd88e3183e1bb44be8685277a0ec42608003043606c41d74235814a08d2115c0450319086635e82190652001c369421983b6011426241dba70a02e20e3d47f002225920dfc2cb06d225c2042d14121260ccc8124023804602120d7c0231b2906ae011889683431d9c116419b879e48f20c6c0650509053602a828c82371a9c34184fd1fb1021e309849a8067188c878402d806600b44b440338066021c088c729061e184ca3f80110dc225941db4087810e00ca049c30f0f5100b6019802d0d4a11f2043c6130e520c3c338402d810e01f401986df06ae021c98d86a50c2651fc2b686710c9200b2043d49b28fe15b40198b5b0d4a0a2414783510c920e3a019d47f0ada3704a239215080e2d6c0fe402d851e0f8c36f402b834206aa011c3d908ae00cc0158023005a521c71e402d805600b44918087084a358a043c02d022100ce21f8435005b008c30c9267005700ac21f8092805700ac0a6802d0126115c14f81131cbd00b601680930066115c6df4033812611ac9af803301260fcc2e385c9094206345d48bad01c22eaa019c02d010e024a015c02d012600ac01980878a4e147c6dd403387e600ac0cd808708da218c446809307e60e44301802d1cee10046df402b806616d42d98597005a024c043800108ae00ac2938da480570fcc049848b0002053401580230d961e2c3c285cb0236340c68a871d09c63442043c41d012500ce1f98093010e053404985ad0f16172c2e381bf038e1dfc0008d0709c6139468e8aa308ae11649b0402d805a053404980230b8e00cc2a1853d279a066c0d784e3043200040ed8b3d05023474938827f06fe331a0edc5c901c208aa0d7c02d004600cc2a1819b0b9617240d780e11a0906be01680230066150c0cd85cb0b8e341a0cdc09307e6122c2508e64806700b404983f30066021e245841c8067021c3808032810f171c043402d805a066c019d35f028d00b60cd802d035e0534011853d0066076c13a427f8b5a1e2c0df84570855076e2e585c704fe12d40ed427f97fe157a13ac0930b9208ae68c93cd0b92338c00085ad0f164d7c79384570c0100ce0cd8033033600b40d7814d0b96171c27181db81c2341a016c19b0046184c32581db0a7a00b4a3f801100662ffc1c64033a8fe05341f985cb0b92138c9af803283b7008c3b8814d0046192c30981ad0cd106de3b1895b0459066e0a680230a860b0c0db84b509c6066c0ed876f0c962c020cdc3f30126128c0a683550a1a39640cd8e74836f008c2a182c3045606dc7f783c88457) (q (ReplayFast.packedGroup 6 0x33c1204077805601f400b800103e6299ca009297056a058c242402b805601dc017810480ef00ac00b839b03e607440178108805702740178289002e07cc1ce80770202024482f801f0746000449780cd062a0b4428b8a23090a23dc316843900560f04a43825507b50276017801f002e07cc1ce828900ee0404048905f07460e74497831505a2145c38c4017805e0534017809d01a603dc1cf8047002e2f82069d47f0cde1dac3b883cd0bda027400081f301f64a5c08080d300863cd4157882681f71dc49c280010116089ca7f882681ef51fc017809d00021c54177896a813b007c1d1947f02850236000801a8063068c238401b811a006c8bf886104e1006e046809d22f61c7c03e801b203a00c4846833f094e183c294824b074211c43f88139113645dca5b8820813b00c400d86cb055500c60228270803700c400d8270806309c45b28271013a42348bd860522fa03dc8bf871f01f644f41a294b711661fd415f8dfb08963e54779874d11c245947808091006238da07dd17d211a0afc9458f9481ef2174138409d84e202748bf85210a1e45e48bb8c3d0a6e24aa04ec50912e902368bd84631de501d6284852f262203fa039c763045901c64a68018806b051c5c580e2805f0a4c0468ebb005e00d49fa958f15de051c10d4035805e023475d81f5052601f403a947f006a294c1ce82790e0a01cc2d9809d29024db427b80fb01ee01c408980010242209c13b84a7231a1c7c8c84121869a2f2c2c4411380fa023401a839d013a4db407b81f5290213dc038807300ea00bc13c8a531d76000488d88270f720d340b9409d80fa00d452981af013a00d4017807d00ea09e4046839d14a63aec0fa829329024db407d80f70ac6083c0008578813b01cc382803500fa294c1a682a329020ac2039d3cd006b07d499383dd005f061c9c2808d1d760a4c03e8aef04a2027401a93f5005e044c2b3807302ba10b40904073a7ea2bbc03993a1056104869fa830480e702341d493f5006a2bbc75d81f500fa01cca2382fb12260b9c20688d70401044e9c28a530de61da204ec5c126e10236046811315de496c03e809d052601d4090812312e5048603e809d00ea0484091d29d08310486000811315de4cbc03e829300e604842f887b71ff904860008f8d22a20afc84283032211044e0c3809da65e048c1ee408d82464cbc1ee958f15de048c997807d027a07d4149807300ea25fc9d280f7077a0f5494e803527ea07b40178113013a254c26381410efa023497586f325de052c8e3826a8227044c11a812106ca057a11ac3d5074e46aa0c3c0fb2749048eac78293265e4e1403e8075027a01cc1e988fb02461564007836b0b7e1eec3a1827903ea2bbc0c385df2461061e9fa807d00ea01cc47d847712a6023407b81870002125409986ea824701f403a938504f20a4c36c8aef24b61c149fa81230e6600041c291030ac9086e2b1801902661ad2091c70527ea01f403a813d00e64cbc9c283d311f61b64577925b062609e40fa829328fe086c3b980651f5e000409187b501ee0f5c11a4293a8fe26fa13cc1f515ea0a4a123cabd0aea0c2a121c94b17160c441714115822a0a9c56f423d81525242110c5d10a96072c2398506841f0fa419385e129750096012921683f319343e682130cd907b60f689b283b34e140a341a986760c22063c0110fae1854289822d279a17440e581a90ee2156449e80c68353185420f80070aba15620d0c0011dd506763c6927106a62e2411084cf06bd061e24a8018830b14cc9fa4127a26a049c022890682ab011401cc0391311049e25d80fb0c41042e125911d0239038e0009014812f06a41764047849601f4085824b01020fec04b804700fa000402585d1250a049c125815504ee038a093c5d1270a0f343b693c7030e08f2071d10d28bd025e121938507010206125862e808f092c03e834b0496055400083fb01020f2c04b80e303aa0a84023882681c7092c1fd803d242a011c51a85d0812f15fc435803c808f092c1fd8081079a090c1e5815500fa025c01e83470f220f0c3d1824724a24e842e883bf03b214d429f8127121202e402340978e520f341e583fb078a061411689930b8a1742040c3fb0496055400082df03424e1407188270486092c9c283fb012e0754040803d18f64b4a04bd38502aa067402d8347012e4d9c0fc8278833b4e1411e82470bd2179c96993a10b76083a071c24b00020fec0d093851f9e080c0ce803d068e038c1b6824725a60a949d0944113160bf2152c24b07f600040d0819d242a00f20d0c2df02aa080c1ed83810342209c377814711fa506a0d0c72903421b84373897085431bbc76e823d254217a2121c24306da3d9428d4241847a23e4120429f851e01140fe427985d63f6212bc74f07b9093e10986a714761b9200ccacd0aea2ec4127947f14824b145d384d7159a01ac0f3800125c61efc4378813018a0aa45d98257173e012c9ad8b83172e006417a8bab16e20e8c40c4257959a00043d0943f06e60a7a127cbb1159a2ebc1278257054229045d78b9f0f4e0e540f480010d8609e43f38b83043a4ff45d342a1849e2e7c3d38acd0f7a212c45286fd29022e9a12bcbb1159a2ebc15082a526da52049b884cd174e165c33b94470d961dcc12b8bb285432dc45d78bb114820a84154cacd0ae2) (ReplayFast.packedGroup 6 0x2ca458486d5011a228420a869b099a138433c8a2b16262bda046c04d1686002459f889d0c121ce41e58b2080ef01dc0fb946700122cfc5a08635009a2d0c0308b390d9a01dc32f800104c6028203bc04d168601845948257033600760f89317003a28aca408b37009a2d0c0048b3f0cbe000433b87471376480c45481bd06e621cc9348819167500760f8804d1686002459f865f0cde018459c879f000207ac3af801d0e26211c59b87830cea19e444e82750eb22bdc2cb859b0d9614ac28a80d9167a511c0be820d20de47a2031c063018250fa030c07700c228ac0048b3f009a2d0c00081890cbe029ca12408181723e72030c06101222ca2030c06100ef4a7400c406187be0fbc0048b3f0102139459b867700c201345a1879f000209f46598601108a18d45a087d926e22cf42cb873700ee06ac36586fb0e5502060468061899a002459f84e126da28aa026c04d1652002459f93850032397442588a5010216fc03087a70002512c9b884cd14560654231869d0cb20daa040cb3900c201345948009167e00049c280190102165c2ce8b3d0f76196411b8b37012613947d7409380122cfc000804d1652006411b8b371cba212c452884710121e9c51584e10246509c148936515ed02060268b2900122cfc9c280191cba2134000808114561384053857a81034e1400c81f5010205c49e38b3c810301345948009167e4e1400c8e5d109a1f8413e8b39259e2c22030c6cb00122cfc0268b290f4e00049c280192726212442588bb114a01843748b410be218d43938787031e512a030c04d1652002459f800116124e1400c9393109a1f8413e8929167242b459e8773001e0f4c7e881590136195c066819a80bb00640a380bc809b017456f8009009a4cba02ec08100ba0e7c023405d9612082c040824b0012017459f8b410c6e02fc0048b3f05822d02004c00900c20f4400c947f1456029c05c83cd161200040498f5b04162b7c2e18b4101a61dc408d40d39eb60b347cf8f05067e3e342f98f468127002403083d1003251fc51580a70172000402280931f3e3e6c06985c316821c847c68ebb20f1034e004806128fe0f4405c8adf273a0b6c072811c812751fc004806107a202e400c8a2b014e00040228f8f0ee64fb46f98f99049e3d1c2968b3880c32d0c584800928fe28ac000804b03ee2bdc06180610126519c56f807f022a034c36a8b39253a4af4a4b88370032133459b8b19297a03ba069c0011df9024e0308b4316120024a3f8a2b00022d0436780930032034c94d825f0f1e029c7cf40d3800201fc08a8efc81272d0c5848b410d9e0184004947f07960af494d8adf00fe045431d8f3c80c300240fb80010c9e4abc0fb947f292e3fdc7fe859505464ef2005c3fd008d002600492c5166d0026594800b16821e94a3f8a2b03d6000425580c50126002407f837319b6213442288731026135c02285eb044a018404f933902261a7c148842107fd024ea3f8a2b09ae0314594800b16821e94000827300c217c4a1f400ba8fe28ac03984e3166e13340058b29024e034c004804501264ce40308af70cf6062c78d41279456045404940d3a8fe28ac03984e3166e13340058b2901260184139409383d6000497187c510960fc2039c0290d59002e005870d01a5002e962837310322cec594872d025e002c341933900e6024a005cb37084651fc51584d700022bdc34f812710ea018440d800b0dbd04be1b98097059d049ea3f8a2b099a138c428829d166d048e05382c4824319e40f484530856213422587de822728ac57b82d3166d03fe07f936d01f7025c02280fb024e042699785f081ff03fc022833501f503fe022800101f652ec30c82aa81f7025c00080fb0b1a0a3c2228c1681f70004147844501fd02f609980e2812f1ccc30c8865000652ec975800110323aa4327840701a60d0a004c0010c2a499c20b841b10ca01140038009017a025c39995430e623aa464685390dc6193c47a870901a6376c21e4097817a185420b88650012001c001841b01f644d4000842f012e055c33785ed0fae511c2df82211021025e2718097192a10dc24240bd808a44d400080bd265e0a3c75785d6817b1854022841701f644d405e81090b7e4c9c9c293cd039600540fc855882130a24000866f09c6017c24240bd8c2a21940038003008a106c07d913500020ebc32793cd090a2c1425c86c523ea04745f080bd104d04062df93cd075d03fe0b48ade81f7000400d91350d4503de1ea938507a5039621d8fd8813312d404c40d3a3fe099413440cf82a606a42019094819b1d9c373895e805300a42e7409d8d061a045b640958002453c0a78001008a08ca048c017265d01de3d085930b31019e2fb8463026d005e00b80439d7609ea01ec65d0f3e1b3c02188bf0d321e0401e40438d9e1e1c3c1881d0c4d00f69648758805705bca0b4017807a005c03b80910736074401583ab008642948fd80e48087005c03b839b03a207cc01e802b075601f4497947f012208141e083cd03ba255c1ad815d007e04741be83b32b4900f60f9802b00fa005c1cd807703a2042404880010e360e7c0238043125e06e404a81d3007a42941e583cd00ce1ca41a0848480cf01f4000947f104e2b645f58b6f17de197c77d9093204a45048c8806704ce08440978c81296d025603e809505d6)))) (q (q (ReplayFast.packedGroup 6 0x4e9c28d1503e2002c550806b00de33840f580b71a2213843d389df00020dcc03483f9081e0e0c0318c9703860714424884d0faa210c2e88c7b02d6165c687813102560224046400b80164e1402e400b80de338400481e9016e34443d3800100260dcc1fc88490faa00ec33c800b052a066c1d08cc502a205ac22f846308550176abf80c4802701bc670800903d202dc68880012722212c4528013007619e464b838b00ba4e140bd845d1b21004e01d80010036139468180cb0002006c2728d0300de338400481e9007602dc68893910026213431a88731a2649a4066c8191a1903160378ce1001207a405b8d11007619e4000817b20d502ee2ba8008816f51fc55080b709ae4b1468140b780de338400480d728fe2a840378ce1001200042ba8d1300d627849628d03018a15ac0348d0d1a2a2064a23811105d901be0058a530335002e0cd8c11000201f4004800b19c201bc550947f017600ec6888d030cf218e426a875a80df00040058ce100de3444962801c80df0e5436180b7081e010410e93fd1a05002e0fb800a80db0334037806d145d033652a806b15c50306001805504d902fe464827f22b902763b886710c8e021e3b8847d0de101c6026807128fe01fc25e92bd005a07dca4b87dd00a2193c1b34071809a4f34997839f28fe01fc94e9385000207bc2db83cb2a0206d404e80bf00e22b64525859100d63a22038c001010e209c4a8939d00e1021e9d0834f27da021c0f08fd8817f01fc08a8b4b1d41027604e831c811f02e47a3404d819a023c05f80c1009a0342060c5c10b7e0302068c07d01a103060608b7881a3034494e8b7881a302fc60a8a5b031202a474a8b35116a3aaa060cc39182a2fac05f8a5b0182302c2058ae8818307dc0609327019b30942b88ae88183062405f8a5b03ae00040fb85d1298e4a141be8f9c817f02fc6128571020d02fe0488c0b17d6041c94e87050fb24dc45bc8c391862165c0ba40ad833a0e92047c08f18290276191809d02f1028e631856918cd01c600086830d023b1c27e838525aa3f62030c07117ce0182049d2710f1a155c11f9273086248f41af407785ee01dc19d8092813307f404c8066811f0ddc05f808f01462df42cf80ad16ed028e05f808f0b5616840518c34817f023c2d28b730b5630a2051c0a3015b2b0c2bb856b0199028e04785ab15da15dc2b580c0811f4dcc2cb93cd0b2e03442d385a1017e028c52a80a909ba30146128ae300d6023c1c140a38b2e03442d385a1017e028c069944b01c22b9400884eb015a15a400b40d381a2165c2d385a1017e028ca25801109d6034c056c0ad264e506c0e58709004219aa05fc0a3017e30140708add0ad6301a05fc0a3017e295405484dd278e173c57181cb039e138c03593791836119492d80c501d21efc437939f26ce010205fc1e50146038405f8a1f15ca137405493c70b9e072c0e784e326f22b84232925b018a108c25788750f9203b49b382f8817f028c3a093c70396568c06986e9017e506a069c575002d028e6118a5909ba02a4a258a590146138c61880d32b823022069cae700d615d41c1801706e60dfc6438bf681472964573806b183a03142b580e918561f14ae0884b1812028c416801681a30344561857116e5034606880170aea2b0a068c6e9158615aca238b74819b2dd40708b76818330d40708c2e817f1c240ed40bd808e0e9205bc395016d02b637488c0814707a414c409da8fe0272050c2030475027e000896a81370e2c35f409386620cf47f54077865a069c19782f680c3029c53d403d815602b45234017802e00f45bd947f00ed00f660b8001007a4e145758c3b0cc6018461b947f009629745eb80ab0186028c94e8c26802f005c01e4061807a1a4400b403d800200f40308c26811b200483540618ae22baa01ec03d182e30340498c37270a2dec9c9884d0f8e2bac046870514ba07fc3f5403d811a30340498c370f4e30ec0308aeb03d20fdc42588a50136305c32e906b0d3a19dc01e8c2109ca297204dc093286e0182046c093011a30da049c09316f64e1461d8aeb182e3034a3f8a5d03d6000433180ab08f250cc4268c330f8e414c26681ff01d5024ea3f818900ef000405c8a5d014e2bac03f81ff1d11018661d8c0d16f630dc5758061000201dc046c4db182d01de659884b114a1a7432e8c1680c32dec6068c3b00c2297461b868b09b619749468bd701a216ac3d0807d2ac2027c0cc871480c330dc214868a807b18d406e8017157a067c01e81e7270a1ffc2b8856b12f630b40708c330d161974a194017802e4cba01ec06115d1005e00b80010079005e00b8077011a0134030863503fd00f61fd801700fe0dcc094858b257a4c9c94e84cd116a0d2404980df15d62bb401e8ad8812722d438a85f9025a0182046c0170002408c6d493a9279a4a1495a4077802e01fc0008ea11b524ea49e692850169018631a8aea809b0bfc574401d9fee142c242400980c2066c0048b3f00ee2b7c31c804d1686197c0308b390002007400c85a9011a2ca413e8d8d0f0609d2046c04d1686018459c801d003216a403b8009167e197c0fb808d114222742de86d5161102360048b3f15be18e40268b430cbe1e7c00084150d36133427086791456179457b401d80122cfc03b8adf0c7201345a1865f00c22ce43cf8001003a) (q (ReplayFast.packedGroup 6 0x144517409780a228ca04ac05114f9024e0288a3681230144554408f80a2290a046c051150d02260288a96810f0144546408380a22a9a03cc051157d015602884ea802301440084031867e00c201bc661001500be06a802f1e7e00dc03c805502aa3ff2040c04d0d4d01fe8b18457231d01ce01784ca803b00bca104005809a00740009339024a51fc00893850d4e19fc33e8695028e01cc022861b131e491c35d800504461c3c3b983e5014a0a52039cfd9079a13f200ec04d00e61a9c340800129de4fd400e4073809a4cbc1fd86a724321ddc000947900e604940ef83850e564c9c0cd404b8b7e0daa00ac0b9002a00bc0828d71009501ee08f883f197e0de4648404b8002012a033c07300ce0114a3f803880cf0134a3c86a70e6223cc06d8ffc80c70134337405f815201fa026c04d226a017c182404d80be004c14f804c80bf018c03392c500bd019e00980b280c701f4026405b8026216a018c60f0061014600a936c809b004c1a5404b805e3fda012c009025a006200ac02f09ca021c04680150096019c0268063052601141a58051050a1e34ad5805b049217742f384170866038429994bf0049016e001805b10461062026c293002a019c40c804b010e0244272802f069607f402f84c10516082404c807b009a0862033c04b002a021c272802f01020a4c1a581fd00be07ec145820900cd02060228015005e216a031c045002a139402f818c80970054272802f00c6025c02540638122018c04684e5099a020403184e50122005407380f880c7002400a808d010e024427284cd28fe02541488063000215d46338d0b024233a2031c00119ce31946848d2303d204d2025c819010607f200fc0170aea350a00ac02f0112007c04381f509ca00549b88c8d011e07f2012c025091e129427d8f2c804b04ec012849108c63caa00ac04b005e022400f809109ca0ea41af800f144e0052025c02f0112007c046808703ea1394a3f87290ba2018c116804b0a6a3d547f7404b948a0f9c482804b0429018e00f947f03ea1744394876500c614d42c1815b0429022604481f50ba2024c04894472a3214d4056409383ea17440488093191a125a049c093005e07f2049c08703ea1394017808fa80203f2046c08703ea00bc80f408981220eba043c001005e121427280f5010e02c4057877d05d5021e272802f287210dc2ee865081074bac15c408180120004a3f80810146346c6748d231a1607a43d385f507ed02061cc856919c5008e19b802280ff134c9ef40758fa60cf4198901280e301d4038407b836618c4325890b2ac201d69b88631023206cc66884b5100901c60d981190dbe1c0c204406f880a08ba036c013051d01a612e928b019d017635a816501690136a3f866101e1012e9e38ed4807700ec337817b03ee0004a33807f00da3bea01dd32f0026002c9c2802b0002176c3308080805700ac5dd803b1562029c000814705c6023a015cb53195600ec0258cf5156201ac9c28d3d005650d442688470f8e22742b588511a6a010479281f1009633d49c28d3d00761c2c2ea85d118f613ac2cb8d390d1a166411686cb242900ae01d802b1561012e01d8ab1001602ac000938502f619bc7ce804b009a000465592df0349012e9c281ef28ce11543799190807701bc0348b53012233d40f4805d009634f401d8cab286a212442687d510e615ac69a936d2902051403884cd1a5633345dd91fd02a211347834071801600ec9b6948118f61334126406f9e4a2d4a034c04b1a7a01740488cf5010607d40268b5303d21e841fc856b1a6a2114409803b26da52046959371043e0674666405d96a632ac1c58389072633d402694691a75012e5a98f250ad64dc469a8773288d00ae26e800a805302a4005402182de0e2c0f28151062e06041fa87790ef6032401540138042004c0f8929d04721742009c02128fe004401486670cca004c1099395059e1a940db804b02ee0ea40498a8080973cc4014c01307ba0e74010947f0022012c64a80290c2a011489a92550a2624dc14440298002008401486a5002632541ee92c528fe0e8c03d80b91fee0e741418903084e4ef447a8301104e0182014c021059e185401086710cfa1aaa010c0290cde1dd401085ce805319bc3ba85cf0cde1dd49b8809d0cde3cc4336864b0eea4e1432d85ed017213ac1e993651fa22a6c014939500ea0a6c00540298cda192c3378775013a3cc49c283d31fa2196c17895750bda05840149447018e0a02014c3d3061e192c00983a9127a1c5c1ae831f0ab2141c0ea847f0182101a009c00100524e14009805d00de01c49ca8069028e259c881407180de0404014406f805201bc37495c1092d01be02e800100fe4e547fb4069817201fc036897b0bb63a5a014c66f0027004c95e8029273a0004009869100ba0044352811d010e01c400b83ab04b24f34a6380210f9a1122014c0130096045c18780290d4a01a2009c02900ba1a940108089017201bc0094089a53a4e140d684968027000425e80131f3501be08e806f017a0eaa037c35d061e01a60dd825280c7299c403405d80ba01f49ce839b027e118c04f405d9b820522009c46308ae3a24a5d8f8e80170aec05b8d1100162a84270806f19c21e9c000800900d6004c00c805d06e650fc64b81c50135017602e80088027004c02ec56b0199) (ReplayFast.packedGroup 6 0x745a6879d0c520104290803500a1000e039800b008a4ad400088e7004201f41258fd90046081c05a80b7013a0afc35a8049009e419401390a5098a420c0878949211601bc165800280170034000800a801b0004015801a801700b407d4005802a001c0079385000a00649e6800b2aa1001600a8001000e008c0079385279a0dac00284a7003215cc0064019801e00040038047004500563b99385013600040038023001e16fc0308147001a3e7c2948f46801b00dc006400f800e00549c2800f0066013400080230cc20092007c015270a000400780450f9e1dcc3b883e50049003e000801502524e140078771010a006415f833301363e2a00cd385013600540008773025200a49c2802f18a20062014c32f0672003c8414015a70a000402a80151dba051cad780330a86001c00285451be60f944838009072600e401d401580aa0004071801500a6001c00a80010f9e3d1c0229017000a015407193850046128c00483930079005602a80e3000209740148075002a001c008870e80ab00040098055018a1ad475d80450f5501569c2801d0066051a00ad38506e6000400a80690116014e0078869202500e61b98001000e008c3308108805f00b41f280130f5900ae017803880371a8c00d400d801a00aa028c00d02f5013600682e2809700340c14047801a015a020c00d04ed00fe006809680770034691401d803a051c00e8545017209ca00ed29d00022174731801d1fed00c6004802d805a011c01d803f0096010401880451eb500c601f89331f3e118c744810b030a01340188f9680970afc025404da9762d3402c404b893a006c248803f00820114225908b06324222023c619088e00ea020c0451f360afc848403b807e00ec7cc8499003612347c98319040d00ee32c803a807f00fc20c929d013500ee01184a5093a45bc8c3801b063209ba01ac0332a42003401980070002008c99780350182060c01d80410cc201e405589328083003405d81828077030400086cf00521e7405a8296806b00341cf83a3008e0df2019d3850b7e001c9e6836a805b001c011402980fe01148c7846308963bf403982608047008c77d84632319008e8c6802300e605fa011d16108ae4632006c0c1018e0032010c62500650036040867f258a00041cb804d008a3f649628001010201341118003013a08ac2424003800600341f04017805e0682008c3bb0a9e11d439f8217280e03da005c04b000b002c3b980050dce1ba420b8001017d002e37481d8800b1ba4002876700220e3c56a803b0dce4e1400b87730b9e003c08f814701c6002c011802d01620082011c41700e100863e788c6802f1d9c008838f15aa1ba4002938500f600d2008c6e9000a1b843739385002206fc0e3802b000200a42cb802101122e84675883f09b2008c3df886f002e10842b588d119e1008e00280890046002a010c6e9000a4e140148597015a1b9c3708011001e06fc0e38001005601043ca803b0f4e0fdc422881300a2023c048809905aa190c10e82910ba2072c0e694dd06e2021c010808c80a31ba437386e1038e00ac0df80410186014400584df0479014637386e1002200a437481c7005600149c28bb5014a040c252800a8053014437480050dc21b9c0df81c7000200ac020801100a6022467581e30186136401480ed129e1efc0b7817110de334c67987450b6a03ca014c6e9000a014c044802900a1014e02886e90dc21b9c0df81c7000200ac0208011270a07949c9884d108a1f8440980530122190c14880a3032642ec007816d29ba021a029c0510dd21b8437381c7005600049c9884d0f4e004401d80290af6066405940518dd2001437086e7038e00040158011270a023c5d08bb5014a07ac3d383f70206213443987450922002a01dc0010dd24e145c780050076002c648802b272621343e38b0b012a137c03587ea80771ba45859385028e02545c787670dc21b9c09281c7071e002c0338244800b001401d402383c6017a00fc6070045005e02091fd19d5001e00b80130e66014400f8013000e00bc99780451fee013404f400780b6004c00b800700a9007e00b80070026007c017805300ab02d403b4053802e004c3998051894e0004391401f80b6007c30b804d1405007e026806300aa019200bc77100c5001e0318013002e007c754938509da001c3639271008a1d2c54040078026005c017801f0c2e0d2c9f387750006001c2e88329039a08c4009830f296a02841b7401f802e185c4fb80170c2e01342f7866c802f007c03683270d822a640268013265e1cbc02880c9023a005c057872280a3007c036832700261b0454c872f2532216c009932f25de013402980b7003a14442a682ab00560144188819080db004c31780a900d901963ba85ce803f004c3178013051e007c029836106c6004c754804d00fa007499794b500ca07041554065809a02f200fc0131e1e3aa4032828b04b6007a01ec03d0032029c04140c9850e00bc14640c7809a4ce2062d38501350306114809a80a30144086403980a200e205ec05115fd02e60288902816f0144ac3403b80a200ea05ac05112b100f6028803c80c3014403040b380a223a2058c051048502be0288246815b01440cb40a980a2109a052c0511005028e028894a813f014454d401180221a1204ec05124ed026e02880b88133))) (q (ReplayFast.packedGroup 2 0x4c75d8023117a35641568efd056e007c0088ee8800f04a400380450002003475d8ff6801b00046a88168800f003c0028001000e0026011800d01560022007c001000e002c00780151f1a059c0184015800223ba007c0011d760722006c0930cbe00fa005c1b1000701140018001005a008c002800900ba) (q (ReplayFast.packedGroup 1 0x46f980631aa2000c3d54009800a0022003c005000e0026031800a800f00140318007001e00140008008800f001c00781290002059c0b28045002e) (ReplayFast.packedGroup 0 0x608009000a000c021800100c6008c39987230095000e0048007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36590 : (runProg 6 (evenMask 217) (s36590,get4 s36590 0) p36590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h94 h100 h102 h108 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36590 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3510,Z7055,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4656,Z7792,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6314,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3733,Z7201,(R (R Z193 u76 76) u100 100)⟩,⟨Z1004,(R Z4824 u90 90),Z1004,Z1004⟩,⟨Z1925,(R Z5510 u90 90),Z1925,Z1925⟩,⟨(R u127 Z2840 127),Z6710,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4024,(R Z7401 u88 88),(R Z400 u88 88)⟩,⟨(R u22 Z1194 22),(R Z4964 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2131,Z5751,Z2131,Z2131⟩,⟨(R u63 Z3031 63),Z6809,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4322,(R Z7553 u88 88),(R u79 Z657 79)⟩,⟨Z1401,Z5091,Z1401,Z1401⟩,⟨Z2326,(R Z6046 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z6937,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R Z7091 u88 88),Z35⟩,⟨Z925,(R Z4736 u76 76),Z925,Z925⟩,⟨Z1765,Z5290,Z1765,Z1765⟩,⟨Z2594,(R Z6395 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u22 Z255 22),Z3827,Z7221,(R u22 Z255 22)⟩,⟨Z1065,(R Z4869 u102 102),Z1065,Z1065⟩,⟨Z1942,(R Z5559 u90 90),Z1942,Z1942⟩,⟨Z2884,(R Z6734 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4068 u76 76) u90 90),Z7451,(R u65 Z449 65)⟩,⟨Z1274,(R (R Z4993 u76 76) u102 102),Z1274,Z1274⟩,⟨(R u44 Z2148 44),(R Z5810 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3086,Z6846,Z3086,Z3086⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4386 u90 90) u102 102),Z7604,(R u94 Z705 94)⟩,⟨Z1429,Z5141,Z1429,Z1429⟩,⟨Z2357,Z6110,Z2357,Z2357⟩,⟨(R u63 Z3268 63),Z6959,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7133,(R u65 Z69 65)⟩,⟨Z964,(R Z4759 u102 102),Z964,Z964⟩,⟨(R u36 Z1821 36),(R Z5424 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2706 49),Z6539,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,Z7255,(R u15 Z305 15)⟩,⟨(R (R u22 Z1097 22) u30 30),Z4903,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2019,Z5605,Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6757,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,(R Z4116 u76 76),(R Z7499 u88 88),Z503⟩,⟨(R Z1309 u30 30),(R (R Z5027 u76 76) u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2180,Z5855,Z2180,Z2180⟩,⟨(R u127 Z3153 127),Z6884,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4460,(R Z7657 u116 116),(R u15 Z731 15)⟩,⟨(R u94 Z1481 94),Z5181,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u112 Z2387 112),Z6162,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,(R Z6998 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7172,Z141⟩,⟨Z981,(R Z4799 u90 90),Z981,Z981⟩,⟨(R u36 Z1837 36),(R Z5474 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u22 Z2769 22),Z6595,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z359,Z3980,(R Z7287 u116 116),Z359⟩,⟨(R Z1176 u88 88),(R Z4929 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2049 36),(R Z5718 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2992,Z6786,Z2992,Z2992⟩⟩,⟨⟨Z568,Z4194,(R Z7529 u88 88),Z568⟩,⟨Z1381,(R Z5048 u76 76),Z1381,Z1381⟩,⟨(R (R Z2238 u108 108) u111 111),Z5983,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3203 u30 30),Z6907,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4594 u102 102),Z7747,(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5226 u90 90) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6219,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7034 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7070,(R u65 Z22 65)⟩,⟨Z864,Z4676,Z7806,Z864⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5263,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6350 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3742,(R Z7206 u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4835,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1930,(R Z5519 u90 90),Z1930,Z1930⟩,⟨(R u127 Z2849 127),(R Z6717 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4032,(R Z7409 u88 88),(R Z404 u88 88)⟩,⟨(R u22 Z1198 22),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2136,(R Z5793 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z6819,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,Z4338,(R Z7562 u88 88),Z671⟩,⟨Z1405,Z5100,Z1405,Z1405⟩,⟨Z2330,Z6062,Z2330,Z2330⟩,⟨(R u63 Z3242 63),Z6945,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7095,(R u1 Z41 1)⟩,⟨Z935,(R Z4740 u76 76),Z935,Z935⟩,⟨(R u36 Z1773 36),Z5297,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z262,Z3831,Z7229,Z262⟩,⟨(R Z1074 u86 86),Z4876,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1950,(R Z5567 u90 90),Z1950,Z1950⟩,⟨(R (R Z2909 u88 88) u128 128),Z6742,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4086 u76 76) u102 102),Z7460,Z459⟩,⟨(R Z1286 u90 90),(R (R Z5003 u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2152 44),Z5818,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3101,Z6854,Z3101,Z3101⟩⟩,⟨⟨(R u94 Z709 94),(R Z4393 u90 90),(R Z7630 u116 116),(R u94 Z709 94)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5158 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2367,Z6122,Z2367,Z2367⟩,⟨Z3317,Z6972,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7144,Z88⟩,⟨Z969,Z4769,Z969,Z969⟩,⟨(R u36 Z1825 36),Z5440,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2731 113),Z6554,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,Z7263,(R u15 Z318 15)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4908 u76 76),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R Z2028 u111 111),(R Z5622 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2961,Z6763,Z2961,Z2961⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4130,(R Z7504 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1341,(R Z5033 u76 76),Z1341,Z1341⟩,⟨(R Z2184 u108 108),Z5872,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3164 127),Z6889,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4518 u102 102),Z7669,(R u15 Z741 15)⟩,⟨Z1499,(R Z5208 u90 90),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6178 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7006 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z7176,Z158⟩,⟨Z985,(R Z4804 u102 102),Z985,Z985⟩,⟨Z1880,Z5481,Z1880,Z1880⟩,⟨(R Z2800 u102 102),Z6622,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z375,(R Z3994 u90 90),Z7292,Z375⟩,⟨Z1181,(R Z4934 u76 76),Z1181,Z1181⟩,⟨(R u112 Z2076 112),(R Z5723 u102 102),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3003,(R Z6793 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u44 Z585 44),Z4206,(R (R Z7536 u88 88) u116 116),(R u44 Z585 44)⟩,⟨Z1388,(R Z5055 u76 76),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5999,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3211,Z6911,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z764 15),(R Z4610 u102 102),Z7757,(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5230 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6230,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7039 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,Z7081,(R u65 Z26 65)⟩,⟨Z888,Z4704,(R Z7830 u116 116),Z888⟩,⟨(R u36 Z1723 36),(R Z5278 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2551 49),(R Z6371 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R (R Z7212 u88 88) u116 116),(R u65 Z226 65)⟩,⟨Z1023,Z4847,Z1023,Z1023⟩,⟨Z1934,(R Z5535 u90 90),Z1934,Z1934⟩,⟨Z2859,Z6723,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z4044,Z7425,(R u1 Z415 1)⟩,⟨Z1202,(R (R Z4976 u76 76) u90 90),Z1202,Z1202⟩,⟨(R u44 Z2140 44),(R Z5799 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3057 127),(R Z6826 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z693,Z4360,(R Z7566 u88 88),Z693⟩,⟨Z1409,(R Z5112 u90 90),Z1409,Z1409⟩,⟨(R Z2344 u111 111),(R Z6090 u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3254 127),(R Z6950 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7101,(R u1 Z45 1)⟩,⟨Z941,(R Z4746 u76 76),Z941,Z941⟩,⟨Z1808,Z5304,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6442,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3848,Z7236,Z284⟩,⟨(R u22 Z1080 22),Z4886,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2001,(R Z5575 u90 90),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z6748,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z473,(R Z4094 u76 76),Z7484,Z473⟩,⟨Z1292,(R Z5009 u76 76),Z1292,Z1292⟩,⟨Z2156,Z5827,Z2156,Z2156⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6866 u116 116),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z715,(R Z4410 u90 90),Z7644,Z715⟩,⟨Z1447,(R Z5163 u102 102),Z1447,Z1447⟩,⟨(R Z2371 u48 48),Z6138,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3323,Z6978,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7156,(R u65 Z116 65)⟩,⟨Z973,(R Z4775 u102 102),Z973,Z973⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5452,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2739 113),Z6562,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3879,Z7270,(R u79 Z334 79)⟩,⟨Z1151,(R Z4918 u76 76),Z1151,Z1151⟩,⟨Z2033,Z5650,Z2033,Z2033⟩,⟨Z2981,Z6767,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z518 15),Z4148,(R Z7510 u88 88),(R u15 Z518 15)⟩,⟨Z1364,(R Z5037 u76 76),Z1364,Z1364⟩,⟨(R Z2188 u108 108),Z5962,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3182,(R Z6898 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z745 79),Z4528,(R Z7685 u116 116),(R u79 Z745 79)⟩,⟨(R u94 Z1542 94),Z5215,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),Z6198,(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩,⟨Z3420,Z7012,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z162,Z3684,Z7189,Z162⟩,⟨Z989,Z4810,Z989,Z989⟩,⟨Z1896,Z5491,Z1896,Z1896⟩,⟨(R (R Z2804 u86 86) u102 102),Z6647,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z379,Z4002,(R Z7311 u88 88),Z379⟩,⟨(R u22 Z1186 22),(R Z4953 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2107,Z5732,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R Z6798 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4232,(R (R Z7543 u88 88) u116 116),(R u15 Z622 15)⟩,⟨Z1393,(R Z5064 u102 102),Z1393,Z1393⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6018 u116 116),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u94 Z3221 94),Z6916,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4620 u102 102),Z7765,(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1627 u30 30),Z5236,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2535 113),Z6254,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z7044,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R Z7086 u88 88),(R u65 Z30 65)⟩,⟨(R Z914 u90 90),Z4728,(R Z7852 u116 116),(R Z914 u90 90)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5284 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z7217,(R u65 Z238 65)⟩,⟨Z1037,Z4853,Z1037,Z1037⟩,⟨Z1938,(R (R Z5554 u90 90) u102 102),Z1938,Z1938⟩,⟨Z2880,Z6729,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),(R Z4054 u76 76),Z7433,(R u65 Z440 65)⟩,⟨Z1248,(R (R Z4982 u76 76) u102 102),Z1248,Z1248⟩,⟨Z2144,(R Z5804 u102 102),Z2144,Z2144⟩,⟨Z3068,Z6840,Z3068,Z3068⟩⟩,⟨⟨(R Z697 u30 30),(R Z4372 u90 90),Z7576,(R Z697 u30 30)⟩,⟨Z1413,Z5120,Z1413,Z1413⟩,⟨Z2353,Z6098,Z2353,Z2353⟩,⟨(R u127 Z3261 127),(R Z6955 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z7112,(R u65 Z65 65)⟩,⟨Z951,Z4751,Z951,Z951⟩,⟨(R Z1815 u100 100),Z5311,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6483 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3859,Z7250,(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1088 22),Z4895,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2009,(R Z5586 u90 90),Z2009,Z2009⟩,⟨(R u113 Z2943 113),Z6752,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z483,(R Z4100 u76 76),(R Z7491 u88 88),Z483⟩,⟨Z1302,(R (R Z5022 u76 76) u102 102),Z1302,Z1302⟩,⟨Z2170,Z5844,Z2170,Z2170⟩,⟨(R u63 Z3128 63),Z6880,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4428,(R Z7649 u116 116),(R u15 Z726 15)⟩,⟨(R Z1471 u30 30),Z5170,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2380,Z6154,Z2380,Z2380⟩,⟨Z3327,Z6992,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7168,(R u65 Z127 65)⟩,⟨Z977,Z4779,Z977,Z977⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5459,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2753,Z6579,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3886,Z7279,(R u79 Z346 79)⟩,⟨Z1167,(R (R Z4923 u76 76) u90 90),Z1167,Z1167⟩,⟨Z2040,(R Z5678 u102 102),Z2040,Z2040⟩,⟨Z2988,Z6780,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R Z7524 u88 88),(R u79 Z555 79)⟩,⟨Z1371,(R Z5042 u76 76),Z1371,Z1371⟩,⟨Z2231,(R Z5973 u88 88),Z2231,Z2231⟩,⟨(R Z3199 u30 30),Z6902,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z751 79),Z4548,Z7739,(R u79 Z751 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5221,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2518 49),Z6207,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7020,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3701,Z7195,(R (R Z189 u76 76) u100 100)⟩,⟨Z995,(R Z4815 u90 90),Z995,Z995⟩,⟨(R Z1919 u102 102),Z5501,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6695,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z390,(R Z4016 u102 102),(R Z7385 u116 116),Z390⟩,⟨Z1190,(R Z4958 u76 76),Z1190,Z1190⟩,⟨Z2113,Z5737,Z2113,Z2113⟩,⟨(R Z3017 u90 90),(R (R Z6803 u88 88) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4250,(R Z7548 u88 88),(R u79 Z646 79)⟩,⟨Z1397,Z5070,Z1397,Z1397⟩,⟨Z2300,Z6034,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z6932 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4638,Z7774,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1631,Z5244,Z1631,Z1631⟩,⟨(R u113 Z2539 113),(R Z6294 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R Z7050 u116 116),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3515,Z7067,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4664,(R Z7794 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5260,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6323,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z194,Z3738,(R Z7202 u88 88),Z194⟩,⟨Z1010,(R Z4825 u90 90),Z1010,Z1010⟩,⟨Z1927,(R (R Z5512 u90 90) u102 102),Z1927,Z1927⟩,⟨(R u127 Z2841 127),Z6713,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z401,Z4026,(R Z7402 u88 88),Z401⟩,⟨(R u22 Z1195 22),(R Z4965 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2133,(R Z5789 u102 102),Z2133,Z2133⟩,⟨(R u63 Z3036 63),(R Z6815 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4326,(R (R Z7554 u88 88) u116 116),(R u79 Z658 79)⟩,⟨Z1402,(R Z5093 u102 102),Z1402,Z1402⟩,⟨Z2327,(R Z6047 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z6939,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R (R Z7092 u88 88) u116 116),(R u1 Z37 1)⟩,⟨Z926,(R (R Z4737 u76 76) u90 90),Z926,Z926⟩,⟨(R u36 Z1770 36),Z5293,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2597 49),(R Z6398 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z256,Z3828,(R Z7224 u116 116),Z256⟩,⟨(R Z1070 u86 86),(R Z4871 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,(R Z5560 u90 90),Z1943,Z1943⟩,⟨Z2885,Z6735,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z450 65),(R Z4072 u76 76),Z7454,(R u65 Z450 65)⟩,⟨(R Z1282 u90 90),(R Z4995 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2149 44),(R Z5814 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3087 44),Z6847,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z706,(R (R Z4388 u90 90) u102 102),Z7617,Z706⟩,⟨Z1438,Z5145,Z1438,Z1438⟩,⟨Z2358,(R Z6114 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z6962,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7135,(R u65 Z70 65)⟩,⟨Z965,Z4761,Z965,Z965⟩,⟨(R u36 Z1822 36),(R Z5428 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2707 49),Z6543,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7256,(R u15 Z308 15)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z4904 u76 76),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R Z2024 u111 111),Z5606,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2955 113),Z6760,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4120 u76 76),(R Z7500 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1310 u30 30),(R (R Z5028 u76 76) u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2181,Z5860,Z2181,Z2181⟩,⟨(R u127 Z3154 127),Z6885,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4464,Z7659,(R u15 Z732 15)⟩,⟨(R u94 Z1482 94),Z5185,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u112 Z2390 112),Z6166,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z6999,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3666,Z7173,(R u36 Z148 36)⟩,⟨Z982,Z4800,Z982,Z982⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5475 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u22 Z2773 22),Z6598,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z365,Z3982,Z7288,Z365⟩,⟨(R Z1177 u88 88),(R Z4930 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 Z2064 112),(R Z5719 u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2994,(R Z6790 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z579,(R Z4198 u90 90),(R Z7530 u88 88),Z579⟩,⟨Z1382,(R Z5049 u76 76),Z1382,Z1382⟩,⟨(R (R Z2240 u108 108) u111 111),Z5991,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3208,Z6908,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),(R Z4596 u102 102),(R Z7751 u116 116),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5227 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6222 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7035 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,Z7073,(R u65 Z23 65)⟩,⟨(R u22 Z875 22),Z4684,Z7813,(R u22 Z875 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5265,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6354 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3745,(R Z7207 u88 88),(R u1 Z213 1)⟩,⟨(R Z1020 u116 116),Z4836,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1931,(R Z5525 u90 90),Z1931,Z1931⟩,⟨(R u127 Z2850 127),Z6719,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4038,(R Z7410 u88 88),(R Z405 u88 88)⟩,⟨Z1199,(R (R Z4972 u76 76) u90 90),Z1199,Z1199⟩,⟨(R u44 Z2137 44),(R Z5794 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3050 127),Z6820,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z676,Z4346,(R Z7563 u88 88),Z676⟩,⟨Z1406,(R Z5104 u90 90),Z1406,Z1406⟩,⟨Z2340,Z6063,Z2340,Z2340⟩,⟨(R u63 Z3244 63),(R Z6946 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7097,(R u1 Z42 1)⟩,⟨Z936,(R (R Z4742 u76 76) u102 102),Z936,Z936⟩,⟨(R u36 Z1774 36),Z5298,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2633 113),Z6414,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3832,Z7231,(R u22 Z263 22)⟩,⟨Z1075,Z4877,Z1075,Z1075⟩,⟨Z1977,(R Z5569 u90 90),Z1977,Z1977⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z6744,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z462,(R (R Z4088 u76 76) u102 102),(R Z7471 u116 116),Z462⟩,⟨Z1287,(R Z5004 u76 76),Z1287,Z1287⟩,⟨Z2153,Z5820,Z2153,Z2153⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6859,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4396 u90 90),(R Z7631 u116 116),(R u94 Z711 94)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5159 u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2368,Z6130,Z2368,Z2368⟩,⟨Z3319,Z6973,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7148,(R u1 Z91 1)⟩,⟨Z970,(R Z4770 u90 90),Z970,Z970⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5441,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2732 113),Z6555,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3876,Z7264,(R u15 Z320 15)⟩,⟨Z1129,(R Z4910 u76 76),Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R Z5623 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2965,Z6764,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),(R Z4134 u90 90),(R Z7506 u88 88),(R Z510 u90 90)⟩,⟨Z1343,(R Z5034 u76 76),Z1343,Z1343⟩,⟨(R Z2185 u108 108),Z5954,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3166 127),Z6892,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4520 u102 102),(R Z7670 u116 116),(R u79 Z742 79)⟩,⟨(R u94 Z1529 94),Z5211,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6186,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,Z7007,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3677,(R Z7185 u116 116),(R u36 Z159 36)⟩,⟨Z986,Z4805,Z986,Z986⟩,⟨Z1892,Z5486,Z1892,Z1892⟩,⟨(R Z2801 u86 86),Z6631,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z376,(R Z3996 u90 90),(R Z7307 u88 88),Z376⟩,⟨(R u22 Z1183 22),(R Z4935 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5725,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3005,(R Z6794 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z586,Z4210,(R Z7537 u88 88),Z586⟩,⟨Z1389,(R Z5056 u76 76),Z1389,Z1389⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6003,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u94 Z3212 94),Z6913,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4612 u102 102),Z7758,(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5232 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6238 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,Z7040,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7082 u88 88),(R u65 Z27 65)⟩,⟨Z906,Z4708,Z7838,Z906⟩,⟨Z1737,(R Z5280 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2572 113),(R Z6375 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7213 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1025 22),(R Z4850 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1935,(R Z5539 u90 90),Z1935,Z1935⟩,⟨Z2872,Z6724,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z426 1),Z4046,Z7430,(R u1 Z426 1)⟩,⟨Z1207,(R (R Z4977 u76 76) u90 90),Z1207,Z1207⟩,⟨Z2141,(R Z5800 u102 102),Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z6827,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4362,Z7568,(R Z694 u30 30)⟩,⟨Z1410,(R Z5113 u90 90),Z1410,Z1410⟩,⟨(R Z2345 u111 111),(R Z6091 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3256 127),(R Z6951 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R Z7104 u116 116),(R u65 Z62 65)⟩,⟨Z948,(R Z4748 u76 76),Z948,Z948⟩,⟨(R Z1812 u100 100),Z5305,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2656,Z6446,Z2656,Z2656⟩⟩,⟨⟨(R Z294 u86 86),Z3849,Z7237,(R Z294 u86 86)⟩,⟨(R u22 Z1082 22),Z4887,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2002,(R Z5579 u90 90),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6749,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z475,(R Z4095 u76 76),(R Z7486 u116 116),Z475⟩,⟨Z1296,(R Z5010 u76 76),Z1296,Z1296⟩,⟨Z2167,Z5835,Z2167,Z2167⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6871 u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4412 u90 90),Z7645,(R u94 Z716 94)⟩,⟨(R Z1468 u30 30),(R Z5164 u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u112 Z2375 112),Z6142,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3324,(R Z6979 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z7157,(R u65 Z117 65)⟩,⟨Z974,Z4776,Z974,Z974⟩,⟨(R u36 Z1830 36),(R Z5455 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,(R Z7275 u116 116),(R u79 Z335 79)⟩,⟨Z1153,(R Z4919 u76 76),Z1153,Z1153⟩,⟨Z2034,Z5656,Z2034,Z2034⟩,⟨Z2983,(R Z6776 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z531 15),(R Z4154 u102 102),(R Z7511 u88 88),(R u15 Z531 15)⟩,⟨Z1366,(R Z5039 u76 76),Z1366,Z1366⟩,⟨Z2189,Z5963,Z2189,Z2189⟩,⟨Z3188,Z6899,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z747 79),Z4536,Z7687,(R u79 Z747 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5217,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6199,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3433,(R Z7013 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z173,Z3686,Z7190,Z173⟩,⟨Z990,Z4811,Z990,Z990⟩,⟨Z1911,Z5492,Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6662 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z380,Z4006,(R (R Z7317 u88 88) u116 116),Z380⟩,⟨Z1187,(R Z4954 u76 76),Z1187,Z1187⟩,⟨Z2108,Z5733,Z2108,Z2108⟩,⟨(R Z3014 u90 90),(R Z6799 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),Z4242,(R Z7544 u88 88),(R u15 Z630 15)⟩,⟨Z1394,Z5066,Z1394,Z1394⟩,⟨(R u44 Z2258 44),(R Z6019 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u94 Z3222 94),(R Z6918 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z792 79),Z4622,(R Z7766 u116 116),(R u79 Z792 79)⟩,⟨(R Z1628 u30 30),(R Z5238 u102 102),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2536 113),(R Z6282 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z7046,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3543,(R Z7087 u88 88),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4732,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5285,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2576 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7218,(R u65 Z239 65)⟩,⟨Z1049,Z4856,Z1049,Z1049⟩,⟨Z1939,(R (R Z5556 u90 90) u102 102),Z1939,Z1939⟩,⟨Z2881,Z6730,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z441 65),(R Z4056 u76 76),Z7444,(R u65 Z441 65)⟩,⟨Z1259,(R Z4984 u76 76),Z1259,Z1259⟩,⟨Z2145,(R Z5805 u102 102),Z2145,Z2145⟩,⟨Z3071,Z6841,Z3071,Z3071⟩⟩,⟨⟨Z702,(R Z4374 u90 90),Z7595,Z702⟩,⟨Z1414,Z5125,Z1414,Z1414⟩,⟨Z2354,Z6102,Z2354,Z2354⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z6956 u88 88) u116 116),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z7116,(R u65 Z66 65)⟩,⟨Z952,Z4753,Z952,Z952⟩,⟨Z1817,Z5312,Z1817,Z1817⟩,⟨(R u36 Z2667 36),Z6534,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3860,Z7251,(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1089 22),Z4896,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2010,Z5591,Z2010,Z2010⟩,⟨(R u113 Z2946 113),Z6754,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,(R Z4104 u76 76),(R Z7492 u88 88),Z484⟩,⟨Z1303,(R (R Z5023 u76 76) u102 102),Z1303,Z1303⟩,⟨Z2171,Z5850,Z2171,Z2171⟩,⟨(R u63 Z3140 63),(R Z6881 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4444,Z7650,(R u15 Z727 15)⟩,⟨(R u94 Z1478 94),Z5175,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2381,Z6155,Z2381,Z2381⟩,⟨Z3328,Z6993,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7169,(R u65 Z128 65)⟩,⟨Z978,Z4781,Z978,Z978⟩,⟨(R u36 Z1834 36),Z5461,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u22 Z2762 22),Z6587,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z349,(R Z3974 u76 76),(R Z7280 u116 116),Z349⟩,⟨Z1168,(R Z4924 u76 76),Z1168,Z1168⟩,⟨(R u36 Z2042 36),Z5688,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2989,Z6781,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),Z4172,(R Z7525 u88 88),(R u79 Z556 79)⟩,⟨Z1375,(R Z5044 u76 76),Z1375,Z1375⟩,⟨Z2235,(R Z5974 u88 88),Z2235,Z2235⟩,⟨(R Z3200 u30 30),(R Z6903 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z754 79),Z4552,Z7741,(R u79 Z754 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5222 u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2524 49),Z6210,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7025,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3703,Z7196,(R Z190 u100 100)⟩,⟨Z996,(R (R Z4817 u90 90) u102 102),Z996,Z996⟩,⟨(R Z1920 u102 102),Z5506,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6703 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z392,Z4018,(R Z7395 u116 116),Z392⟩,⟨Z1191,(R Z4959 u76 76),Z1191,Z1191⟩,⟨Z2115,Z5741,Z2115,Z2115⟩,⟨Z3018,(R Z6804 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),Z4252,(R (R Z7549 u88 88) u116 116),(R u79 Z647 79)⟩,⟨Z1398,Z5071,Z1398,Z1398⟩,⟨Z2316,Z6038,Z2316,Z2316⟩,⟨(R u63 Z3233 63),Z6933,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4640,(R Z7779 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u94 Z1644 94),Z5245,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2540 113),Z6298,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3501,Z7051,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7068 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4668,Z7796,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5261,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z6342,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R Z7203 u88 88),(R u1 Z195 1)⟩,⟨(R Z1017 u88 88),Z4827,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1928,(R Z5514 u90 90),Z1928,Z1928⟩,⟨(R u127 Z2846 127),Z6714,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4028,(R Z7404 u88 88),(R Z402 u88 88)⟩,⟨(R u22 Z1196 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2134,(R Z5790 u102 102),Z2134,Z2134⟩,⟨(R u63 Z3037 63),Z6816,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4328,(R Z7556 u88 88),(R u79 Z660 79)⟩,⟨Z1403,Z5095,Z1403,Z1403⟩,⟨Z2328,Z6050,Z2328,Z2328⟩,⟨(R u63 Z3239 63),(R Z6943 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R Z7093 u88 88),(R u1 Z38 1)⟩,⟨Z927,(R Z4738 u76 76),Z927,Z927⟩,⟨(R u36 Z1771 36),Z5295,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2598 49),(R Z6399 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3829,Z7225,(R u22 Z259 22)⟩,⟨(R Z1071 u86 86),(R Z4873 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,(R Z5564 u90 90),Z1944,Z1944⟩,⟨Z2888,Z6736,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z452 65),(R Z4078 u76 76),(R Z7458 u116 116),(R u65 Z452 65)⟩,⟨(R Z1283 u90 90),(R Z4999 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2150 44),(R Z5816 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3091 44),Z6849,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4390 u90 90),Z7622,(R u94 Z707 94)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5146,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2365,(R Z6115 u88 88),Z2365,Z2365⟩,⟨(R u63 Z3271 63),Z6969,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7136,(R u65 Z71 65)⟩,⟨Z966,Z4765,Z966,Z966⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5429 u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2719 49),Z6546,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7258,(R u15 Z309 15)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z4906 u76 76),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R Z2025 u111 111),(R Z5618 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2956 113),(R Z6761 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4122,(R Z7502 u88 88),(R Z507 u76 76)⟩,⟨(R Z1311 u30 30),(R Z5029 u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2182,Z5862,Z2182,Z2182⟩,⟨(R u127 Z3162 127),Z6886,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4468,Z7663,(R u15 Z735 15)⟩,⟨(R u94 Z1483 94),Z5190,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2399 u102 102),Z6170,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3395,Z7000,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3668,(R Z7174 u88 88),(R u36 Z150 36)⟩,⟨Z983,Z4801,Z983,Z983⟩,⟨Z1871,(R Z5478 u102 102),Z1871,Z1871⟩,⟨Z2781,Z6615,Z2781,Z2781⟩⟩,⟨⟨Z369,Z3990,(R Z7290 u116 116),Z369⟩,⟨(R Z1179 u88 88),(R Z4931 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 Z2065 112),(R Z5720 u102 102),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2997,Z6791,Z2997,Z2997⟩⟩,⟨⟨(R u44 Z580 44),(R Z4200 u90 90),(R Z7532 u88 88),(R u44 Z580 44)⟩,⟨Z1383,(R Z5050 u76 76),Z1383,Z1383⟩,⟨(R Z2241 u111 111),Z5994,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3209,Z6909,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),(R Z4600 u102 102),Z7752,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5228 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6223 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7036,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z7076,(R u65 Z24 65)⟩,⟨Z879,Z4692,(R Z7815 u116 116),Z879⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6362 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3746,(R Z7208 u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4842,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1932,(R Z5530 u90 90),Z1932,Z1932⟩,⟨(R u127 Z2852 127),Z6721,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z4040,Z7421,Z406⟩,⟨Z1200,(R (R Z4973 u76 76) u90 90),Z1200,Z1200⟩,⟨(R u44 Z2138 44),(R Z5796 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3051 127),Z6822,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z4348,(R (R Z7564 u88 88) u116 116),Z689⟩,⟨Z1407,(R (R Z5106 u90 90) u102 102),Z1407,Z1407⟩,⟨(R Z2342 u111 111),Z6066,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3247 63),(R Z6947 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7098,(R u1 Z43 1)⟩,⟨Z937,(R Z4743 u76 76),Z937,Z937⟩,⟨Z1784,Z5301,Z1784,Z1784⟩,⟨(R u113 Z2634 113),Z6423,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3842,Z7234,(R u22 Z267 22)⟩,⟨(R u22 Z1077 22),Z4880,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1978,(R Z5570 u90 90),Z1978,Z1978⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z6746,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z471,(R Z4090 u76 76),Z7472,Z471⟩,⟨Z1290,(R Z5005 u76 76),Z1290,Z1290⟩,⟨Z2154,Z5821,Z2154,Z2154⟩,⟨(R (R Z3119 u116 116) u128 128),Z6861,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z712,(R Z4400 u90 90),Z7632,Z712⟩,⟨(R Z1445 u76 76),(R Z5160 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2369 u48 48),Z6131,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3320,Z6974,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7150,(R u1 Z104 1)⟩,⟨Z971,Z4772,Z971,Z971⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5447,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2733 113),(R Z6558 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3877,Z7268,(R u79 Z328 79)⟩,⟨Z1130,(R (R Z4912 u76 76) u102 102),Z1130,Z1130⟩,⟨Z2030,Z5635,Z2030,Z2030⟩,⟨Z2977,(R Z6765 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4136 u90 90),(R Z7508 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1362,(R Z5035 u76 76),Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z5958,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3175,Z6895,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),Z4522,Z7677,(R u79 Z743 79)⟩,⟨(R u94 Z1530 94),(R Z5213 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u112 Z2495 112),Z6194,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3417,Z7008,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3679,Z7186,(R u36 Z160 36)⟩,⟨Z987,Z4806,Z987,Z987⟩,⟨Z1893,Z5488,Z1893,Z1893⟩,⟨(R (R Z2802 u86 86) u102 102),Z6639,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z377,Z3998,(R Z7308 u88 88),Z377⟩,⟨(R u22 Z1184 22),(R Z4936 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2083,Z5726,Z2083,Z2083⟩,⟨Z3008,(R Z6796 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z618,Z4212,(R Z7538 u88 88),Z618⟩,⟨Z1390,Z5058,Z1390,Z1390⟩,⟨(R u44 Z2252 44),Z6007,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u94 Z3213 94),(R Z6914 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4616 u102 102),(R Z7763 u116 116),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5233 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6242,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7041,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R Z7083 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4722,Z7842,(R (R Z911 u86 86) u90 90)⟩,⟨Z1758,(R Z5282 u102 102),Z1758,Z1758⟩,⟨(R u113 Z2573 113),(R Z6378 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R Z7214 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1031 22),Z4851,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1936,(R Z5540 u90 90),Z1936,Z1936⟩,⟨Z2875,Z6727,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R Z7431 u116 116),(R u65 Z434 65)⟩,⟨Z1235,(R (R Z4978 u76 76) u90 90),Z1235,Z1235⟩,⟨Z2142,(R Z5801 u102 102),Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z6828,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4364,Z7569,(R Z695 u30 30)⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R Z2347 u111 111),Z6093,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3257 127),(R Z6952 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,Z7105,(R u65 Z63 65)⟩,⟨Z949,(R Z4749 u76 76),Z949,Z949⟩,⟨(R Z1813 u100 100),Z5306,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),Z6466,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3854,Z7248,(R Z295 u102 102)⟩,⟨(R u22 Z1083 22),Z4888,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2004,(R Z5584 u90 90),Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R Z6750 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,(R Z4096 u76 76),Z7488,Z478⟩,⟨Z1297,(R Z5011 u76 76),Z1297,Z1297⟩,⟨Z2168,Z5840,Z2168,Z2168⟩,⟨Z3124,Z6873,Z3124,Z3124⟩⟩,⟨⟨(R u94 Z717 94),(R Z4418 u90 90),Z7646,(R u94 Z717 94)⟩,⟨(R Z1469 u30 30),Z5165,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2377 112),Z6146,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7159,(R u65 Z118 65)⟩,⟨Z975,Z4777,Z975,Z975⟩,⟨(R u36 Z1831 36),Z5456,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2744 113),Z6566,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,Z7276,(R u79 Z340 79)⟩,⟨Z1154,(R Z4920 u76 76),Z1154,Z1154⟩,⟨(R u36 Z2036 36),(R Z5673 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2984,Z6777,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z550 79),Z4158,(R Z7522 u88 88),(R u79 Z550 79)⟩,⟨Z1369,(R Z5040 u76 76),Z1369,Z1369⟩,⟨(R u44 Z2191 44),Z5966,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3194,Z6900,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),Z4542,Z7734,(R u79 Z748 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5219,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),Z6202,(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩,⟨Z3434,Z7014,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z179,Z3688,Z7192,Z179⟩,⟨Z991,Z4812,Z991,Z991⟩,⟨Z1917,Z5493,Z1917,Z1917⟩,⟨Z2806,(R Z6663 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z383,Z4008,(R Z7319 u88 88),Z383⟩,⟨Z1188,(R Z4955 u76 76),Z1188,Z1188⟩,⟨Z2110,Z5735,Z2110,Z2110⟩,⟨(R Z3015 u90 90),(R Z6800 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4244,(R Z7545 u88 88),(R u15 Z634 15)⟩,⟨Z1395,Z5067,Z1395,Z1395⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6023,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u94 Z3223 94),(R Z6929 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4624,Z7768,(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1629 u30 30),Z5240,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2537 113),Z6286,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z7047,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R Z7088 u88 88),(R u65 Z32 65)⟩,⟨Z917,(R Z4733 u76 76),Z917,Z917⟩,⟨(R Z1762 u100 100),Z5287,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2577 113),(R Z6393 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z244,Z3823,Z7219,Z244⟩,⟨Z1063,Z4857,Z1063,Z1063⟩,⟨Z1940,(R (R Z5557 u90 90) u102 102),Z1940,Z1940⟩,⟨Z2882,Z6731,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z446 65),(R Z4062 u76 76),Z7446,(R u65 Z446 65)⟩,⟨Z1260,(R Z4988 u76 76),Z1260,Z1260⟩,⟨Z2146,(R Z5808 u102 102),Z2146,Z2146⟩,⟨(R u44 Z3083 44),Z6842,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4378 u90 90),Z7596,(R u94 Z703 94)⟩,⟨Z1425,(R Z5129 u102 102),Z1425,Z1425⟩,⟨Z2355,Z6103,Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R Z6957 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,Z7117,(R u65 Z67 65)⟩,⟨Z960,(R Z4754 u90 90),Z960,Z960⟩,⟨(R u36 Z1819 36),(R Z5418 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2700,Z6535,Z2700,Z2700⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3861,Z7253,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1092 22),Z4901,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2013,(R Z5599 u102 102),Z2013,Z2013⟩,⟨(R u113 Z2947 113),Z6755,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z485,(R Z4110 u76 76),(R Z7494 u88 88),Z485⟩,⟨Z1304,(R (R Z5024 u76 76) u102 102),Z1304,Z1304⟩,⟨Z2172,Z5851,Z2172,Z2172⟩,⟨(R u127 Z3151 127),(R Z6882 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4448,Z7651,(R u15 Z728 15)⟩,⟨(R u94 Z1479 94),Z5176,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2384,(R Z6158 u116 116),Z2384,Z2384⟩,⟨Z3352,Z6994,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R Z7170 u116 116),(R u65 Z129 65)⟩,⟨Z979,Z4782,Z979,Z979⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5462,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2767,(R Z6590 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z353,(R Z3976 u76 76),Z7281,Z353⟩,⟨Z1171,(R Z4926 u76 76),Z1171,Z1171⟩,⟨(R u36 Z2043 36),Z5691,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2990,Z6783,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),Z4184,(R Z7527 u88 88),(R u79 Z557 79)⟩,⟨Z1376,(R Z5045 u76 76),Z1376,Z1376⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5975 u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3201 u30 30),Z6904,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4590 u102 102),Z7744,(R (R u79 Z757 79) u111 111)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5223 u90 90),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2525 113),Z6211,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,Z7026,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3704,(R Z7199 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨Z998,(R Z4819 u90 90),Z998,Z998⟩,⟨(R Z1922 u102 102),Z5507,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6706 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z394,Z4020,Z7397,Z394⟩,⟨Z1192,(R Z4960 u76 76),Z1192,Z1192⟩,⟨Z2121,Z5745,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z6805 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4314 u90 90),(R Z7550 u88 88),(R u79 Z648 79)⟩,⟨Z1399,Z5072,Z1399,Z1399⟩,⟨Z2317,Z6042,Z2317,Z2317⟩,⟨(R u63 Z3234 63),Z6934,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4644,Z7780,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5249 u102 102),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2541,Z6302,Z2541,Z2541⟩,⟨Z3506,Z7052,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z7069,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4672,Z7801,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5262,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6346,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3741,(R Z7205 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4831,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1929,(R Z5518 u90 90),Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z6716,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4030,(R (R Z7408 u88 88) u116 116),(R Z403 u88 88)⟩,⟨(R u22 Z1197 22),(R (R Z4968 u76 76) u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2135,(R Z5791 u102 102),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6817,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,(R Z4334 u102 102),(R (R Z7561 u88 88) u116 116),Z669⟩,⟨Z1404,Z5099,Z1404,Z1404⟩,⟨Z2329,Z6054,Z2329,Z2329⟩,⟨(R u63 Z3241 63),Z6944,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z7094 u88 88),(R u1 Z40 1)⟩,⟨Z934,(R Z4739 u76 76),Z934,Z934⟩,⟨(R u36 Z1772 36),Z5296,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2610 49),Z6402,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3830,Z7228,(R u22 Z261 22)⟩,⟨(R Z1072 u86 86),(R Z4874 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1948,(R Z5566 u90 90),Z1948,Z1948⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6738,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z455,(R Z4080 u76 76),Z7459,Z455⟩,⟨(R Z1285 u90 90),(R Z5000 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2151 44),Z5817,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3093,(R Z6853 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z708,(R Z4392 u90 90),Z7628,Z708⟩,⟨(R Z1442 u90 90),(R Z5157 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2366,Z6118,Z2366,Z2366⟩,⟨(R u63 Z3273 63),Z6970,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z7143,Z87⟩,⟨Z967,Z4766,Z967,Z967⟩,⟨(R u36 Z1824 36),Z5436,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2727 113),Z6547,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,(R Z7262 u116 116),(R u15 Z315 15)⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z4907 u76 76) u90 90),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R Z2027 u111 111),(R Z5620 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2958 113),Z6762,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4124,(R Z7503 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1314 u30 30),(R Z5030 u76 76),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2183 u108 108),Z5866,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6887 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4472,Z7665,(R u15 Z739 15)⟩,⟨Z1490,Z5192,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6174,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z7001,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3672,Z7175,(R u36 Z156 36)⟩,⟨Z984,Z4802,Z984,Z984⟩,⟨Z1873,(R Z5479 u102 102),Z1873,Z1873⟩,⟨Z2790,(R Z6619 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z372,Z3992,(R Z7291 u116 116),Z372⟩,⟨(R Z1180 u88 88),(R Z4932 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2066,(R Z5722 u102 102),Z2066,Z2066⟩,⟨Z3002,Z6792,Z3002,Z3002⟩⟩,⟨⟨(R u44 Z581 44),Z4204,(R Z7535 u88 88),(R u44 Z581 44)⟩,⟨Z1387,(R Z5054 u76 76),Z1387,Z1387⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5995,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u94 Z3210 94),Z6910,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4602 u102 102),Z7755,(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5229 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6227,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,Z7038,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,Z7080,(R u65 Z25 65)⟩,⟨(R u22 Z882 22),Z4700,Z7817,(R u22 Z882 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5267,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6363 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3747,(R Z7211 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4846,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1933,(R (R Z5533 u90 90) u102 102),Z1933,Z1933⟩,⟨Z2855,Z6722,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z4042,Z7424,(R u1 Z414 1)⟩,⟨Z1201,(R (R Z4974 u76 76) u90 90),Z1201,Z1201⟩,⟨(R u44 Z2139 44),(R Z5797 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3056 127),Z6825,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4358,(R (R Z7565 u88 88) u116 116),(R Z692 u30 30)⟩,⟨Z1408,(R Z5108 u90 90),Z1408,Z1408⟩,⟨(R Z2343 u111 111),Z6078,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3253 127),(R Z6949 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,Z7100,(R u1 Z44 1)⟩,⟨Z940,(R Z4744 u76 76),Z940,Z940⟩,⟨Z1791,Z5302,Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R Z6438 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3847,(R Z7235 u116 116),Z275⟩,⟨(R u22 Z1079 22),Z4881,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1999,(R Z5571 u90 90),Z1999,Z1999⟩,⟨Z2912,Z6747,Z2912,Z2912⟩⟩,⟨⟨Z472,(R Z4092 u76 76),Z7478,Z472⟩,⟨Z1291,(R Z5006 u76 76),Z1291,Z1291⟩,⟨Z2155,Z5822,Z2155,Z2155⟩,⟨(R (R Z3120 u108 108) u128 128),Z6862,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4404 u90 90),Z7643,(R u94 Z714 94)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5162 u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2370 u48 48),Z6135,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3321,Z6975,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R Z7155 u116 116),(R u65 Z115 65)⟩,⟨Z972,Z4773,Z972,Z972⟩,⟨(R u36 Z1828 36),Z5451,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2738 113),(R Z6559 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,(R Z7269 u116 116),(R u79 Z331 79)⟩,⟨Z1150,(R Z4914 u76 76),Z1150,Z1150⟩,⟨(R u36 Z2031 36),Z5636,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2978,Z6766,Z2978,Z2978⟩⟩,⟨⟨Z512,Z4140,(R (R Z7509 u88 88) u116 116),Z512⟩,⟨Z1363,(R Z5036 u76 76),Z1363,Z1363⟩,⟨Z2187,Z5959,Z2187,Z2187⟩,⟨Z3177,Z6897,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4524,Z7683,(R u79 Z744 79)⟩,⟨(R u94 Z1536 94),Z5214,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z6195,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩,⟨Z3418,Z7009,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3680,(R Z7188 u88 88),(R u36 Z161 36)⟩,⟨Z988,Z4808,Z988,Z988⟩,⟨Z1894,Z5489,Z1894,Z1894⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6643 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z378,Z4000,(R Z7310 u88 88),Z378⟩,⟨(R u22 Z1185 22),(R (R Z4952 u76 76) u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2104,Z5729,Z2104,Z2104⟩,⟨Z3012,(R Z6797 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z621 15),Z4222,(R Z7542 u88 88),(R u15 Z621 15)⟩,⟨Z1392,(R Z5059 u90 90),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6015,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3220,Z6915,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z787 79),(R Z4618 u102 102),Z7764,(R u79 Z787 79)⟩,⟨Z1606,(R Z5234 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6246,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z7043,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3539,(R Z7085 u88 88),(R u65 Z29 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4724,(R Z7849 u116 116),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5283 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2574 113),(R Z6379 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,Z7215,(R u65 Z237 65)⟩,⟨(R u22 Z1032 22),Z4852,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1937,(R (R Z5552 u90 90) u102 102),Z1937,Z1937⟩,⟨Z2878,(R Z6728 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z437 65),(R Z4052 u76 76),Z7432,(R u65 Z437 65)⟩,⟨Z1236,(R Z4980 u76 76),Z1236,Z1236⟩,⟨Z2143,(R Z5802 u102 102),Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z6839,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4366,Z7572,(R Z696 u30 30)⟩,⟨Z1412,(R Z5118 u102 102),Z1412,Z1412⟩,⟨Z2348,Z6095,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z6953 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,Z7108,(R u65 Z64 65)⟩,⟨Z950,(R Z4750 u76 76),Z950,Z950⟩,⟨(R Z1814 u100 100),Z5310,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z6470,Z2665,Z2665⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3858,Z7249,(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1086 22),Z4889,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2006,(R Z5585 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2940 113),Z6751,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z481,(R Z4098 u76 76),(R Z7489 u88 88),Z481⟩,⟨Z1298,(R (R Z5021 u76 76) u102 102),Z1298,Z1298⟩,⟨Z2169,Z5841,Z2169,Z2169⟩,⟨(R u63 Z3127 63),Z6879,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z719,(R Z4420 u90 90),Z7648,Z719⟩,⟨(R Z1470 u30 30),Z5166,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2378 112),Z6147,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,Z6981,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7162,(R u65 Z126 65)⟩,⟨Z976,Z4778,Z976,Z976⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5457,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2745 113),Z6571,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7277,(R u79 Z343 79)⟩,⟨Z1155,(R Z4922 u76 76),Z1155,Z1155⟩,⟨(R u36 Z2037 36),(R Z5677 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2986,(R Z6779 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4164,(R Z7523 u88 88),(R u79 Z551 79)⟩,⟨Z1370,(R Z5041 u76 76),Z1370,Z1370⟩,⟨Z2229,Z5970,Z2229,Z2229⟩,⟨Z3198,Z6901,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z749 79),Z4544,(R Z7738 u116 116),(R u79 Z749 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5220,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2511 49),Z6203,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,Z7015,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3697,Z7193,(R Z188 u76 76)⟩,⟨Z992,(R Z4813 u90 90),Z992,Z992⟩,⟨(R Z1918 u102 102),Z5497,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6691 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z386,(R Z4014 u102 102),(R Z7340 u116 116),Z386⟩,⟨Z1189,(R (R Z4957 u76 76) u102 102),Z1189,Z1189⟩,⟨Z2112,Z5736,Z2112,Z2112⟩,⟨(R Z3016 u90 90),(R Z6802 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4248,(R Z7546 u88 88),(R u79 Z645 79)⟩,⟨Z1396,Z5068,Z1396,Z1396⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨(R Z3224 u128 128),Z6930,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4628,(R Z7773 u116 116),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1630 u30 30),Z5242,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2538 113),Z6290,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3547,(R Z7089 u88 88),(R u65 Z34 65)⟩,⟨Z922,(R Z4734 u76 76),Z922,Z922⟩,⟨(R Z1763 u102 102),Z5289,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2593 u116 116),(R Z6394 u88 88),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z247,Z3826,Z7220,Z247⟩,⟨Z1064,Z4858,Z1064,Z1064⟩,⟨Z1941,(R (R Z5558 u90 90) u102 102),Z1941,Z1941⟩,⟨Z2883,Z6733,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),(R Z4064 u76 76),(R Z7450 u116 116),(R u65 Z447 65)⟩,⟨Z1273,(R Z4989 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2147 44),(R Z5809 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3085 44),(R Z6845 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z704,(R Z4380 u90 90),Z7603,Z704⟩,⟨Z1427,(R Z5139 u102 102),Z1427,Z1427⟩,⟨Z2356,Z6106,Z2356,Z2356⟩,⟨(R u63 Z3266 63),(R Z6958 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z7131,(R u65 Z68 65)⟩,⟨Z961,Z4757,Z961,Z961⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5420 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2701 49),Z6538,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z300,Z3862,(R Z7254 u116 116),Z300⟩,⟨(R u22 Z1095 22),Z4902,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2015,Z5601,Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z6756,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,(R Z4112 u76 76),(R (R Z7498 u88 88) u116 116),Z492⟩,⟨Z1308,(R (R Z5026 u76 76) u102 102),Z1308,Z1308⟩,⟨Z2179,Z5852,Z2179,Z2179⟩,⟨(R u127 Z3152 127),Z6883,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4452,Z7653,(R u15 Z730 15)⟩,⟨(R u94 Z1480 94),Z5178,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u112 Z2386 112),(R Z6159 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,Z6997,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7171 u116 116),(R u65 Z130 65)⟩,⟨Z980,Z4783,Z980,Z980⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5463,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u22 Z2768 22),(R Z6591 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z356,Z3978,Z7282,Z356⟩,⟨Z1174,(R (R Z4928 u76 76) u102 102),Z1174,Z1174⟩,⟨Z2046,Z5705,Z2046,Z2046⟩,⟨Z2991,Z6784,Z2991,Z2991⟩⟩,⟨⟨(R Z562 u76 76),Z4188,(R (R Z7528 u88 88) u116 116),(R Z562 u76 76)⟩,⟨Z1377,(R Z5046 u76 76),Z1377,Z1377⟩,⟨(R (R Z2237 u108 108) u111 111),Z5982,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z3202 u30 30),Z6905,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z758,(R Z4593 u102 102),Z7746,Z758⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5224 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6218,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,Z7032,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3706,Z7200,(R (R Z192 u76 76) u100 100)⟩,⟨Z999,(R Z4823 u90 90),Z999,Z999⟩,⟨Z1923,Z5508,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6707 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z397,Z4022,(R Z7399 u88 88),Z397⟩,⟨(R u22 Z1193 22),(R Z4963 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2130,Z5750,Z2130,Z2130⟩,⟨(R u63 Z3025 63),Z6808,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4318,(R Z7551 u88 88),(R u79 Z656 79)⟩,⟨Z1400,(R Z5088 u90 90),Z1400,Z1400⟩,⟨Z2319,(R Z6045 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3235 63),Z6936,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4652,Z7785,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,Z5255,Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z6310,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3508,(R Z7054 u88 88),Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36590 ok36590)
