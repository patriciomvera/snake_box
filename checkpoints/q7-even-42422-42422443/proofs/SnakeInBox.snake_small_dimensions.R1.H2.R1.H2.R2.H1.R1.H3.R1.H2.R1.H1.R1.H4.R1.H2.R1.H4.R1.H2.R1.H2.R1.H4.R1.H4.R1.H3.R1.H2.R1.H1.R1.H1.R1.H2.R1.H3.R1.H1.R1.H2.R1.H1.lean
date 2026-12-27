import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 129754989428796) (lf 57349)) (node (lf 86441664369572614215221262) (lf 138549404860460) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150198940) (lf 7822347314543632957468) (lf 138551150198940) (lf 138551150198940)) (node (lf 1597603) (lf 990868890211549196) (lf 1597603) (lf 1597603))) (node (node (lf 9731907719) (lf 3440943) (lf 107759119401008) (lf 9731907719)) (node (lf 101166412513416) (lf 9663873040) (lf 101166412513416) (lf 101166412513416)) (node (lf 12175328519692063694914) (lf 102258474123308) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 138554573168874) (lf 860288695843356722) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 82209907429028706310520840) (lf 3277145) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 91880723694654925561987088) (lf 8855301925681393827856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8043744303020015894674) (lf 9298239972726016966702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 107761535320076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 1116999919636250640) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 12885426200) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 9150539929242110165056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492541) (lf 9002956945263654748180) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597575) (lf 3227913) (lf 13959495760) (lf 1597575)) (node (lf 2214797329) (lf 1080971125167358006) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268019740704) (lf 7084333443002902364200) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274535) (lf 945837291984273428) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3309881) (lf 936852083566051388) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 756683905725431824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 12885426220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 107759119622212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3228009) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286643) (lf 9150666003643397701648) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852499029) (lf 1116998268757737524) (lf 7852499029) (lf 7852499029)) (node (lf 7986667575) (lf 76972793659404) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 138551552344088) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 1135023662652096536) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 131955757547606) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 134151559610406) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 882796790993518630) (lf 13221568645)) (node (lf 30239724216359) (lf 14227767331) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044840) (lf 13289119814) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 86321394720901) (lf 3293509) (lf 9003074078436385194076) (lf 86321394720901)) (node (lf 25841409253391) (lf 954842291477250064) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 963883575726948396) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990160) (lf 115455701016658) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 29139004497941) (lf 3195253) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 1080956277062172696) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 9150449851752004452406) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 9932963860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127537679366701088780) (lf 92369915838504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 1116978477548273692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 9150566958536455831630) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 12616958000) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 882806686598234160) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 981901280086278228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430101703) (lf 138549740404776) (lf 14430101703) (lf 14430101703)) (node (lf 15772246187) (lf 882798991828877354) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3440975) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622121) (lf 9297942718657935556624) (lf 35737416622121) (lf 35737416622121)) (node (lf 50033618231379) (lf 1135002771930906670) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 129751499767816) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747780) (lf 3383707) (lf 116558702747780) (lf 116558702747780)) (node (lf 1515577) (lf 11677319192) (lf 1515577) (lf 1515577)) (node (lf 135254360342726) (lf 138550948364346) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389615707) (lf 81370840170516) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 1134999476013858856) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 102265050841116) (lf 68723839311925) (lf 68723839311925)) (node (lf 876579) (lf 891787499385962504) (lf 876579) (lf 876579)) (node (lf 2056383) (lf 129754318340146) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 548869) (lf 17248952513) (lf 115461874925636) (lf 548869)) (node (lf 1564833) (lf 107214597963828) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 9150666010240467468316) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 9932890132) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520453) (lf 3211569) (lf 990907372917112880) (lf 11342520453)) (node (lf 32438747504683) (lf 1134986279256260624) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 131948911951916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 891817741928415288) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3539291) (lf 79724190736521) (lf 79724190736521)) (node (lf 30240126951443) (lf 116557896908816) (lf 30240126951443) (lf 30240126951443)) (node (lf 1744981) (lf 954863182198259764) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 115458116829196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825410057) (lf 13086588952) (lf 3825410057) (lf 3825410057)) (node (lf 66524279021593) (lf 1116998268757737496) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003542139083) (lf 116562057658446) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 9003074038853966594068) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 3178765) (lf 14093713490) (lf 1335443)) (node (lf 12953329821) (lf 864793393975787578) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151800) (lf 8855220874082240544808) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 11140587558) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3350935) (lf 1062952873401057340) (lf 13624369291)) (node (lf 33538124898317) (lf 7822176171160722800656) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967755) (lf 981890277923356716) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 945864779774967878) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299827) (lf 85765396856856) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852433429) (lf 14362001460) (lf 7852433429) (lf 7852433429)) (node (lf 16712130743) (lf 91269397528596) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 107212853116956) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 756690502258327580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846287667228) (lf 136354072559706) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224653533) (lf 103365502009386) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 882786900221427845) (lf 3424537) (lf 9002893904764476096550) (lf 882786900221427845)) (node (lf 88859811120682653817520134) (lf 14362894422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565910645915652) (lf 7600923341861002149928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 13960208464) (lf 8255283307) (lf 8255283307))) (node (node (lf 85771571798154) (lf 3227975) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971431) (lf 1116971880478507024) (lf 131403384971431) (lf 131403384971431)) (node (lf 184725470322704) (lf 981901273039798316) (lf 184725470322704) (lf 184725470322704)) (node (lf 1990771) (lf 76974940848136) (lf 1990771) (lf 1990771))) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 100059182366744) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 8855392018564662329398) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 7231871355800711905300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736230924) (lf 878301994170105896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 8855220867485170778140) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832771233) (lf 9298276019115222040654) (lf 14832771233) (lf 14832771233)) (node (lf 1007727) (lf 13959299120) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 101162049536048) (lf 13355901063)) (node (lf 57727649128487) (lf 1117010368419266646) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023109831) (lf 9150666016837537234984) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712109) (lf 1062942977796333610) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11745222791) (lf 3178833) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446959) (lf 954842291477315600) (lf 62126769446959) (lf 62126769446959)) (node (lf 102157552558725185994768402) (lf 105564793733166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306159701) (lf 846751500763267080) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175955) (lf 3506559) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 100059182432280) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108003719927611542) (lf 113262583201856) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255135803) (lf 7453313349478921994260) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730829) (lf 10939170860) (lf 121508719730829) (lf 121508719730829)) (node (lf 33538661785629) (lf 7600923335263932383260) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 74773770788872) (lf 1990885) (lf 1990885)) (node (lf 1153058960071049406) (lf 108863999754296) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 134153572876356) (lf 1106053)) (node (lf 1237135) (lf 1597492) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 864783491727196200) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 860285395295158292) (lf 7852564549) (lf 7852564549))) (node (node (lf 1812045835) (lf 3162419) (lf 134148204068912) (lf 1812045835)) (node (lf 102816082649227) (lf 702640710196887568) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053962173398212802) (lf 954863182198259756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 882808887433527356) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817677) (lf 3318163) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619585683) (lf 136349106503696) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 864793387331960884) (lf 5704933397) (lf 5704933397)) (node (lf 1117027414004498644) (lf 134149814779916) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 1335320) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297257) (lf 14630469656) (lf 136901614297257) (lf 136901614297257)) (node (lf 990912328639266970) (lf 136353267253326) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792889672121417788) (lf 103365233573926) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3293453) (lf 129757136912476) (lf 872488965)) (node (lf 1581217) (lf 12886237248) (lf 1581217) (lf 1581217)) (node (lf 565315) (lf 864783491727261736) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 1564720) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 15944059559947) (lf 3473729) (lf 9002956971651933814852) (lf 15944059559947)) (node (lf 59927477755949) (lf 9297915697060171284496) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405532717255) (lf 13825065004) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129454063665) (lf 990902975072010314) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 1080949679992307736) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 16912449588) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 101165002326036) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 10469269532) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 9297915703657241051164) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 138555109113976) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 114360618450986) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 1062942977795948586) (lf 2617319431)) (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369543813) (lf 9150449844055423057960) (lf 15369543813) (lf 15369543813)) (node (lf 16040960235) (lf 14765514844) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3162443) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664260774) (lf 6862972500923845558288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948559) (lf 1117024657037197356) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371656237060) (lf 3187075) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 116553870049304) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 7600923351756606799930) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315284664) (lf 828743699055116308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 927848736896958504) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 10469408796) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752254009504) (lf 9298276037806919712880) (lf 140752254009504) (lf 140752254009504)) (node (lf 909407) (lf 15838576688) (lf 909407) (lf 909407)))) (node (node (node (lf 13745036271623) (lf 3162411) (lf 936852081955274800) (lf 13745036271623)) (node (lf 57728186064937) (lf 1135043458626453624) (lf 57728186064937) (lf 57728186064937)) (node (lf 14027382921) (lf 864786790262095916) (lf 14027382921) (lf 14027382921)) (node (lf 13429788193594314407980) (lf 105015977410608) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1187857) (lf 3293521) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 100065222246416) (lf 62125695672361) (lf 62125695672361)) (node (lf 120410953392339) (lf 9150449847353957941294) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 666609713886167052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 89619861700624) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 131948911951896) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120868889) (lf 131954281152576) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 7231970434992514236436) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414155484147122316) (lf 105564055535660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 9298023790048298139676) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 765688908842614796) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 129754720993336) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 13556842570) (lf 1597573)) (node (lf 1318945) (lf 138549404860468) (lf 1318945) (lf 1318945)) (node (lf 96716463925156082222497824) (lf 1080956277062205480) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134156258156740) (lf 882786897200971796) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 5033517067) (lf 3359031) (lf 936849884542795832) (lf 5033517067)) (node (lf 837765199679471754) (lf 8855139796094808195088) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 12482723884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233932) (lf 3309923) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1089973376620322978) (lf 9150539902853831098384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 12885426228) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 828739301008605196) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107127819) (lf 117658683621400) (lf 6107127819) (lf 6107127819)) (node (lf 136352328261814) (lf 963883575726948376) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 131955623329876) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 115459861659686) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630618117) (lf 3440913) (lf 134156257230956) (lf 4630618117)) (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 7084369471799921393704) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 12348809272) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887652997286160605194) (lf 3178821) (lf 9003074065242245660740) (lf 9887652997286160605194)) (node (lf 90673421238059478307651596) (lf 837748699420786704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071971074416656526) (lf 16107044908) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107217) (lf 945870277333106768) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 819747494782369816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 1135039055815114804) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147509) (lf 111060607123476) (lf 8121147509) (lf 8121147509))) (node (node (lf 51129237020685) (lf 954870333855924252) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 864776894657429532) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 8043744299713359953998) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345000124) (lf 129753781469226) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 891810587452260400) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 963883580894396494) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664488512300269574) (lf 117659019165736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 15839256684) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723143) (lf 3293515) (lf 5301723143) (lf 5301723143)) (node (lf 26941189365801) (lf 7822203192758487072784) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712273) (lf 837765192095268910) (lf 1712273) (lf 1712273)) (node (lf 16577880275) (lf 101164197019656) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 3473789) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 95661001654296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 113262180548666) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200461496) (lf 909808493555744788) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 103914654638229) (lf 1080956277062393896) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860077) (lf 1134992876326256668) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 9127583752) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 107764085456946) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740061028098481635332) (lf 3326251) (lf 1062952873400696880) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 783705503086870544) (lf 101716168335497) (lf 101716168335497)) (node (lf 13289160840) (lf 1080959575597105196) (lf 13289160840) (lf 13289160840)) (node (lf 139104396091621) (lf 120959097602096) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 3277139) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 105562780467216) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410819158163) (lf 136351119769646) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676543674628493180980) (lf 93467883945996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 10939924496) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542169) (lf 1080963973643681816) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 8855365002464456196160) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 9002893894868871446548) (lf 16846250171) (lf 16846250171))) (node (node (lf 778273) (lf 116561319460908) (lf 778273) (lf 778273)) (node (lf 105565801365660) (lf 119857237147676) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925315) (lf 891789698409218060) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 111063291478076) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 2105593) (lf 134153036005436) (lf 90117)) (node (lf 1319067) (lf 138551552344108) (lf 1319067) (lf 1319067)) (node (lf 138551351550108) (lf 8043708243428550230044) (lf 138551351550108) (lf 138551351550108)) (node (lf 8929278100447367282850) (lf 1062954524816015372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11342520455) (lf 3457327) (lf 1098986069003108400) (lf 11342520455)) (node (lf 101166412513416) (lf 954842291477086224) (lf 101166412513416) (lf 101166412513416)) (node (lf 12175256455500754599946) (lf 105557411659820) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 138554371817700) (lf 882803389875388466) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82209907429036952849072140) (lf 3359067) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 91882494649641645491159056) (lf 9150449830861283524624) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8929188018558074372242) (lf 837769590141796404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 108861046964236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677893641) (lf 107212852920344) (lf 1677893641) (lf 1677893641)) (node (lf 35737953443865) (lf 927847081589604376) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 8855401031261475225664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 9003001981259928535060) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1204363) (lf 3260681) (lf 129756331606096) (lf 1204363)) (node (lf 4362346521) (lf 1116999922186387510) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 95668786282536) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798631) (lf 990873288258060308) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3359035) (lf 8707800054874742849596) (lf 11476787339)) (node (lf 33538393350187) (lf 6715371526736136437776) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364644900102929432590) (lf 927847081589604396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1062957271447494724) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3260777) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 9298239956233342550032) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820693) (lf 1135012667535654964) (lf 6241820693) (lf 6241820693)) (node (lf 16712130803) (lf 1062926485121531916) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 878294296783290396) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487979) (lf 1117024657037197336) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846287716436) (lf 136353804124246) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719085) (lf 11408900138) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 891803990382477350) (lf 10000375941)) (node (lf 30239724199943) (lf 14228414548) (lf 30239724199943) (lf 30239724199943)) (node (lf 1459221260487139394) (lf 7084387486198430908456) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860028456) (lf 13288333382) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 702640716170477700) (lf 3342661) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 963849490866208784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 184725470322766) (lf 981897974504865836) (lf 184725470322766) (lf 184725470322766)) (node (lf 1153054011731837136) (lf 120953259155548) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190542357) (lf 3277173) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 1116985074618007576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206549) (lf 116560447045686) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131065) (lf 129752305074196) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663781805736280084) (lf 107213658357800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 1134992876326191132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 9298140911126400680014) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 13153894448) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 891813885987192880) (lf 11208351879)) (node (lf 1384489) (lf 1117009268907638868) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 8855364989270316662824) (lf 15503843527) (lf 15503843527)) (node (lf 9224444023324234301610) (lf 891806191083634730) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 3457359) (lf 13892722831) (lf 13892722831)) (node (lf 26941189333009) (lf 819734300642934800) (lf 26941189333009) (lf 26941189333009)) (node (lf 47834460741651) (lf 8855256906177794457646) (lf 47834460741651) (lf 47834460741651)) (node (lf 9224480056519836713138) (lf 134149546344456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1080959575597105176) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211594469526) (lf 8043735281518988918842) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389615675) (lf 1062930883168043028) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 1135014319756378152) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221912093) (lf 8855274910680699322396) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 936823495659749384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 134152364916786) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 90119) (lf 2105537) (lf 120959433146436) (lf 90119)) (node (lf 1269911) (lf 102265520603188) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 747678908379611156) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342585993) (lf 3244337) (lf 1098993765584617520) (lf 11342585993)) (node (lf 90067113590792198824411146) (lf 6198808649475800924176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 138546787024940) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 945860937456959544) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059469) (lf 3178845) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225610018867) (lf 117657408552976) (lf 63225610018867) (lf 63225610018867)) (node (lf 6241820755) (lf 963870381587218484) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040563618513108) (lf 120955675049996) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84626873552489231146975240) (lf 13086654488) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94298575369917379513745432) (lf 13825064984) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 121510733373595) (lf 117661569302606) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 93469628776486) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597587) (lf 3195149) (lf 129756465823826) (lf 1597587)) (node (lf 1319069) (lf 12483584058) (lf 1319069) (lf 1319069)) (node (lf 9445602264933595545760) (lf 9150368779262130241576) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 12819152934) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3375425) (lf 9003074060844199149628) (lf 13624500363)) (node (lf 59927477723179) (lf 7895963147455695224848) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858300559) (lf 1080969471201902636) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695729) (lf 990900776048754758) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 819740897712504856) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 14630469684) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 93468420816916) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 7084306414808068325404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 138553095848026) (lf 14832853205) (lf 14832853205)) (node (lf 141304224653501) (lf 107763548586026) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3473689) (lf 9002956955159259398182) (lf 1105927)) (node (lf 100617059377319) (lf 14631067738) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910645915652) (lf 7822284270745919422504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 13959422032) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771370446980) (lf 3260743) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971407) (lf 1134986279256424464) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712335) (lf 1080980466318344236) (lf 1712335) (lf 1712335)) (node (lf 7852679251) (lf 630578717843881992) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371656237074) (lf 3449251) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 105557411594264) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 8855401025763917086774) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554745) (lf 7748380189865518874644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86322065875085) (lf 878304193193394216) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026797) (lf 819740897712701468) (lf 35738222026797) (lf 35738222026797)) (node (lf 17181671632) (lf 8855401042256591503444) (lf 17181671632) (lf 17181671632)) (node (lf 1007711) (lf 14093533232) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 1062950674377408560) (lf 13356032135)) (node (lf 57728185999399) (lf 1135024766928781398) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466157489704943750) (lf 9298239969427482083368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 101159298072624) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706439) (lf 3211601) (lf 13892706439) (lf 13892706439)) (node (lf 62125695688721) (lf 1080943082922737680) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438002440724053245970) (lf 7600923345159537033262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 1062924286098276360) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691175943) (lf 3539327) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558569) (lf 105557411659800) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120885333) (lf 116561118134336) (lf 8120885333) (lf 8120885333)) (node (lf 16980599027) (lf 7748461254658811691028) (lf 16980599027) (lf 16980599027))) (node (node (lf 6936696433977169445004) (lf 13086654508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810925) (lf 7822284264148849655836) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876163) (lf 1062954524547579912) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 114361557975096) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 13288407110) (lf 1138821)) (node (lf 1564823) (lf 116561319460916) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 11274649640) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 801722103908155412) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3375413) (lf 1099008059235991600) (lf 2885787659)) (node (lf 129205167055019) (lf 7084252365015470014480) (lf 129205167055019) (lf 129205167055019)) (node (lf 981897982089117834) (lf 1080963973643681836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 891816086688284732) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3514795) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213631667) (lf 138548129792016) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 954865381221548084) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980628) (lf 765688905688498188) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 548888) (lf 6107144219) (lf 6107144219)) (node (lf 136902151184553) (lf 16107044888) (lf 136902151184553) (lf 136902151184553)) (node (lf 1126020867820241050) (lf 138552290541646) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852565098911132447113276) (lf 107763280150566) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 134155183489116) (lf 1409359877)) (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (node (lf 581699) (lf 11274715176) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 12819251250) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944059559941) (lf 3506497) (lf 8707854102468317904964) (lf 15944059559941)) (node (lf 59926672416781) (lf 783705503087034384) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 14227767340) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184944) (lf 111057654505546) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013756563) (lf 3375473) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 92361929850904) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 1080977167783411764) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 103364025614356) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 10940022812) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 783712100156801052) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 7896161339924160348238) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 115460130095146) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 6936777505910978658346) (lf 4764803079)) (node (lf 127005875314855) (lf 16644595832) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 9298023796645367906344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 14764728412) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3195211) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 7084333429808762830864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027448465) (lf 1135039055815114796) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 93467615510536) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 131948911886360) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 7822284280641524072506) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 846758097833033748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 963862690173468712) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 954848888547082268) (lf 33539064504349) (lf 33539064504349)) (node (lf 17181573280) (lf 860264503768612872) (lf 17181573280) (lf 17181573280)) (node (lf 115457138689183988937637950) (lf 16375513136) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13745036271621) (lf 3195179) (lf 945859281344233520) (lf 13745036271621)) (node (lf 57727649128457) (lf 702640708586242064) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027366537) (lf 11677319212) (lf 14027366537) (lf 14027366537)) (node (lf 13429788191944845590572) (lf 107764957872176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 26939175854093) (lf 3162451) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 8855256889685120040976) (lf 35737416605713) (lf 35737416605713)) (node (lf 133605092925651) (lf 9298023799943902789678) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 6567707499954620760076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 107212047745040) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 136347495333912) (lf 66524279136297) (lf 66524279136297)) (node (lf 189124053745748) (lf 136352327729216) (lf 189124053745748) (lf 189124053745748)) (node (lf 16846315739) (lf 9002857866071852417044) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615890572) (lf 107215269134380) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472891) (lf 113260167282716) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 828739303625916428) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 134152767569976) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 129755928952906) (lf 1138823)) (node (lf 2214830105) (lf 138551552344116) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241712) (lf 1116985074618040360) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 891794096455729172) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3408183) (lf 8707800052675719594040) (lf 9597722763)) (node (lf 1053944579064422562) (lf 9150287701274697891856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 954865381221548076) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 936856481008582724) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233928) (lf 3342691) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1089971177395601554) (lf 9298113855443775946768) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 954868679756480564) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 846753699786522636) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 117660831105048) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475176) (lf 981897974504865816) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 136353669906516) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245757) (lf 120957419880486) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 6936741474914936373286) (lf 4630683653)) (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 100066832859176) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 12819333180) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887652997285959254020) (lf 3195205) (lf 9003002015344788996178) (lf 9887652997285959254020)) (node (lf 11068532865974057410572) (lf 864770297587662864) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1071971074416623758) (lf 16643981356) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419347153) (lf 990906273606893648) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 3506545) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136852) (lf 864783491727163416) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 117112149942421) (lf 105565330604086) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147497) (lf 114359142055956) (lf 8121147497) (lf 8121147497))) (node (node (lf 51131384569877) (lf 963877533110681628) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 10469343260) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 8855401038958056620110) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 134151828045866) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 97863514603568) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 981897979403911246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736546106338197510) (lf 119858042454056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 15838576735) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3342667) (lf 5301985295) (lf 5301985295)) (node (lf 35737416622125) (lf 7895990169053459496976) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948497) (lf 864786790262145070) (lf 16174948497) (lf 16174948497)) (node (lf 16577880243) (lf 103363220307976) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558702747794) (lf 3506557) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 819750793317302296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 116560715481146) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 936830091722620948) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 1080971124227833896) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 7084369465202851627036) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 74771018940424) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 108863597101106) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740061028098951421958) (lf 3375405) (lf 1098981670956531760) (lf 9740061028098951421958)) (node (lf 101166412513416) (lf 79168327057424) (lf 101166412513416) (lf 101166412513416)) (node (lf 13960265864) (lf 1116988373152940076) (lf 13960265864) (lf 13960265864)) (node (lf 1135039063399416036) (lf 12818645040) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44533509398541) (lf 3178841) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446953) (lf 7600923328666862616592) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361377491) (lf 8043735274921919152174) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187076642734132) (lf 9395634188) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 963870385950048390) (lf 13087408144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023605) (lf 1116992771199516696) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 9150512907644345892928) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 936830093333495828) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 131952334995500) (lf 221207) (lf 221207)) (node (lf 138551351550138) (lf 131951865233436) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 909804096918732812) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 114361826410556) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 111063828348996) (lf 155653)) (node (lf 1319063) (lf 11678277678) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 8855392004271011168284) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1062926485121916940) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454789) (lf 3522863) (lf 1098989367538040880) (lf 92918464454789)) (node (lf 12349415560) (lf 1080943082922508304) (lf 12349415560) (lf 12349415560)) (node (lf 12175328513094792527882) (lf 426028) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554573168868) (lf 891810589130145842) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 82209907429036952849072136) (lf 3391835) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 864791188308672564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 111060070252556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825410069) (lf 92369915805720) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023593) (lf 954868679756480536) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 9150666030031676768320) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 1062930883168501780) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335435) (lf 3293449) (lf 134154378182736) (lf 1335435)) (node (lf 4362346513) (lf 1135007172595253302) (lf 4362346513) (lf 4362346513)) (node (lf 141300197728441) (lf 7600842277067709333544) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 81370840555540) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3391803) (lf 9002956967253887303740) (lf 13624270987)) (node (lf 26941055131661) (lf 7084306408210998558736) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 954868679756480556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913489) (lf 909835982755938374) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570453523) (lf 3309929) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864371) (lf 9298275985030361579536) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 13825065012) (lf 7852433477) (lf 7852433477)) (node (lf 16712130791) (lf 1098955282677366796) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 89620667007004) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 1135039055815114776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1567303803656110108) (lf 138552827412566) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 141304224719069) (lf 97867943788586) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 6936804525309719674918) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 14228676692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1459212463387459588) (lf 8855274917277769089064) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 13557555274) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3162439) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 981863889644126224) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184723389923344) (lf 1080977167783411756) (lf 184723389923344) (lf 184723389923344)) (node (lf 140753663541456) (lf 1062970465587028060) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46732801155093) (lf 3309941) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 95660598984728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 117659958689846) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658034793) (lf 134150351650836) (lf 8658034793) (lf 8658034793))) (node (node (lf 85837127663781805736280076) (lf 783718705078321192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 783712100559470620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 9150666037728258162766) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 13288128560) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 936849882931986480) (lf 13355835527)) (node (lf 31339370061863) (lf 1135023667417153620) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 8855392010868080934952) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 936842187357421610) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3490127) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 864770297587728400) (lf 62125695688745) (lf 62125695688745)) (node (lf 50033618214931) (lf 102266258800686) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 3441023) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813353) (lf 1116988373152940056) (lf 31339772813353) (lf 31339772813353)) (node (lf 135254360342678) (lf 8855392020763685584954) (lf 135254360342678) (lf 135254360342678)) (node (lf 8255332443) (lf 1098959680723877908) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572181645) (lf 95668450738220) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 945830694914506760) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 103366441533496) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 13154189380) (lf 155655)) (node (lf 1269903) (lf 105564055535668) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 783718697226567720) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 765693306889125908) (lf 7852630117) (lf 7852630117))) (node (node (lf 756683911430455428) (lf 3309873) (lf 1062970465587003440) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 702640709660016656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 864791188308672556) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 105015709335608) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 3244381) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225878437907) (lf 119856431841296) (lf 63225878437907) (lf 63225878437907)) (node (lf 5704933445) (lf 1080963973643681844) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982863588) (lf 9396092940) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 107214597963800) (lf 1269787) (lf 1269787)) (node (lf 106115288719529) (lf 14227767320) (lf 106115288719529) (lf 106115288719529)) (node (lf 138003407855819) (lf 119860592590926) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 11140464678) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 134154512400466) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 1135009371618508858) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231151776) (lf 9297942731852075089960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 11140849702) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 8117513256112264724548) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 8855193839290336739344) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967751) (lf 1116998268757737516) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722499121) (lf 108858631249990) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 864776894657298456) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 16107044916) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 9932505108) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 837759151358033948) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 92369446043676) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 136355548954736) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527069) (lf 108863060230186) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 828755793683021866) (lf 1006706695)) (node (lf 96218610196615) (lf 14631329882) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369674949) (lf 7896071247040891846696) (lf 15369674949) (lf 15369674949)) (node (lf 7315742763) (lf 14094426194) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771571798148) (lf 3293511) (lf 85771571798148) (lf 85771571798148)) (node (lf 131403384938639) (lf 783705503489703952) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 1080981565829988396) (lf 16174948559) (lf 16174948559)) (node (lf 7852679219) (lf 81372987424776) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840614172431630340) (lf 3506553) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 360472) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098995421161226388) (lf 9150666024534118629430) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283577) (lf 9002758786880050085908) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914386186389) (lf 864783498371137576) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026781) (lf 837755296490618908) (lf 35738222026781) (lf 35738222026781)) (node (lf 14765654176) (lf 9150666041026793046100) (lf 14765654176) (lf 14765654176)) (node (lf 974959) (lf 14764703792) (lf 974959) (lf 974959)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 1098979471933243440) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1135026963804553306) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027382981) (lf 95661001654316) (lf 14027382981) (lf 14027382981)) (node (lf 13429788193594314408036) (lf 105015708942384) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892968591) (lf 3244369) (lf 13892968591) (lf 13892968591)) (node (lf 35737416605737) (lf 1134986279256490000) (lf 35737416605737) (lf 35737416605737)) (node (lf 102158438020455122562727954) (lf 7896071250339426730030) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 1062924286098735112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659591) (lf 756694357259911184) (lf 5838659591) (lf 5838659591)) (node (lf 35737953558553) (lf 426008) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167513) (lf 117660629778496) (lf 5839167513) (lf 5839167513)) (node (lf 16980599019) (lf 8117396136133673811988) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 107214597963820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 7896071240443822080028) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 12818939916) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 115461069619256) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 129755660517446) (lf 1204357)) (node (lf 1564815) (lf 117660831105076) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 954855485616783400) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 860288693830090772) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3391797) (lf 6936804531906789441586) (lf 5033271307)) (node (lf 129204361715851) (lf 85771570872336) (lf 129204361715851) (lf 129204361715851)) (node (lf 1053955576127045770) (lf 1116992771199516716) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 1062952873400983612) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674566190327676371080) (lf 3162467) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 8855364976076177129488) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 1080966172666970164) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748884) (lf 6936741460621285212172) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959644179) (lf 1597464) (lf 3959644179) (lf 3959644179)) (node (lf 105565532897448) (lf 16643981336) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126020867820175514) (lf 117661971955796) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792886373586534460) (lf 111061815083046) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 15838576744) (lf 4630585349)) (node (lf 352291) (lf 13087801408) (lf 352291) (lf 352291)) (node (lf 614467) (lf 954855485616848936) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 11946156082) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957921293) (lf 3522881) (lf 9003002007648207601732) (lf 24740957921293)) (node (lf 59927477723149) (lf 79168327221264) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416656582) (lf 14362001452) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111225898279995991998988336) (lf 1062960575552520266) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161240211) (lf 3408241) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608782356) (lf 783718697226534936) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 134705007206611) (lf 1080980466318344244) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 107762072190996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537051025429) (lf 10469531676) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393259) (lf 85765396987932) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 8043735292514105196622) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 120957688315946) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 6936804527508742930474) (lf 4764852231)) (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 113260972589096) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1564776) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3244363) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 95667175669776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178595473) (lf 1135043453861691436) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662547) (lf 9127198728) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 3391869) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 136347495268376) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839151175) (lf 8855301948771138011194) (lf 5839151175) (lf 5839151175)) (node (lf 136905708437688) (lf 882786895388868628) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121508719730843) (lf 963877533915988008) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 963856087936040988) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 666607518017028104) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 101167015591986) (lf 2105595) (lf 2105595)))) (node (node (node (lf 22541666230281) (lf 3244331) (lf 990895278289027120) (lf 22541666230281)) (node (lf 57728185999369) (lf 756683904919994384) (lf 57728185999369) (lf 57728185999369)) (node (lf 13960265924) (lf 954858784151683116) (lf 13960265924) (lf 13960265924)) (node (lf 13429788193594314358828) (lf 107758515421232) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 26939175854089) (lf 3195219) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446957) (lf 9150404794865009737744) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211795902611) (lf 116559910174766) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389332) (lf 6789068428839538032652) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 864780748316999696) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 864791188308672536) (lf 66524279136281) (lf 66524279136281)) (node (lf 189121772027928) (lf 138551351017536) (lf 189121772027928) (lf 189121772027928)) (node (lf 16846315707) (lf 7748515297854340235284) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 1335340) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 116558702215196) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 882810539720867852) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 107764756545596) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 134153975529546) (lf 1204359)) (node (lf 2214830097) (lf 12215148598) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 1134999473395957800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 909808494965243924) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3424567) (lf 1062950674377801784) (lf 10403029131)) (node (lf 1053937981793255562) (lf 756683905188560912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523139655) (lf 1080966172666970156) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 945863680263340100) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155217544) (lf 3178857) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1089973376418857106) (lf 8855401004873196158992) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 963875879145439284) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 882782497342357516) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 136352529055768) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120780456) (lf 1080977167783411736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398294557) (lf 138552693194836) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 11140923430) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 828753594659766310) (lf 9463472261)) (node (lf 1466531) (lf 13825761358) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 7600878305864728363048) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040680) (lf 13154902084) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887652997286160605188) (lf 3227973) (lf 1098993765584797778) (lf 9887652997286160605188)) (node (lf 1433647) (lf 9664036880) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 16912449580) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837136) (lf 114356189388880) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 15944596496403) (lf 3539313) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 11274616856) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 7600923349557583544374) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122665) (lf 115458653700116) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569869) (lf 1116999920441557020) (lf 51131384569869) (lf 51131384569869)) (node (lf 7010609527555859234970) (lf 954848888547016732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 9150548944137946316878) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 11945787440) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 1062947375842476080) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1080977167783411747) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 131952670539816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 16376127604) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3359055) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 8855220860888101011472) (lf 26941189365777) (lf 26941189365777)) (node (lf 16174948497) (lf 954858784151732270) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 107761266884616) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558232961156) (lf 3539325) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 837765192095219736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 117660227125306) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615731) (lf 945837291111579668) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914654638221) (lf 1116985077504344104) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 100066027552796) (lf 35738221977645) (lf 35738221977645)) (node (lf 942183) (lf 882810539452432392) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 114361155321906) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740061028098951421956) (lf 3457325) (lf 945863679390810160) (lf 9740061028098951421956)) (node (lf 12349415590) (lf 819734300642705424) (lf 12349415590) (lf 12349415590)) (node (lf 13960249480) (lf 1135002771930857516) (lf 13960249480) (lf 13960249480)) (node (lf 1135039063399416036) (lf 6980100144) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44533509398537) (lf 3211609) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695639569) (lf 7822284257551779889168) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605092909203) (lf 8855401021365870575662) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 101164465455116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910037) (lf 1080953530431176720) (lf 1677910037) (lf 1677910037)) (node (lf 31339638497305) (lf 12482723864) (lf 31339638497305) (lf 31339638497305)) (node (lf 67626072629275) (lf 9298086860234290741312) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 8707800032884510294036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 131954482479148) (lf 221199) (lf 221199)) (node (lf 1135012671898730652) (lf 136349911810076) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 936825694683004940) (lf 1990851) (lf 1990851)) (node (lf 2105597) (lf 115461338054716) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 286725) (lf 2105585) (lf 114362363281476) (lf 286725)) (node (lf 1319055) (lf 13087653934) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 8043744272225569259548) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 12819005460) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907717) (lf 3178801) (lf 990906273405468720) (lf 9731907717)) (node (lf 1400875) (lf 1116971880478343184) (lf 1400875) (lf 1400875)) (node (lf 12175328519691862294538) (lf 116553870114860) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 936846585403932722) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849055752) (lf 3490139) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 113259361976336) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 12214255668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205973) (lf 114358605185036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2214797321) (lf 2953076760) (lf 2214797321) (lf 2214797321)) (node (lf 66524816023577) (lf 1080969471201902616) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 9298239982621621616704) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 1098959680724336660) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3326217) (lf 120960372670546) (lf 1597579)) (node (lf 10805813393) (lf 1135014320695902262) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 7895990182247599030312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 1062930883168428052) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3506491) (lf 9003002003250161090620) (lf 11476885643)) (node (lf 59926672416811) (lf 92368640737296) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300615) (lf 963875879145439276) (lf 114912858300615) (lf 114912858300615)) (node (lf 70926084186217) (lf 936857580520210502) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 85764859985944) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704818709) (lf 14227767348) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 8707709956493916209164) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 89620667072540) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 1135043453861691416) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492372788973043740) (lf 131956025983066) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719037) (lf 101166478721066) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 7748515307749944885286) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 14362632278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459221259480481796) (lf 105564391079976) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 13556768842) (lf 7449976939) (lf 7449976939))) (node (node (lf 79174300680324) (lf 3211591) (lf 79174300680324) (lf 79174300680324)) (node (lf 96218744414351) (lf 1080943082922672144) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052884099088) (lf 1117005965339246636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663525072) (lf 129749620686943) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 3490021400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 131953610063926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121032761) (lf 6936723450620822208532) (lf 8121032761) (lf 8121032761))) (node (node (lf 85837127663780156267462668) (lf 107213658423336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 95667980976156) (lf 1548349) (lf 1548349)) (node (lf 17248788689) (lf 9298239990318203011150) (lf 17248788689) (lf 17248788689)) (node (lf 1007735) (lf 13556596784) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 990893079265738800) (lf 11208417415)) (node (lf 26940786663433) (lf 1117010366271782998) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503909063) (lf 8855401018067335692328) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930667) (lf 93465468461098) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3539279) (lf 13892706443) (lf 13892706443)) (node (lf 35737416622097) (lf 9664102416) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222141603906) (lf 8855274920576303972398) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 828737101985349640) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 3473791) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 1135002771930857496) (lf 31339772813337) (lf 31339772813337)) (node (lf 135254360244374) (lf 9150666026733141884986) (lf 135254360244374) (lf 135254360244374)) (node (lf 8255332411) (lf 8707664924895688933396) (lf 8255332411) (lf 8255332411))) (node (node (lf 121508719730837) (lf 107214061027372) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 105563585773596) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 990866691188293640) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 107764488110136) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 1335348) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 92362466754600) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 81370236190740) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3326257) (lf 1098999263142838320) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 6420169578360718196752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314768011) (lf 12214255660) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194347) (lf 1098983324787834936) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 3277149) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 131951059927056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433491) (lf 1116992771199516724) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982863572) (lf 129751768203276) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946378259) (lf 286744) (lf 1946378259) (lf 1946378259)) (node (lf 136902151184567) (lf 14362001432) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020867820241098) (lf 131955220676686) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852675792889672658288700) (lf 101166210285606) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3260685) (lf 14764802140) (lf 1089541)) (node (lf 1319057) (lf 12885426211) (lf 1319057) (lf 1319057)) (node (lf 1153027620231119008) (lf 819747494782468136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 12819185706) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3440961) (lf 8707809066472044118084) (lf 1155085)) (node (lf 33538393350157) (lf 9150341744470226436112) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 1135012667535654956) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084153393) (lf 936859779543466058) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 64325524332597) (lf 10469212184) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045589) (lf 16643981364) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 97866467393556) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 864780749122306076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 8855193845887406506012) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 138554572243056) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527037) (lf 111062083518506) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 846770192460939306) (lf 1543577607)) (node (lf 127005338443943) (lf 16107462768) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295801989) (lf 8855301938875533361192) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 14093639762) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 6715398548333900709904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448465) (lf 1080983764853276716) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 666607514862911496) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 3539321) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 113254932512792) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 105565599039546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754200477940) (lf 6789167512429386874900) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121506572230805) (lf 11275624488) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 864776894657495068) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181671584) (lf 9298239993616737894484) (lf 17181671584) (lf 17181671584)) (node (lf 974943) (lf 852016) (lf 974943) (lf 974943)))) (node (node (node (lf 1122313) (lf 3424553) (lf 882808885621522480) (lf 1122313)) (node (lf 31339370061833) (lf 1135043456478969976) (lf 31339370061833) (lf 31339370061833)) (node (lf 13356277897) (lf 819750793317302316) (lf 13356277897) (lf 13356277897)) (node (lf 13429734148749317144620) (lf 101161445556272) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7600842263877932630150) (lf 3260753) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941055115281) (lf 7084369458605781860368) (lf 26941055115281) (lf 26941055115281)) (node (lf 102158438020456222074355730) (lf 8855301942174068244526) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 81373255860236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 878294295977984016) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 117653515960344) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885273) (lf 119859653066816) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 8707691946493453205524) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 102265520603180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 8855301932278463594524) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 9396019212) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 12348883000) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 134153707094086) (lf 1335429)) (node (lf 855771900466610318) (lf 131954482479156) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 35738222010417) (lf 963862685005742120) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547845) (lf 828743701672427540) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033385995) (lf 3424565) (lf 8707709980683172020280) (lf 5033385995)) (node (lf 129205167022219) (lf 7822122127965194256400) (lf 129205167022219) (lf 129205167022219)) (node (lf 1053962173196812426) (lf 864793387331960876) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 891820484734795844) (lf 16040943823) (lf 16040943823))) (node (node (lf 936828446616682632) (lf 3195235) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 837769598262853778) (lf 8855391997673941401616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995624981) (lf 1135009369000722484) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 8707628891700623392780) (lf 2023543) (lf 2023543))) (node (node (lf 6107127827) (lf 116561319460888) (lf 6107127827) (lf 6107127827)) (node (lf 1116998273120780456) (lf 16912449560) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1126020317460381850) (lf 119860995244116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105067245805) (lf 114360350015526) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 16375513192) (lf 1409392645)) (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1080956277062271016) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 12819300408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 1062957271447568452) (lf 9887652990688889487364)) (node (lf 11068316686594672508940) (lf 819734300642869264) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 936862535504150670) (lf 14630469676) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279995991730552880) (lf 1062960569982378058) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161436819) (lf 3457393) (lf 14161436819) (lf 14161436819)) (node (lf 11363716799950966136882) (lf 92362466721816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510330785941) (lf 1080981565829988404) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 108861583835156) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 13087506460) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 837755296490553372) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353237) (lf 8855392031758801862734) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 11409358890) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 882803388063301680) (lf 4764917767)) (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504854511682) (lf 116559507521576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 852063) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723147) (lf 3260747) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 7600842263873569800208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974481) (lf 819750793317351470) (lf 1974481) (lf 1974481)) (node (lf 16443662515) (lf 97865662087176) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 3416479) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 138546786959384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667603) (lf 9298023806540972556346) (lf 7986667603) (lf 7986667603)) (node (lf 140754200477880) (lf 891794094777827348) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88521223348365) (lf 1080956280485314600) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 1080949679992504348) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 12818907144) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 103366038880306) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9740061023700435124228) (lf 3309867) (lf 103361072824368) (lf 9740061023700435124228)) (node (lf 89464347826477860678582280) (lf 79167790186512) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114362498449544) (lf 981880382318559276) (lf 114362498449544) (lf 114362498449544)) (node (lf 139104396091627) (lf 114355585286192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175837705) (lf 3227987) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672337) (lf 8855274904083629555728) (lf 62125695672337) (lf 62125695672337)) (node (lf 133605361361107) (lf 131953073193006) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434528969722038816768052) (lf 91268860657676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 878307490117713936) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 12214255640) (lf 35737953542185) (lf 35737953542185)) (node (lf 189124053729304) (lf 7896134310629814681664) (lf 189124053729304) (lf 189124053729304)) (node (lf 16846250203) (lf 8117450179329202356244) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 1597484) (lf 270351) (lf 270351)) (node (lf 139101174472861) (lf 117658213859356) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 882782499154460684) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 108864268189756) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 115462680232016) (lf 1335431)) (node (lf 4362346525) (lf 13087719478) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288176160) (lf 783718697629237288) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274567) (lf 936830092729516052) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3506487) (lf 9002893916859104002108) (lf 11476770955)) (node (lf 1053944578863022218) (lf 6420223621556246741008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556239) (lf 1116994970222805036) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040714415) (lf 990899676537126980) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 9150566924451595370512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820741) (lf 1080969471201902644) (lf 6241820741) (lf 6241820741)) (node (lf 7986896951) (lf 990868890009862156) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537361547) (lf 138549404860440) (lf 10537361547) (lf 10537361547)) (node (lf 136352328261800) (lf 1117009263874179096) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718605853) (lf 119861129461846) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 129753513033766) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 846767993437683750) (lf 10000343173)) (node (lf 1368103) (lf 13826023502) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8855256902879259574312) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004648) (lf 13154115652) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 86321394720907) (lf 3260741) (lf 9003074072938827055186) (lf 86321394720907)) (node (lf 26941189349415) (lf 927820693310373904) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 954876376337989676) (lf 1712209) (lf 1712209)) (node (lf 140753663541484) (lf 990907373118521426) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004465171) (lf 3178869) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796967) (lf 927833887449874456) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 8855301946572114755638) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131113) (lf 120956211920916) (lf 8121131113) (lf 8121131113))) (node (node (lf 85835946946058649289785356) (lf 1134996726765027356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 1080949679992438812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135028616763703452) (lf 9298122896727891165262) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872510601273245884) (lf 12348489776) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 846777889042399280) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 963886881576763476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 136350717116456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 16375513183) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3408207) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688749) (lf 9150368766067990708240) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1080959575597154350) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 9127657480) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 3359103) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 864786790262095896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 136351925076026) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615723) (lf 990873288056373268) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682637) (lf 1116999921246863400) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 7084387479601361141788) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 882780300131205128) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 11946229810) (lf 2056431) (lf 2056431)))) (node (node (node (lf 92918464454791) (lf 3359023) (lf 990899676335603760) (lf 92918464454791)) (node (lf 11342758024) (lf 864770297587499024) (lf 11342758024) (lf 11342758024)) (node (lf 1663051) (lf 100059182432300) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 134148203995184) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 82208726765350394861289480) (lf 3227993) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62126769446929) (lf 7896071233846752313360) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056162730178) (lf 9150666020136072118318) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641320661) (lf 103363488743436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677910025) (lf 1080971122617221136) (lf 1677910025) (lf 1677910025)) (node (lf 66524279119913) (lf 1080966172666970136) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961290) (lf 8855392024062220468288) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 8117513229723985657876) (lf 2072701) (lf 2072701))) (node (node (lf 778267) (lf 136352529055788) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 138548935098396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 945832893937762316) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 12617318460) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p34470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdce1b991e916760dbc59c51e9870e0dd461c437387120dcc1c28b74a3cf017c01f808c823b047445c51e59ef2144485851e39f0642d428d90ba97131f5c3ee87b48a071b842814b7b97122dea825c72f08ce159a824c72f0acd3d367a6904b0a3641228f0d0831eca146c8454503826e140a4c0c9df133a01d44c051df88f211f4253846a9a8317cc010825e8783103c1e04c4180be023243cc8a910f12e265c4838306da31025c4cc5106e235025bdcb7b16860dac5c451dd825a14128edc019004202328ecd1cf23a1475e01f815923ab007404651d38a16147c80451d180be097a8e7c62d0c521fa2187c237061d47361758cf0a3970ac415a8efaa39310fc0968502a38f1dc41e051c58ffe10aa8e1c43f0a05470630f80530c7e01e48dfc925104b244441251bd81a60b121e1c40f078546ee2078771078546e633080ab053d3c9e3f686ef0f1d0b5620982d49e2b103411484269e273c4c78b8f15054e3c9a78bd0c505463c5a789cf131e360aac79151b78c1618fa145c23501260a2a8dac2d123671a7434c8602888b10c422251b1846a024c14750f789ae201c2e950e388fa11e4256846a90e30ab4438442f901610ba690c60b0891343e156809321ed20a687f882896e73d440c18ee696d3438c5b48b731a0a0e1c6874b7386da0dd46904b69a1c62dcc5b4836f16d53bb63ee87d50ead3b967728eeb04d23bb28d7c40f0da61b5c1e250f7886a193c87b91a8a35b00e422551ab881e1b4c36b83bea35308d404c828ea34f1c3c36a85488897183c22548718c1e19342188235012600e414788710895230648888c09087244442151a58c261ebc38651a3918621164548844a34317bc2f8877ca33f179c2f4877ca1d318bc874519d828e070a8cdc40d101608c42155199901608c421651978d16102c17580d3058546564aa89571269464e0708118a3230fdc8c7c7ff08594636345866b0d69462e3f8841ca31308b421651878862183c2235185a2d21fe43f45165845e45928bec80b22f9460e0c185290299460616b80a501da1252448c099051904764a88890822f04741038116a2ff0b9417d8ad2a2fb08c42e9411581c604528bdc6030dfa19ea8bcc1370a0d0d162048344a2ef207c45d5175806a111a8b9c43b00ca03b42355171869243a28b7c685005a067410b516d915621fe4b0887e90a3255c428516b8d6e441688288dca2d31db43b58602a2cf08b48b2c0e10235033632c86a08193032400980cc84bb08e412e516381421252874c23921d145862068805071e10ba8afc40d085d45760fe8102a2b7064c2c150f981da43e28acc0a1092d455e3b984f70b254556021910d0059454e3b4819b0751454620787790d1e1fa28a7c5b90b9d4536207877b0fd1452e38287b8a2931b8409b831a83e70384116811283e307c410181f2a28f0cac2988121029d45161c183711a75450e312805908b9207e4a9881ea283010c0ab513d825644f289fc22f101613642e9513d8086078c0ab47598ee21fa23aac7590fae1d5289dc0f1018d44e640788b8a26f07a406651358f661a02899c7850ce144c689281e3221a0424061512f8186072c0eb8216a25b017402d8011224a44ae1d98216a253111c3399127917a24b64a3892ca24b077408680c2a243074410b4871a24221c2891c73302f20d6a468c8d12243254445c511f83ca056288ec611007614c4225511b8e6605e42b248419262210288cc8d112a220a288bc207040a0b543f1835ca22b1a5416a41618ede164a0adc161002a056a889cec905663b82888c09f018519d621e91108ce319d42eb86708d8f44340ab46c18d821f6436351118cc202ac24a510f8ef20efa886c129024e085a885c7af0d0144264488951127d440631f8867a202219a87cc69f0971437620982d28f7f1a7c25e47bd8f7a1f543df486d847a4372004c009000643e240dc81b10d9441e43588cd92222332882c961126523164a888d0901f203c4624007800e00043108246a2072314880c9511239236621c88d8a1ff254443848f9918e234a40bc81711f143f60048001123f187c22d48139026247a87dc63f0bba1bd2463c813118d3c9639f8f24a1f3192c24250f7890a206640c8876a1eb23444a8892891b3185c2a28452859f104c167481990322362879c95110cd21d64a38874a1e3188431f483b927220ea342c17302ee00b2340c6850bce1a020bac17502e200b2216c40d085943be3b790ed8346164a875c0d305ce0412874c06b04bd439e1f882290859107e202841ea1cb04ac18d408580fe02140164715816a03fa387c7150bd21c3a1b2c36506f60d8c1bb8c4086cb43946a0836518a143961b4837f1871438e87190e507020da45ba50e5a1c635041b38b88a1c70dec1b1837916f5438677d8fd1055a3e8a86fd0391fa60acc7884d5387a2354a84ec6b10d5a427286ec12b0dae0c6a86bc3490731435611c85f1062609827eacfd521aa435c8014fd59faa0cbc1908fe2a1b73efc1978fd2a1b31f6c3ea81a10781435e1928fd6a1ab3f947eacff306523f52854d0a90d5a1aa483b50a9a0f21ac485450d380c6019c10b50d185d20bfc56f50cf808a114a866c04302bd432e286851f1efd432621885270889431e86390c900623bba864cecd218f00cc01b8ec8a18b0ad415882ab1e25430e15582b11f45) (ReplayFast.packedGroup 6 0x240e481884ea4bb214442e495d90b2257242ac1c510aa040a92dc4630c05496602f825ca4af135c4039226a4ab48ec20f5253845616ec2e852518456174a927c1a30b29493634484a0a497064c2cf92218ec2160a4b4c76312d21a2c144893310fe228c91082c2a49306b43bd8594a48f118425b52458286070a921c461097649063f18566a47f087c91ec7f7083d48ee41e88b2a473038486e52378b76488a15dc41f057621f4458523581c2486a919c0d5094148c649b86b6a45f0284065522d8ede165249ec8b5127948ae11785cea4531364913c22f0ba5489642688b2a44708ac2e7522183fa0eaa90fc6832405487646e8834a4371a5486e52198d3e437290bc68d058947867a591e0a3bf04148ef86b690ab20ec42a5215902e22fa49fc8f3127d41363b0858090f309b47e7442f881a10ba431c8c110c5219643c886490e341ac826906110e23c628ffc05b00ba085a8fac2011235479608186b523bf20fc49e51d98d2612ea8dec0c3236b006c046518d8c2247fa8c5c4610acd25463b08950a307035408251819f8618447e9517f81ca0b3a8bdc4db0d8145d634a82d0a2b704dc370831ca297250c3ca51478f1e18343c85131882647d2897c043225d44b621e91dea253184c8bd5125803644b288bc431225143ee0219130a1d7182487d42d384720b4a864c4132369411e11c91d89e2f10f48c04d219e9647925bdc2af1e2d25ae019918292d31fbc8c64715843a1c524b3c2ed208d1da62e0876892cb00d46904453887a114a4b0c40b23790dce1b98b7a92af0bf48bf4955880a462a225c4310895254e21891749123193c44849518b82456a4a5c209222d247e219891e928f00f489249398076451a489c7250e9d24463fc914a8843101421042c388160b0a147c235051d0a3611a828c891310d42444907844a43aa22bc43308ad1176219845c868f10241a3424984660922122c2330489091e1198246858b102c1624485886a12121a1c40906850e9e20383a6883b101420e441b880a106a20cc4050831111e2188446916f00ec86444438862110a275c43709d51166219845888b710cc22d445f8866117a273c43709cd13be21b84ee89d310dc27445838b82160a250c5c5094115fe2e0857e90bf22dc42f48b5916e22d2442c8b7110920fe45b883e8403244c10048579226215a472c91311c922a64898906907b244c41e484d92262132447c8a9111d20ce4548832904f22a441348f1922223c2418c911106124de49c893691c724e447148839272220a43ec93910f9225e4a588969287255c4aa490592ae2412452c957114922564ab8894922f258448b481592c22052481c961120523764b088dc91472584451489992c22262498c9311285243e498890e920324c4480490d928e2432476c94711d923564a388d49117251c445482d928e20b247ec95311f923ae4a988ea9113254c444491592a22452406c951101923ce4a888f28fa7259c3e9496392d61f4a4afc9630fa5246e4b487d2923325943e9491792be1f4a2f1c9170bc5245648a85e290cb246c2f148639232178a100c86304012186430820090bf2194100485b90be080240ac85b0401003e40a800e90232044007480d901a003a8fcc0470a8247ca1d2c40707490ea620383a88757101c1d545818b821602252c5c50949128e2e284a2890710d42414487886a121a240c435090113b621b84eca197149c86551dd887247e28aec40f22b9471620691c4885f08c421751d184724742867c439219d471e20791c6a35310fc8ee51718c5e45c28c9c64f235145e61169192a2c71b848bc5159887a456288ec4312239453e115914ea2a7101c8a95143887a458a88ac4332285443e2099114a1df103c88745b58b6a43ba168c41305a10b5e20982d6853308ec14c429d84760a7214dc23b053547ce21c8452893310f424c4493887a124a248c43d0921439611e90e486b310441ac435d88220d721afc41106bd13fe21f84fe878b103c1e243bf881e0efa1dec40f0779097e11c825e84b708e412d42618472098214fc23b053d0c5e11e8316863708f418d4507887e141a280c43f0a01096611c825886af10441ab435b88220d6a873c40f21cd0c7e11e831e863308f418c431d847a0c72150c23b054111ae21d846a892b10f424a4497887a125a282c43f0a0910a62068428885710342154427881a109a8dcc43b23e5350611d91b88c0318046a05191845246428a4c23d2291448e208912291b3011c46c52138236018c12e5211807a023249fc93f0ded21264a5884885a7096412f862905a5483e8748478a41b3f4c3c18fcca41704b40af5209859e03a4070808c90bb21741005207807611220a7c14f23461122902c5f10e1921be4a5886e913b252c44e5109a2120c3a901c6950d7d48060d081eaa3ff1bdc7a6c449118225127a4cf491e9947f6114842ca3f7210c4a251f98c2a114a0d5c6770cf2180a0b0c1ab02c147de02f806b08f147d63f482cd042d47ce035862f08d547c607480e5005911262188448a3df16dc2e74f1f9ebe41d40db8f1ea08f0bbc1788b009e97143c29485251ee9140e21f85029e933d247a58531208d3d2628e85191e9147b620980e1222947ae28e90ac90b322dc42c476983361da42708580a2bb1dc41df41c1a2ba07028f4c6910d1e180a4a4c94b1291)) (q (ReplayFast.packedGroup 6 0x126c24a8eb4830f061c3ed82091bae384623985d29abb03ec587496b8c9e12120c3ce2b030e1f6c104896b23f2173a4b5d3b512d64e8472085551c9925ae708896b1ab938460198e0692d74ed42088413081a098c7038259030600445c08b7723e60dac9b38e891d1a25ac7404d5da76a39042aa85531c0e060c72a91c11cba393436a85392386351600a91f2830f1f9471593b50426159c5c7840f0822104c6a28187031235748f98011002a09842f8831e9abb1f9471593b50426159c5c7840f0fb6104470a8da30e9e1bfc18c4d4588221f9471593b50426159c6a2840f1aba2e3c0c3818303123a3c8f980471c213a3e3f28e2b276a084c2b38b8f082235142078d5d0fb638546d1874f11b2384669483071c21385620887e51c564ed410985671a8a10346b687db04121fd49968899115647bc8a7841d1b4a0f9c5fb496b8a7614e470a8e8f02420cac9d291fb12d54e96304832b27494efe22e85dd09d53a2e40b88ca9d133a242aa8e8aa383182439f91c0a77b171406d8200a777231c40853b994fa0dbc53f53b7830601e29d2c6cd27494ed62088413276718bc0358260a76317bc00d8260a2b319548ac53af803603129d6d2b103854eae30f8456a75316148ac53a7812a02ea9d2c73f0a521bda9d1c6170a7e433a9d0c40f082204dc370831ea73f195433d539d8efe19ea9cdcb0305ba33c29ccc40f08264dfa9cbccad06da32529cac40f082649fa9c9c6070d5619ba9c8c1e307f14e3e68f82e719bd4e3636b83189a2f0f3468b538b812602ea9c4c543270f07940ad5385804605729c1c3a30c9a46c2866c1e521994e063d6870ea6db1b543d6871297b318549b64bcd979e2f341e78bd8a6ff027c14c537d8c3e4dee029845ca6f31f6c3f28756a6ef187c8db53758d9e04942755373807e4dc629e936f825a05729b6c04123e54dae36686f6a6d31ebc1fd4b378daa46a21b8cb3706d60dc45b54b37966e0db46185367882210341ca53658fb61f943a753638822104c02f8258a3b313548ec536187c225529afc89911554d763fb822505fe49829adc8b512c54d6611d823905a14d5e40086be8db71b7c36d53558ec61e429a9c7010e1246ca9a8c7d70acd4d3e3ec85d2a69b174c9a5c20709714d2632b867aa68f06b43bd8592a68b1fe43828752a687037406f802ca68316e499fc803244548ee91d8420a5b708c496d533d845a4cde1c99336a6770b5493887d921cd4ce61f783db19394cde402915ea66b3f441389034a6673b647f782731f7d4cc600880caa2ab027c11d9154a65f1c741ba8748a65b0dd40b2932b8e3a0d1a994cf0d05663f3a993cefd05663efa992c5350b2d15a63358794826b05e42b44131826a04c410b5031856640c2991c4f10ac14c86008801b01954c76111931ca63f08ac2dc85cca63b0f843f8837908394c6e20781a1042d4c660d083c2a62f1f5436253158d3e03b425d52e382de4b8a966c09f10f94a6e966844690fb195c14e47c387ea4a6a15cc28907960ae443d887d10fe22c416187c3083d4c4e0d091c6a6231514388530f8dae1c42986c225232e1fdc43f88ab084146760c9859d23394a7648b929c84ab03a412a82d4a6174a7c081484f807a030a07ac4f10ac903ce0c88407043a03d40df80f301ee216c424818a81eb214c4278849102a03d40c552f7a5ee069c18b52fda5fa36b2984c34904fd4c1e0288248a5cb1a7c9725305859e08441af52f7a2924bdc18c530387e24662980c80b0b9d4bfe32f829ea5fb1dfc3408cbb05ee19ac7e852fb8282086c0e152f98ec21e4297bc6df0b254bd6167829102e94bce18891f0a5e304ac18b52ef82f2159a976c2fd05ee306a975c2d5049a09541cd52e9a3e20b52973c43f087a1642972c0ed05a94b8e3908344a5c343e46a09218a5bf00740ab52dd8fde087433580b523c94b6e40585d0a43b487408252d98faa1f642ca820d09714b5e4ae81c4914f215c45352d580864442969c95d0f1d4b460c98580a59f06541d4521981da48620c7c833118504fe09f818ea59b18fc965c81311754a061159280a59308ac87b52c7808a4772949c40f25254b1601f91ff00594b0e8ff808ca583083408d52bf8256057295ec08b22c94aee11787fd0ba54ae62f385f70e214ade2308474a56b179c8ac52b3883e0714958c85711654abe34a92ad8ff61b12955c0d523c9494e3fe9252a55311fc87c52a7840e174a952c255062200b2951c809231148de3fe9236875703048b7419f83220eaa0cec19d033e00b2950c1a5042d0eae1ed83aaa31f08b48c7529f9076218294ec9330d694a6e0d091baa51b06740a981ee910b1a2c06988e711ba20fc4428933232e4a3408152998ffa1dc43dd52978512413a94ac72b0fd14a4e3ba83c10db71b6c3f4529184522024216528f8d1a0b0a946c2ad0d694a2e01c80baa5131de41e152878ede16b43dd528587ce1fc420f528381a60b9c08143ab8ec60eaa940c8070ba149fe32b829aa4fb1fc493c527b90121b1293cc41f0f2249de4a188aca4eb239448d5273901608ac2e881e922f120ae409882aa4e30b3c16a8699053d49be2d685cea4db1ff4914526b82ea0d72934c0db0945499e25f85caa4cb1dec2cb418f831e070a919c6892465498e02180c4a4c3107c91d8102a4bf135c8be523f8d160ba491f893d0d69) (q (ReplayFast.packedGroup 6 0x515e879881ca8ab17dc2f48682a8a7219c1235451846a0a8c15f8890a89f027c14e544d904e233a6cbc5131b2d512e1a48318a893247431c54478e7e1bd2a22c80f2229510e3c186f4a5974b2c2234dcf8de2373aa20c02302ad50fe0958156a87b1274a12418f831e02eaa16d42d117550ee01f91d502b950e6310805104da091aa1bc657053d50d641980baa867063c223529fa53e0412a18c7b10e2550be8dc8478a3bb011c8ee494f8af6253aa16c8130c7150ae36b942982560c72a13c34910d938ce36b8e32a84b0164312845a801f003ca11c8d51c0d35162f48d44a7a317949e854218c2a47e2a0fc77f0e19507605586610931506e36b831c81b300dc09184370a36504c8d640d781ae0364406540d85fe50323c6d2770f1950661d683faa82f0eb41fc5415885a0e62947c0db251d504e8d18148a82315d4a07c8fd117550363fb8689044a1304918d2310841502e416800ea8131fdc20d5231a46222c2a03c09f0cae1a041f9829ea7db49dc3c752ab867a0e6a6f6c8c3104e37b49e25163887e458a3f0c63d0fc201da6f6c8bb1026230c41388b9101e187c9f68ded00a618f403b868905ee088495554058caa1242a01c77b035a0f0aa00c5d5089149e63f8876124f14fc6325860f27e14ffe26684baa7df20043ab47598ff61d629d0c443273b4b2c31e50d58692435418d539980b2091a9c8c6a327394db61a48260a60f02549f752f19dae0cac76648418bbe13b2417c841105d4ace1d68349062d1af6400874f0fc61af28fdce8b09cd46c61a483c0a35343dc340511f8e7e15ca6cbc57b1b2d3a2632b86829cbb195c33f4e558caa1252728c29d0bde0972726c661092d391604a80b69c6f192c354866e9c670eb418e4e2ba2360c6a703c0950c9612126f6c61f00a6116a6ebc64d055a46c26b1c34904bd34263b887b69a0b18849834d038c3e18fa67dc349063504d6399813499c311ac030847c9117222c4344cdd8046032a66cd2150891335e2c291a899934a1440a88aa978b087c9594b39807a032a4a7c1250d9e13b24a2c7ad0c261c4a45ac6550d051f8617582468df30f3c64145b58c264db2190c8b5129d053e2da8e331bda053c1908e071c760c9c0c3840f08264e6471783a30df10c862da8e3d1bda0c8471b8e3d0fc238f40c38411081a0e541cc82630e6e38ac72a8621125f46dc421c9251182110a3f0c0430a12143428f8e4d1ca204b488f46f999ba33621ffc7f50841053e2da8e331c7a37b4207840d029e4e44703414f9bda2ce409083ff128a1be472e86cd0656053a37cc92f081e10349cc83fb1c5e1dfc3d78e590c1e193433982a71c610ffe01d840f081a210c46083ff1cba0fec3d7844b1cb10ffe207840d127206c41fc414f8c2200ec207840d0df21dfc1ff81b1029d0c866f687e11c662ce471d8321030e0cfc208840d1a0a105c7184b39881e103428f8e5103d20fe23f0ce33030e0cfc6f687e10c1e184472c8e5d16720c8c5e28e0696733a24717840f081a2ce41d191fa9673103c2088d028fc338cc0c3833f1bda10443f08e07178a342471987e11bda381c5e283610fb610443f2840d16721d4c5b44b39830e0cfc29e8e4d024a2ce25e2c40f081a0c849c88e3a967314f472686cf061e047422147e19c6637b43f08b3896eb206c4614b39830e0cfc71881850822104c2068b7516b60b9c53e47e19c66061c19f8361047e10443f0810f1c62375c13d826503022ce23f0ce311c9238cc0c3833f0fce1f6c20887e11cb21b0c3568d468fc338cc1918187067e10442098e891c5e0afc66b45b59bda4e8420784110826103418b92f10632008c2fb86d7054238bc5e283fb1c9a38f4703851b0fc2103c3ed8413081a0fe40f485b51ca2153c3da91591c8a15ec6b18cfb051233225e2c40f0bee104c1508e2f1cba393471e8e070a36061c71d8333178a337615f8e30978b103c209840d19ba336466d854f079e0f3467085bd17894ff645c90f3048d4fee00a8023018d4fe6326866ea7ef006c06353f5802a4fce01180c4a7e31124893866e9d13103c20986571d114fbe2bd8486a7db187c029863d00ee130422d53eb8c3e4fa6354863c9beb187c6fa53e780ee46fc31e4df58d6218f2004c49d001223e487e4ddd923a18f26e9cdd3006a00c46fa4dd39bba00e46e953e585ba0bcc67753e38c3e18f258ac49d16294e2e43b883127154f8617582ff16bd4f7e2a2815ca7bb1b5430153db83c6032a9ecc53108914f5e01a844922ee01da432c64f10ca464a9eac737236d4f0e01893c2a7a70dd41c38c8ca7a317bc34153b1881e10442098eb585364ec414c4e2b9caa182c71e4187830e3ad471553cf981a0b9c60853cd8bde19ea9e5c6130e1617dc33d53c98caa450a9e3c6130f5a1c2a37bc8bf0d9a24c437b4eb5a76a4de475a8478a6f34de49e3437186e230ba9e3c411081a2da41cc8e36a78b014c03c53c381ee01da9e0c67b26d317dc38651fba6d238ea8f2c011003a057275ac27926c53a3e207841108263a3618c83170be200741304e89813e0a82740c093016d38562b6844888670bdc8f241879c564ed42088413030e179430285e70bd2185c30a825b04c2098c025801b003a39742078411063e38cc11b86cd1caa390439f840f08260a8430f863f1c5e247430f8433101e245448f864f0c9a) (ReplayFast.packedGroup 6 0xbec8c48caea9c7538c55d82fb1539531ea638ca0a9c70bf417f8c10a9b301dc8bb8952a99f19ac6ba54c9994232e4a63c2fb1825530e60e82fd1595529607082cea63340d40c7c5e7031e4c6435594d905620a9ca688fe51f52027c138829d059209f462e5471a8e252941bd837917455296697838716e151c66c28d1f07022e1aa28c2e718f14c663ec818f0852179c98c94510c2e403c80094d11fe20a8c13884171f72027c14e82bd05923e7c13e8c4f0d620bdc8119457154a043c7705451a6321f640c784290fc61d448008ff120720a8c13884170e823ee46288d8504fa0b2417a82df19e14c663ec818f08521f8c8008ff1082e1d5c3a38caca2ff0b2498c4ab985921a820c7c5e70fce2ae40c786ab29b20ac415394d11f52027c14e869f059219d413f8ff929be52947fd94711fed07ae07082270235063e55c85e7031e4004a6882a31f72027c14e82c904fe00f404580c6831f2ae4131860503d6185c807818f07463e7c13f862122fe408c238901500b251447878039088e22e45a6880f253615bc22e5451807a538a8bfc6b11971327604f80c6874717a42f385e50fbe530c1a4831b003a069413082c90785063e30b900f2002098c30287df0fb23274358902307463e7c13f917f2036531c3dd870928a23c3c04a8039190a326422383d3031d5146a28938711723d0c2939206a98f539480043a3a00217a42f394c11f72512c7f083a31931327664494c71939377665e8c99079e32820f5cab920021f7c3ec86190f6e40e40f5827f1bba1ac423990229bbb32246698ddd07c20e4c65541eba0721f7c3ec87b70c3240042f485e704f23b84a6794c329920d248728f0f06363d0c07b81b7034a0ccc55a81eb1769533e80094cf06520ccc7f094291e8553263ef80452992536aa73c203041a044aa71c5e90bce1f7ca6d809f053a032c06382cb03420444a7154e5a9ca533a8bfc5e70bca12a46a086a122fe1252a72ccbd07aa3262a71c3c126360d2ca70c12f0635536e1e193190352032aa67cc8b19020f3c1ed8c8323fa2ed255cc7d915721aaca6d54c787a60f24a638bbe9bbb1cfc6684ab9957237743588c5c957340043ef87d904d209cc7cf94c51f720a8c55c4ddda04640042f386050fbe1f6460994d105463ee4a62809f1f3e0a7431082bd299e1edc30b900f29be3b84a1c945721e60bdc6ee5457806a0144a1c945700ed533ea679000a9bf043ca6ec03d018d07ae11381eaa9b7317465c82ed05de35c48c48b0ea9b31aac65c54d78952450aa67c7d929ae1f6417a94cf23fa314c1f58c30992f176c9c940078c4218f448e892521e62304003844695732ae464b87030f6d535ea6b83eb07ca0fbc5eb91fd1a3d535e69c83e907ba302c8fe8d86a9ab4e7422354518bce43fc87994511f72027c14e82bd290e11c402c9014a9a70af416488911f715346a6882b1055e3c3aa68ceff05664002a62c5e70bca5312a67c2f505ee4ce4216822d15620fbc545533998a60fbc5d54c978bce1794770805f24b2358c16494c31fc23ee41d18c9d0c6e327a55cc5e70bca1f64770805f24b2358c16494c31fc23ee499c8ab907460bec64b54cd844e044aa65c2f919555326164944ea673334c64e9339079e531e8fe8caa8fc3014445c88c3117643cc41388130fc15316164825d00360a72a61c7df077e0f0416480a705395306164829a957310b48fe933905fa08b45468ab907b62b2a99ccbbf2672334a94dc60b2535219621a886485730b6c15c54bf8fbe4c5a975c0e925d54a9611e92a4910b0bdc4425261844a498288bc60f222d43ee01190faa8871834a2153e98c0e4fa2a5ec039088d4ca699490348ad31fbc2b4523f8fee48fa4b4c3d912d1411e9b190469e2f104c78b54bb8a4a527aa5cc60f0885481e3059206a2130cac8844759881e1d629f5c60727d538de3038e36a77b102c9de538385564e0a986c2ff26194a0e1129282a4e749cc8cc54a3855a528a2dac5350b6952de404915e9a0b09b468253ff8d264ffa942c21f250952d63fe91eea35b10c48d6496588622592448c23511212cde29e8b36a3b3038c8ec54b38406083408c54b181f603f476449c1a9620b6c17089c0a963273416c89f0a95f0feca56c40303420f12a55c60b12a552a6022922ea94f4ccc1388edea94b17b42f585e5007a018406580c708d60434084916ea947024c326828ca943149c224549f8c221122a4ec585092d449604f805b00be44949388298a93744340af52ef8e664bba876c5b321d9526638e8344a92f027c04d90dca1db13c487654958046005408881df0189524e11585cca923082c10281eca91f019410b548da666522e13782751f9d522611380df042d521e3108246a90b1b6c18e548381c6085a4cdc239087618bc8b449999332266c3015481843e08941118a72970b5204a418d1b02822e12a41c14702862daaa40cb2d179e05145f5547f8d2e180aa3ec7df097151ee33587ef0d6951e606a84c128ef1a24251530184624c02a3ac09f053d51ce3fc874e885708a42155471893a363a280cd450a0151be2aa9374a5ab078c96a546d8daa141aa35c6d70e1951a61d6835a908315ec4209306a8cf0004224510982421b3488493a4a8cb04ac0af54638a12518630b90cea8bf078c931545d8e0a100aa2dc8bd125a19b2a2cc27923a1)))) (q (q (ReplayFast.packedGroup 6 0x136488b85e70bca0a2c26586a08517445c145847308e20d8415e830104c60e341c9827910520e8c355900d20263e7402c8625048e21ac46688c108ba15aca5c43a3a22e11cc30c8471206a403c80a952b1f3e18cc02c824710d62334460845d0aaa15ac815920716a214f47a14301a22e11cc30c847106021aac806951b07461c1c1cd92ed25de15bc56182fd182d0e8ea1d8f410a4e305417e8ac086030c04a8d430b96ea481a180d117206a11c43ef87d90602411c7cf82692a550c061c792ef25da46242b78c168517445c21184150bce17941d1826304fe0a2c0788869099e1a84a6b82bd05920c0444390ff06161aac7db889120310c2ea69901a85170e8c13f8393071a445c21183610bd2179c30285e510520a2c350826129d231bc24d84af0952004400d9515053a031c18586ab1fbe3edc80c8f0d060e343a185d0351fc23ee480d8633046e0c2c183886485170d841d1839308460e34414827f04c610542f482bd0d3e0b24166951505161aac76f8fdf1f6e2ad478680f729460c044448872956b3b7c9f98f4103062d3c5a48b4714ee1c741958c0d0c2e40da145c5e9071a108c13f82cd2a2a0b2415e8263082a3b847f08fb929ee3c3c07b8ab5156e0c04183888721fe0a2aa7bc0c910ef07a498043a3a22e0e8c43b4c0d8fe6186423c86e508aa1d24a3c88e51299222e0e880c290ef179c2f286a1099e114660682e505fa2aca1d1c423082a0af422883a30d563b7c7ce826718250e8e81a8ee11f3e0e8c31080511666222c07880f71e1e4fcca7b4451857a445c2f386050fce1f643f194c5059a54343558edf1f6e54cc43494d72032224443b88c112a6403430b84510e9e54b41cd834f042d54ce355951b03063d049f98f0d01ee00c4a51887710623a02a98d4b502b5543615e85e7206a3b84139953101e221a418094d72a1a221aa98d03504e62ccc54e80f71e1e060c7a193f380864fcaa97cb4505ca2ccaa94c06924e244ac167550b90d6233488a488b848e222c18054c7869e097a606ca9d05d6303288bd1170d5a54a288bd0350d62408a64ac0b92a16179c2f287d90fc6531c045827f2a6240d476f86ad2042133c35082c904963edc64a864d2a5e1dfc81a900d006a445aa98d4c72a16022c13f85e70bca1f643f186ab0d62408c26786a104963254a98952f8c2e54baa98c24b0c321c0c1cc550da03643fca694c958bd2100c64a950caa5f1d3c1cc552d813a0744065550ba9c64e0c13182bd2a1609e4a83952b0d5a1aac8108f9d08e211cc80986190c4a0164123886b119a44542b7856d19aa1c1ca7c552ba06a3e7c3588621204611c42399015201e0164a43886b21e6233448e91150ade46daa85d38329c609fc125952d0d563b7c3ec83992a0e1cdca8587030306100ca958f40aa5b4e0ca71827f04963b843ec83992a0e1cdca8587030306100c7a1952b83ce488aa94c6ab2041549e53b82eb168931be63782eb156d54961748c72a6bf4cb49af841caa470dbc5a4551d9fe21aac7f7551784de529aa77d4ef29c6545c7f886ad09b23faaa7bd51d1e850c3e11785e70bca4594a7b411d8d9a0484187811d089154861d980a724e1547e1d9829eaa3b060c770551b94ee0bf4599551996660bec5a55517870e0e2460855158fce0c6c18c83af025e085aa89c1e702b5544604f82ceaa1f081c0ee9111059d54361138868aa171f643f195098e9e3352a83cb4b05fe29da976d2ed15915416a8282e905f63032a82cc1105ca31c2a81c56f19995406310863c8ecb1d9424354ff84520322a7ec1e302b520a65e08d2f0d3e20a2a7dcab505fe320aa7ccac105fe3292434c8690422044aa7bc11b01c61a82a7ad1bf00ed53ce2db87b4a9e308b48af54ef995a0bec60d544b8c424a6a66accad193f0bfc5644c9585921f7c3ec87e307f6100c0d081dd289644c25e0cac905d631ea414c3c715922d5464a8cc719aa05942e283f707e62f044148c9ea9db31f41758acaa9d331b41758ab499ab335497e8ac8a7e7078c9f98156a9870bfc55e544ba9c20f129c1d38305d60ba455d538398e20bfc559531983d203228c4c2fd0c6e2b22772c7d90fc61d3a414c14101e50e8e1398ee4831f09a407b94568173063c98c80b905623ffa05cc18f26323ffc05c8fef082e1f642148ca0848b0e1c5a640b99ffe0ac465c9199017102f60a28bbc8173462413180bd01721ab48108fff0562185c80694c31e1a00e41d1827908e23e748098625197a1c0c41480f10732328419e82e9048a21ac4188e811c8a3edc80c84a90ce920a615894ea8747185c8068f0d00723ffc15885e90bce3b7c13f80f70746512ca608fdf1f6e3a044149382a987462435690211ffe0ac4a768ca104fe32141d183c91931462605e80b91ffe0ac43ec91890e12531c8c791fd0192056c7868f41036e2ea48bfc2fd151921a62f385e50fce539c089948301c21a8205cd19929d2098c7ff86ad20420ac48bf827908e23e7480980590c4a53b4786886901e202e465048698c4a016415894c3157602e617483e7048e02e44168868a9db043ca75d4c3157945fe7ff82b104fe1f7c65082e907ce0f3c6398bbb22fe3262a74cfff05624664a6340bd9ffe40dc3c282b10fbe1f643db8cbc817302f400180b8a9b300d4a6c54e585e60bbc62754c385fe32828c4cc1d2986) (ReplayFast.packedGroup 6 0x9c49f24891857a00f42f586050bca1f9c7f88fef054e3e9ca62809f25ea3e3c10b82690c421a144488fe90c7a016448e90f3290d18ee123828b21360a1431d4a7d99fe0b74590486990d22b8c53d836914f92b8e1ba838115c521a657a8d2f06ce2a1a31dc7d910d253c489282bd0c0a444c4329329187209bca62954728721884879891d0c7653cc3a090df0c2e18f417b86ab2a2d53ce55782f718d118ee3ec915f045253c430287e30e6e1d44383863b02b65522434c28510d14c9e99382f306c62bca993cd8506d234fa61cd3271fe121a66068869182e2194a62894b1871426e12387d92136528e8af94f129fd514e5478a7902822b32a12d4251a5e34341ba8b70a84b50941c0836916f150966a6836717452aa617b82f11551426e1238285284931be63782f505ee0b7c5695099a13a426c3559098a84b0a2c9fed5332a754f965a08c4f06f230da61cd53b05ea0bc4a8e8c3916760d9c6184ef380ce097a61fcb41189e0db461f4865a9465432123d3e510ca022c1234e159ae20b6c67b48cda02e3cdc1958fda848f4f94432827904c602e414585e70c0a1794aa184711c2a4ca4622861f2a8e01647798423119a1a8424d9425119e203c40d891d048e0b7c9f148cd80b24ca430f85e90c0a1f9c15e824710d643cc466891d222a18fc9f185530aaa15bc2b582f72a221aac8158a83059604c428390fd8b564c02779c0590c3e18147798c6f27c60af4a294ef385ea0bdc16f86ab2a5629fa70ac0b927ca550c145886508e60224238827904c6179c30285e527e63bccaa5950f2a2a53bc30f93fd27c62474492880f1182553c35090130936115c87e8e14a7fb53bc30f82df2a4253cc01d85271f3e112402c93fcaa2b54fc807550f9f5a0a9c80a4ef381724f94aa1828b10ca11cc30c93f304f2098c7798c6f05be554a779c0b927ca550c43284730c32022413c85eb0fb24bd4a87951507323bcc7be87b124460fe2a8ac7d92a2a07a4911555385ea0bdca908ae514fe0514a958afd0cd61c245824d019a020b7459152f3a5e62c82445c09d1115550e8be9542aaa30284063554faa8a0b3aaa5d47507e24442aa1c28b27ca219488b82790c0a1f643f18c6f057a552c99495430c2e437c3a7873f2a9b2c841798d84aa970a2c05c93e5222e31bc432808904f21f64a8785d2a2df552c8074865a2de1364432554b85663c02622cf0305664052432d3e522de11c405c828b08e618644328c44aa8f3e7c1598ef6988b449415e839b25de551c622951b05de2c74542856f1641546e5a08c690ade319a622d32905ee0bc4a8886ab14ea5314a954865a24a303421185e90bce1f9c3ef87d90fc60e3c38390472876219497a91ff011a004c00a831b2a360fc499d829f042254442b38c4505de2c7458b856d1509546e99487072a92552c5568c37175e546c05a8eeeaa970bbc1348aeb162e2a640a38f28aa930bdc1789521154229d40a08a8aa24b449417b82df05e22a7a606cc0d12ce0bd417b8aa4a2df45f4aa480b927ca0a2c60b80e122de0464113839f2a2b1f643f195150e9d45be04380e10d3e17ac3f3810d22de0e74a968217069e05d404f94a4a2df043404080870bd617943f387d90fc61d3c30b870308ea100c67080bf22dd552614591171ecf3d9c5875547807a3104432554581ca031aaa1d54505663c04aa18ef6aa8b403c7cf954384d2001aaa0d02305663c1aa9fc2a71f5554f66cc866b1b39305e60b82f505be0bc4610553b98ba54e61768d70a9df53bc81a4c17982e313c16d8c28aa6f01ac12e4ed19da209a476f53e586024f92a9ad17700f954ce178952985ea311aa63c067298d545ea2b900eaa2b1c0c20154d3808a032a630c66b18c14f9614580b927ca545c58753e581720a2c2f385e52a5209fca9994d327ca132ca7b86a122260b2407b9514a9a703f4a6982c9297154ce05c828b05e6545c6b8552985de545c62e551b8e0e2d040a28c64aa2f445c2f385e52a2e09fca8d84cb0d4253dc1649510aa433d043558f42aa370b7c17b82f50fb22b4c16495112632546691180c8aa2f0bc417b8aa6aa2b3be41538f0eaa234ca4355950d9f720a9478754f38d5653be1538fb6a9cb0394a8854d798ca0bbc58b48678c4250e4433863ca9a752c407e944f29733b841538ed2a9470acc1538ef8a5e34bc477153e5a0464ebc15982c9289e3c1a9afc7f504464d7a9d7d023054e3ec297ec7df0fb253ca7b3c2ef18b93bce97a83991efa0fea622cc37187e2d046328c45028a0c1c77982b31ecd373e3778dcea5eb0834a9082cea5e74bf46e85189835a068c2005125a24a2ab416c8adca24b0b741778c28a0272a1416e8b6299bf2bac16e8cde9f0b0ebc18e4f7d9efa084497a4f7d8fce1f8c10b92f306bd3dee68f8d0f85e62baa64acd1f05b6337a637d3e516020b6c56e4c1785da0b646774c0da9ca259c55648918d3e1f9c2359173003654a2444c89111112ad6183949891231ac43568f8491133df43558f7a910f1f643f1875690e711c42b348658fce00f40469125241112be38e816523e90a2e1458cb8874700449d7430fa3ee097a180c4d9061d0a2e145842f2a3a1f643f183010eae12bc13e808b074512bea77951886030a14a8b830087474e0ca7d950704960d9c1bc8c8c8603304460783792a310a2e05c8c95222e)) (q (ReplayFast.packedGroup 6 0x5642593c23b0472529205ec0bd168e2d440a38b26ab271b54388558fab1e304aac8cc130d2a563e65c82fd157956363d8870e92e71bfc3a7497192e625c4301558b89e61582a53c0b90cfd4bb6279911a98f74bb4668426fa94e09bc9994ac995920b9c63d554999b60b7457240ef81de085a557caaf05de0b6456f4aaf98560b745574cf386f234ba63ec5672a921582629c0a3053930b663e8c2d05b60b646294c2d99e60bb46164c7d98fa30741708cae95a736c43788d3081732b4c92b80b8ab131d840c995878f1e56164ae81c2ab071bcc69755818022006c11380ca874f1d8c1d3557f8c261d3aabed57d05da0b645af557d966a0b6c59d557baaf60bb416c8cf0aaf730ac16d8c50aaf30e041c38c30a3eb1d840c991f4a2971fb498e83e10dde452aabbd5772041484e92c9212aaef09a47cb557584e6099c7ce556d8ae22bf2569d56d15a602e455e86952ae72be416d8ad4aae329e416d8a7eaadb2b4c05c86952ada55be17982dd19d155b656980b90d2a55ae65082e718e52d165a282e71695502ea0580baaad3135c3605567875a0a6aab2c69516c14f3e0f492da95671f643f18ab295a7497c05c4ab387261d5a54ed3cf153a2acc17682d915a52ace55d82e115652a769e78a9d153e0b6c55253cfa79e0bbc17c82e318e14f3e9e782f305ba308260fc17906bd2a8655082ef05b22b32550caa105ba307aab1c3f30d0154bea9782f105be2cd2ab0c7b325b549c6a72927095332a645d74b2398d60bbc5914301aac20c045eb55618282050c69a4ac38de205147a24301828a301205ec301017a2ed2180c1410286321a05cc0b90d020c048cc8ac30171557e53e8cd0a9d353a4aaec2df05ee2b32aadc38d2ab3092c13e5557871e1d42aaacfbb054a3c4254ccbbf05de2a62a79d2ed05e253caa85cf412a1640da7eed0251e760cac7ee544d80a64df4a268076956b555416e8ce3156a339aaaacaf315ee2ad60b28ab4aaa731a41778b2097532ea4448554f9dfa0a947d34bc995320b745e4554d854a3c02aa5c2d919ed542e1958fde97832f04a84c2df05ee2b7a567c2df05ee2b3aa7cc68115871ecc9804abfaa164e622bed1910d010c06561857d060253e404595050172184c3ec87e30e9e53e4180808b0afa02e43ec87e32a9a2afc1798571162e1a04a5a85b7040a172c238856f0ace2c7255fc57d29f20c04045954d01721f643f1856f0ae2360c55f8d7eaa0f080c2c95505970e0bcc54254f98afa0c0405c86130fb21f8c5a9874f19a215bc2b88ccd157e332a66ac5b70aa115f62be8ac383920a2a2bec0b90c261f643f195050afa0bd4a84857d05fe0bd4a82830101721f643f195070ade15c456194f9157f553c3404ab7a46e1a022bec0b90c261f643f1874f2a0a0c042be82f714fe426c05c87d90fc61a042b7857115fe553ca62457daa0a33543f983012a0e2aec9c1869f157e130405c86812a962adc2be823f073209f2aa7d4b50b6e081443985caaa971f642b78571194e53e497785b708e2172a9c1cc6f270555260b98504aa0b022c180d50506020a2aaa3c20b06bd55160b294989023207c40841a78b2a163c0d391c2aa870f8c5eb457d81aa1c7420485c50fbe1a1c1108165265a227c44e88e504022464250818d0afa11fc654953b8b5a1652a82d505017209fc12586130fb21f8c3a7953aaa7f22741a3553b87320a12a82d53b28a331bc9c18ac718f351446554c199832305ca828cab05c231e2a9dc5e70bca1a8405c86152a67133c23e552baa560b7c17a8b5eaa572e1c16d8b62aa534bd410b5521a9de4f8aa8ec0532a2f53d49f15511a21a05eaa87c3b9042d02e62f680b8aa1b04cc10b514ba29622b263fc37906da31faa7fc1ad034a1412a77c91d21e64e62a71c17906b9328e265917c957f328c17f8abea9970bd457c53998c4a4e62a60c8e509454d3e10285d2956f323417f8ab69f0b04cc7c25327843e0f9c4aa52d7920a22b260ccc172a0a3062429c7d9045a10b405f81d110a5072626c81c8a2ff064c96b92f892b71f64116842d29e200f4065952d013e4c9c9044853845a1f64a7880e1264e4cea0fac56d19990726117934e838f071c0fa81c88f8f1bbc3f7885310ae25244ad8f270f2a1f1c8bf54a38ae2332aa34c599260122464488c36a7cb1ec498053278fbe1f643f194c7226145fe3558748975332241778aea9123303c17b8aa08c7718ec178917e8c772a2c17b8ba888a344942288c19158e0b8c63c428b981a538c60c94cb158d091e8dc9173059d02e63ec80b90516091c31d889127ca457c102932710ca09f42f385e50fc6017c16494c128d20982434c86905ee5092993c7d929453deea7793271ef553be17a82f721362bbc1b48ae4a7cb224431d808b0516091c9f28890a98b0bd417b8afca7cb31bc3ec87e304fa0b24a778f7d0eae1d1caa6909b85ea0bdc5814f7d9fe20a9c7d34c45834a0212571c03d2a8a00f464e82ce912318ec123828b112210bc60b82bd181a181443293291872531413895470c422b8c2388c4500b2521c879891d265254a431e4ae381c2445c08c894b187d224631d824701721f64448803d22be53c48da8946912302e414582470c7600f42f585e7181a305c0878109021a445c4488ae3294a4bd4a3a8f7d187e099613882651f392b8e88b94c529de) (q (ReplayFast.packedGroup 6 0x2e434a897d10a62d440fa82f505e203cc11780e109b223848b292531756312c043949b028622224bec85303ea03cc34a80b912fe25f45628b5125792c1605c8b5090a7214c0fa80f305e20bd45824b458ae235aa582c8e1188d214e42987d9229e2b1607981f505ea0bdcab6909a90a71f64914885292b7167c6b7485381721a5493a81f505ee0bd407987e321360a2c4bf897d160a2a4c8d9866b07de2b942018381212e15bc1cc95a315fd03ce3ec92290d2a214c0798b9290a703cc0fa82f7150103ce34a8853158a03cc8c8895b25e503ce34a8853158a10bc8cc869f1b8a17140fa8c0903920d8459089e52ab6353469792f302ca05041f980f31acd2b163ec92291589222626c8888958b07d417b88531621256e26c927290a7214c4ad87d90d2a453c2b88d9892b71a7456288e112b52b16562869510a634b2562c8530d2a1a7c5a2955b158a466411894b507e60c045d48165176e15c46024bb7870215c458b8d651b6e17140794ba98ae23522562cb452ab6214c34a869f0d0e2b1498085ab1a8e102438e81651b5e1fb45fd821b1b1e2c3c6d385c501aa47d2562c3011b9e2b125a2c8530d2a3d9c0fa4ac582b62aae3878f4492df19ac698496d8b6e4c02429c7d912da53c44b78aab0d3a1f645628853164713648bc496f8fb225b4a78896f155723841cd496f8fb225b434e8ac512b713644ad916492db07d417b87d912da453c2b88b0892db46641e3869503ea25b4aad886905ee15c498094f9155625bc54a4aab846252d4584496f85ee2b9c2cc82f7028225bc2d58b130f8f050410d82f70f8e070c0c98b0c92df2c6c0ad870f0cd61bbc7c4496d83ea0bdc1788695017225bc4b691b3085e0e6c0fa82f705e215c42b7882925da2aaa51cd1911305252e164894a92b7256c8bc497d947225f41798a3694730bd417b897492ff2c8c51c82f312fd2c8e17a82f712ed2ac61cd915e955325bc17b89da953308ec11c823d2609224644882f1175118ee31d8a9893cb53ccaa9497196460bc417b8ab090532aa4a6b41f58172279441481f512e21a3c26d8ee525fa1b020fac82903ea2edc4b84ab387be46724b8c0b913ca20a40fa8ab312e21a3c26b8ee5168a1b02ab5cce108e92ede26d808b176e1b02a51c367191925c641486910d1e02e44b8959e83eb07240fa52fd8e0a1a0a5a2c6fd0d0507d641481f524be2a72564c043019520a64148cb8958f55ac55e49e593ca20a45a981f5158e495c5a24ac793ca20a492f8b5293cb07d44f2882919a22b1c92b8ac8958f2794414925f19a127963ec89e5229e279496494a293e717c42fb86a093cb56acad689e524ae279405c87d9158e16dc4f992fd12e127ce2db87d913e227cc8f492fd8e0231e697e86b90b952b1e05c89e78d1e135cad349e5905207d43ec8c7924522b1a4b8c6910d1e07d405c897113ce0b9c4f249e78d221a3c0fa80b912e247a417389e6ab5b56ac0fa81c90ae2329463a82e7158156ae3ec82312b5647bcad59199078e08c441487d924be2efc6698c89043605042e785990b56333c0c9876112bb070c4ae8f26ab5708c487b94a39052528aad4c2050ac92ede08b92c708f92ed65db8bb5079a32025dbc3df07922edaad3c6830d8156860d4829cab0f084408d4b45968a29da564cac9195903ce1e980f289e713cc2b25585840610b2a93c5a12b0d53b62b0853908f153ae3829472a98311842b0547f8326561497c48298fb248a441452758ca219f2662c08b050532ae32d944e9927456c88d4bb385d22eca63bcc7505d23292636cc8305d231b25a8c6510cfd2b161c694f090531a8c0fa938308a22acc0fa8829178125ce230958a905320a40fa87d90d464e0c21794e923320f1c1b082312a4e453c4b985cf043605042cc85b70b5653b43e381c3032631dc1758ac4951b1a6ca3f482983ea1a8c2289383265e20a24b9cbb305d62a32414c1f51052549c2b88bc0905331d41758ac083eb2d444708695105202e45a881f516a61a544fd89fd23661f643f189730d2a2b1c34f8cc501aa27ec4fe91b32a061a7c34a8cc50b8a1f6434387e32b4613cc2b28c930ac20814204871d08aa173c2e994b50b5612fc6698ccf09461fb43b0927483eb1a544148ac719962d4c414869503ea20a434a8b5129d64cbc65587e3017227ec4fe91b319120de40a282250d3e331406a87d90d0e568464981652b4e062c07e874f0dfa1b546698561263a1154a6088b2ab4f1f8c64487d9109222bc9b08cd30dfa1d3aa75c69510522d4c34a88290ae23342414cb5111c22d44414932f29d5569600c80270195526e3f3949aa6a70fb45dc532f84624cda414cb5111c220a295ed35325f9238626c92bc905353ac5a6869523322d44aad842f06c220a42b78cb5157a1a548cc8b512ab610bc1b088290d3e32c43ec91990fc656743f993010b320f1c5a8842f06c208c4aad80b90fbe5694a5a914f0802323c0b295a72366562c279845528f2238446f889d1292250ca4c83050dc632f437287950d564cbaad3c23b047208f497a83c4ab4b15c465955a3849605e488d86e106bd5686125839129c5567e4f889f30c05567621f843b0ac14f4e0458284a72f4f4c9cb559b82f20d7c88d9599847a10fc3708602a4830814920497392e63342acbc313078156561ca8752ab2311ac23c4b518392) (ReplayFast.packedGroup 6 0x1f7c3ea86bea0e31f543ee874e9afb42a48384d519006174a0a8c8010d89052e0a880050295314602986ab0c0e09cca8b41bd837206f47a94be997d235441ed8d7c985730ac1748c50a94300cca5055d18c1652f2ae7c60f297925a616f8968a1c321948704ab98cb62ae2ae6c6b92b613d660f28f589527088454944f38e5613caa9dc76f2a7555161ba9544ab171cacac552698d1a49a2a5dc035297554de4019228a9c71ccca71549b8c5e54da989c3f526253456a4d8d14ab7b0e0c65055adab5a5734ade8d72ab9b0e141c48b80ab9719b4ae4d1270885571e11785d0ab8b043c23a55c38e861d1c84855bd87062e52acfc10f0d813d2e7a590009837306c81150c5ab3e14942938f649e9743147a555bb976a32827a5d5bb1dfd34866908f4b0a4e14347c04f87ab7a3e1a912d2250831568e02f95a2ab83082c2c955bf921a22f285ecd6b07c62fd27c3d0bd0a363e1aadec5190a623cf27a6c611007614c47a686faaa5354a47b2852b1ea954a6297852d21053b4626d81169677087c61d4115845e134c08a48799da221e259acb4116760ba459a4c3baa52554a55cc6291571306e78382ad1f61304659e8c4706da30ea599cc1116660e1c60d55bb855a0ad47d455b98c4e12b435055b7a47a54a649e952892d702644b54bbd994a2ef41e68c9aab6b058472a55b39df63cb40dc8fccab6318545a855af9e1a09b477b5575857e515a768d5751da156b659e957918bd56ae019818323811b8e3f387df0fc600b437191b2ab4f183c3059034ab4718a412e55a1806a4632a2bc26d28ad567e84185291ea93d660218537241521e676a88791f19365e7ac8f5f1eaa365c7ae4cdd802a3372acccedb1ffe09b47c84c2585b63092ac3c7e328e555c604e80caaa6b0b245d440cd8962033285fc953006a54d2857d0bf2172143c85750bf8a1a149485f5273847a49caab6c03b0a624632676c6e119d9430e8618fc0aacb21940fa50c3a1863f42828c2a9218a41429cbd39716954a3e43f928eaa474e5ca918b54aac30f5c6a7555f802e00940654f7f9efe14647bb46e382621b8aaa9c7f7084154a63fb86b4a9e71fdc35954e9927a48f2a6bd15d2b42471aa4dc43b087211e2a4cc1370a9951ae3b081930b3e16029f0c43f003210e4015919d82ae15228a9c61328d5229e1e99153114e4672254c659095212421d4d49903f60ea29dcc5af24454e3e386854c84930164124538386920a12922c5a124894c1610285cea5fb16dc3dc52f387a60f545f8524f8b5e493a444c3ed1111256e4ad8d74a5830a141a7827ea57b135c2e552818b6e1eea549c22304362a4a939d0a3005947369fa9140a1a311849774cfd8ade2b6a676c1370a092c0e2d687b4950f33b45438b03070229fa543c37906f62a1a676cd2f15ca0e1c53d4af595ea4ee41c3837515dd2bd65818a8706da2bd258dc6ef0de22c6a575c5b925012b365758acc963b4e3c17f82eb19b52bae57582e915c92bfe67b82e71ae12b6e58e8aff15b52c7658e82eb05ce360a58ecced05fe33f257fcaff05d22c7267fd27321a236141738cfea1a343448e65273a4e62c825b1cb6327c229fc1748a7896c72e1c54282e716c549ce8688b0292e71f8c4b98a8ca3eb04b42a351efa2b650ac2a45165802e0094062512b8b1e06ba871c6130cf5428e3f38c45825e54320d4c1a91889428611780e309a6046220ec7f70839425e1ad827906bd3e263fa841c9ecf05941a14dc58e221ed26dbc62708d5361e85186ab2141355636b831a97af2f5c6aa4d6789ea1592150c65b054101b600f801b002209440ba806c9aab361c5f783db1aa9359644a88ac97cb0f241ef83e117c93536102958692eb1b5c4ba4d15a1c6189c23c4be38c1e53625ebcbe317ae0f3468a4be387be0f245f14c0b87be0f846054d498fce1f7c3ec8ac49a8f196424a4c798fce312e04e809b042d302699d80c897831f9c16482cb2a512ede8c880c890a71f9c4298c5322552eae09983af062d2ea632d829c95bf038460c4ad9814e085a562d1cf04c12ad60e580ca951f2d8416f8b9293cf080c96040f38fb248a4079497f887e10e42a34977a64209824bad5990a9922963478682837f3fec1518fb081e706fc0fa80f305ba2a02079c0f3037e29e40fa82f72aca2d8a1d2d57105ba0bcc5af41bf92fe03cc0fa81bf074a22941798ce8914b0e940798ad4874b07d407981bf039231bc05c82dd05b625d44bb91e90fb255b438085b718f107260e48adf05e633c20e4c2dd05b62c0a0dfc0f3039206fc1d2955e837f25fc8c8919901e60fcc0fa81c9085e0f1c0df83a5a332135cab09568837f0d842288cdf17920e3410d8141156a227c44d8857114a06fc16e8af715e60a240c88307074906fe6738add032202d40df497f8172279c0fa897f05ba0724587497f839203cc05c89e719ed25760c9820091131d842cf819312b91f1e79582a71e85072607981c90f8d214e32d829a8f8f07d417b82df0d464e0c5e087c70ae24c042db8ad88f8f07d416f82f70d464e0c21794e906c246641e38ae10ae24c0456c85990b7216ac3e38a8e81e707d434a80f310a622245c382f305da2a144708b409113214c07981f505e20bd417b8b3b11c229fa429c1c90d2a214c0fa888912fb0bcc58748898d2a03cc6b888538fb2214c4be822f23de))))) (q (q (q (ReplayFast.packedGroup 6 0x397c53385290a1e47e47104a679cbe447c47d88f32c82393a4b9cebf0a1e58d2486ce5f022a1aa42e284c311de240488f85211ca6397c30481150d52171426188eb12561cfc47889250c72176cb21965711de24043368785121a447c29085092bd2391c2e085c30b0a367c8fc966e921b447c29485210a123a7c70c95131d21120e2e285c1090523fe2908e9e89ef4eac6f04115acbe396c08a84f7258e37ba27bce5f0a1213dc2cc927c89ef397c28484f72bd211bc02084390b8a170425f873f223e23ec47e880f2c2225049d5853b1bf2386c9d28e85047a04dc37088ff2cce296a47fca8d096a12ec05080eb005913de28484392bd2397c25f873f223e23ec479964109ee152c6ff9611008e25ccb31890d08ca118423188ff0c061dcc8ab858f025202a4016490d94b6450c2c785910fba082c2b244f79cbe142488f88fb101e4eac39f84392bd212fc29d84f72cd237e227bc439008a11ec486897309f213dc2788a5b08ca2a34b17802c94b717142e18dbd14b3200c2e549738b8a17048ac85cb0fb2200c9a58dc0921b17142e088ff08c213c452d48ff8b8a170c52c908314cd0456b2f8e5b022a10e4af48e5f008247cc237850911fe24344b985332c47593cb08c80f11e64eacb208ea892e71314755490dabd217142e085c3097e16642a5890d149636346cf89732c221732486c5c50b8613dc2788a471b161734546961091ff57a402091f30a1211bc72f84bf23f214ecb1a96232cc62434b208ea9098b4eacb18911e822b597c72d95e91cbe171425f811523f24774284853b2c6a588cb31890d2c82379407c911f098a23b647688feacc7194c32a858eac6b598c75f55d9ac6a590208ad65f1cb6599472f95d9022a142493ed11f0a1223ec47996411c9e14cc7294115acbe396cb3295d9015e397c3e585c50b8207e42e184bf2cde36546c58d9f022a45f4b368b0b1ada16bc2d680fb17ee36941f3927cacdf17142e084611b123634b3685ad1b261bb4b298d90acdb14a471155d9887257a472f85c50b8612fc2cc96690a423654aec8d88acd317142e085c30a9659a45238d8b1b3e172c23184f725b259ae32a8602acd317142e084612ccf13c46c65665897e11eab2fd65f1c7d598eb2088f511fa447ab30c0392c522344223565f9cbe590e3049642acbb17142e080990c9e1222b2dc5ef0cfd59663fe85ca921712044859638acaf171424084c32c8b23ac46955e9ac8a185425f86c12bd1595640095eaaca7200caf555e99cae397c39f96452ca61aa42e285c3097e36846c78dad1dca57a2b29c6151cb559464808922a23f170c88f564f8b8623ec88f54498c3e4eac39f880f289159364628486ac9716bca495645ac8a38fab24c5c50d52130ab23c8bf0885120e464880f11aa22e42418003088d591672f8e570c0a590e2e185250e7e110ca078572ac5317142e0962899af22fc480962c8a6f14dc66b56398b8258e290ac51908924854b20c5c10b861b2c273563f821a520ab1ec0a1005958ee04f802cac731e0c2d156378b86060c28885752c4e58d647988faac673a2cb1356319202232ab17c09b014212e2240c5c50b82192c240562d830615d29d5c5c50b864eaab15c9010ae958a604a8482ac4f17042e1812309d1242e462890aac4b04b401656238b8a17042e18d8d1b3e173423082050ac5588640385caa723014c22c490d8b8a170447a88f711d6243426193910b45587e3ff8428ac3b07d416a887c890f192c243561b88221ca43f456198e2e1f8c1a39617847e0b52afac2f32be9585634a815089bb13743625613815639329a5d34b0b99584610384baac1f02e4362560d802e0094063560ba1a60982b04c43f09ea47c297fc3b525fd3f6679a832b1fb1580634a910f2c020b42532c6db0631284e5098a6514e21bc450d4a13ab06298c3778a12ac0f0b4486e80e904bd560e37695828db31b7436c87e8ac0b367469386ef1b35580e26b86c4ac03039414f55ff860e229aafec21b043a2a02369c6d30da21fa2afdc21d07de02d40e255f98ee20f12afbc7610b361e2aafac2252be70f9420f55f182a605548f8521781b6485aaf7c7250e46180a35ac68909821ad2af0c2252bc157b62db85caabd71c9c3a755e98e4e579e230918b2bcb084425d51199c8a446470355e3844a01d417c95e1a4760412aefc2ff2aa5577626886932bb7201c36255d988c211ea73cc80529e139ce3fc87b49ce339cc73c8e710a3e326aaebc6fd28e501f629c91f280f71c9c2b3400180fa000403d50839006308626585ca953f2a7c6148aad05ce313a58ed08f0a3e420a135cfbf1f9e09ac7c64acd8c561fa23b6c5e70bee1db2552cb1d15992a7e55282ff05d22a7a552cc2105d62a926e2c8030b9d1db63b68dc4a9f74d6401691f100be0b52a36c55128da1522a62c225083d429e379859b214d35fe91d81029aa753ec6444b178daa13fa57ecafd1afe0bfc1798cca95fb2c5c57e4d1396420bcc6684c9b9aa6344c64383c91935344e1ee83cb1a25354e6528d531a352c5e58b82f5158135fe65294c51afd54a6656909b1b09495692a81069a1f343c68f82f715c9343e17a8d0ea79b54a483f908f0a623d7a9aec6372819322e2f293cc990313049ae46f999021be4645517f843a0fbc05a917eabab0f843f893ed2639574e32e8490aa2f) (ReplayFast.packedGroup 6 0xf5639b92aa86d30f541b44773900a1dca9a5c29925b3028c56c52d3871e1ca43ab4ad3ac0a560c56952d1946a28c40164995932a26440164cf3a5a233cc5ca52d186f60e1c5b652b78caa125a375c2e10dd549f65c08d3b06ce3462933d511042d496e2fd85ed0d050ad615a8efc9ac3358465e83cf193135861f283cb1ac136ce6d99396a48f08ec87089f4a48b08aca4985b91aa2234a6d1d53d1965234e91388d31b4615b45ca48d38ad6234a913cb8d1b2a15bc6cd52158bf617b433d4f898bf217ac33d42459942091465d4e91a23643a2742d2ef2936538a72fc37b07c21bbc19c4dff90020e443ab4dc1882205c4a868dbf8e520d6a6ddd1e90d7d36ce20a95229b3f44346bbc03f02b91bae1b58241207906f63268672837706f477881bb1e351ba62ef85dd0dd618e437386e92b951bae2ef89251242230449684430dd619b2417c82f02992fb62aa937c9127010c9ed47638c2a4e7a1d4cb41175e050461b436986d20c1c3b186ef0752224c19b489990121afa1d4c89911460ea25ccc1a3045616bc0f74a5b8b3a4b42385c7270ac11c1e38386ff0c051a5e209869d0fd1114e8f486c48643369430b85cd0b96080c4018bed0daa14e43854115822a114c5cd4115897e45f422981150dca1f2c2e281ff03f21f146d286971732080c52d8bed064213c46cf4a5b88a6045437287cb0b8a07fc0fc87c514b52e6634b8115097e36948be84530dca1f2c2e281ff03f21f142e68a5b8b56367a34bc4bf08a61714b258bf2864312fc6d2917d08a6045437287cb0b8a07fc0fc87c50b8635dc6df8b9907ce1a5c6d985ab0b96296c4038387064236ea6d2c7fd0b5a172a6cfcd691b262e2c34b8d8897db164c3ea85ca94cf00f4b1e47cf8bee1c4a3c6d1e902a1114e3e7845310161ff440385c314ce2fb46d08d6d1b4a1e342d588d31b291e3608a86e50f9607e43e285c3097e524c5c78bf7070e0f9c190c3210f1a3e225f6ca6708a6200c2e18da297ab08b421347cf94ce3702190c1150dca1f3c0fc87c50d521ab41904a6794ce114a4bfc22f0b99107e93b841e8ee70e3c215448b8ee6180c245859488a7499c4bf84530b563702229c97f08a649f24bfc4bf0ba60814103924291db08242e948d38ae22e3a234c1ad1b7a140c234469b835a11a63bd83c088a7114c2e085c3097e45f42e592511b3e166422985c30b5a25fc5c78453022a1b943e581ff03f21f142e1846917da57545ea44698dca11a41f683e71a391a5e1f3846888a712fc953845286431084190874888d31684969924488a7045425f845308d21a5c36a84611bfd1a5e3f1850908c231f2234c4bf08d113ee21e86132cd5114e25f845308d3118425d4453822a12fc229861709f612c423a4453822a12fc23486d50fc6567434b869b08a6180a27dc4fb11a6120472348d391a623acb248e5689f704543098e5a88d31f8c6ff856509623a12229c509002e47cc25f92b6822b12fc72f95e908a6045474885d3040e23b42349215248d11a647684bf1d22174c1048207040a114c2e585ab022a57a45228a4308d2489c3f18a8d09f61592913c7730fd212e4395848b0c0523b622984bf1d22172c2d585c51b1212fc74884530b9616b408a8e5f0b8a57ac4764e91897e114c08a87d7244e3a442e28d891d221ff44018e5f0b8a23b2913c5ab01ea08142e64e91822a299e25f86ed8fb21f5caf344698be217d42348e90822b170c37681151006368a08ac5c50b86362c22984bf0b9616ac2e18d95097e174c10384530b964944913917d022a57a472f85c314ce496c82490f909721a4c56d81ff03f2170c6b68bf7171e0f9c94292b12489496e8fc926494cf12fc22985cb0b5a25fe2e18da48ddb114caf48e5f0b8a170c25f8a6712fe1bb492d85cb0ba616b41038dbf242a12e292dce5f12fe1bb42e187fd1b49485690a904892ff17142e18d8b14ce114caf485c3097e49f42d5897f0b96173496c8203040e122c8ab84bb148e496a93ec5c31b29299e39b84531cbe170c25f87d90b9616b42d58a66a4cb14a471252158a1247cc02385212cda1614294850f1c41447e02391f2a0931494290850f1d3e161474e4eab80265102247c4f12b164c8c2b187dd0e5e082c3428603091e165a748ca8d096a12ec24582112092180a742c20b042251f42cb4dff8ac6158410887e30975114e2298dc09b87354439395a888a717142e08d8d1b86114ca604dc388a612fc3eb85d3040a158c2308b9b8b8a2e6a229c4531b8317042e18d9e9b6b1ff4af644538b8a12fc72f845308c22e6e2e08d8c88a7114c5cd85cd0a6611d25cdc5c50b82081410385670fc612ec6c644538b8a17042298205040e159c03d87e3097636d46e085711735114e6a885d30fae1f643fe85672bca17142e084531b6936f60d6926494cf368c6d286ed1b29114e2e285c108a51dce3b987770c0525ce07184ba921b184490a48ef802e00a40ac48ed9b261bb46c844539b821bb46e141159cbe0454b2186a90c1257a425f88ed2cae2434477897328923a5c752853308a6010423d48ef8d52171426188ef121e1484b1c49738c125124755490d91da397cb218dff121a299c4b9490d8a42588a476ce5f022a590c35485c50b8624346ff8dbd12e61cfc29084c311da15ca6ffc5c31d3a1cfc28795d90ae536f64868a67abd2)) (q (ReplayFast.packedGroup 6 0x3e6c19d8007057e3ed2001c3370a4a149c28686470ce2023c06b860b0d621784374918700060a3477b8f111e123bbc3108673166e18f478285792c9a2472146c3370a4e14342848671011e035c19d87810c9a0a9c9c9892921fe43cc1468f991eb23ca23c0d0cd1e551ba645d8c9710260a9c31e86211dee0cec7c5467181ae191c35883370c16023c7cf86210c7a249446094bd1e1e0cec7dc82bf000d191e06b833708e2408c305808f08e21aac7cb86210c7a247449290ff21e623041468fb1067652f478345e18d56182c1598c97297913b6315872708d50a36153828c866f11bc807846f066e0acca8a846f1e020cee11d8061087600f4b1d433781ae1aac3038471011e11bc19b86210c7a249449088f1125a13b411d9007067638dc80244ed811e035c35583370c0e188431e891d21fe43cc146846f1f550a3615f864d290e002c146433b88de11c480380610876299c78093f901f63eac263849b0ce90cde2378f9281af11c4360911701ae32e20a4c4710d8211bc030843b201a445c06b850d0a4e40a47a089fb020d035e81a806108760a9c9948fb7007a1782047c47108de018421d808f0d8255dc67795a722661ab406b8149088622f4496833700760cec276803d010e357478644eda266569c27682a726523edc2f0c09f047600b2276d3f127f22c047db823b015600b2252c46b0bde126219dc01508de33bc2389577011e44ccad380d70292110c45d88eb0d5a098c0309666866f11bc67784712aee023c89995a701ae052422188bb11d61ab413180612cd23d020a4c5090a1a149c81483371e81035e13484712aee11bc677808f2b4e44cc3748fa11c521ab408a80d71f220ac419d84431172230c45d88bd11e62114409892d0cde19c471b85db0bbe1924323877f0f021e2431c8f9b0e6e1cec387895f0a6a150c4828f991e52048c27584ed007615bc4a881488677142428685271f323ca419bc12d1aed035e134846f19de035c28485270a3e3ca4a898f9a81af0f1c238957708de33bc04795a722661ba41348e2904e21ab43608455088640bc69688bd125a22ec4758813117210c408a866f1c6e176c2f086490c8e18e43a2873b0fa6257c471889506760cdc01d81210986035c252502f88de33bc2389577011e44ccad38443117623ac35696648dd309a40c386ad00c210ec292873f0dd2110c45f88bb117a24c440988eb125a510c37a8639205e3e6c3bf85db0c363e449c982ef05660a9c2638ef71f16126c01e81e9013e08ec2359111080200b44a3817302124a82899d03504d23e7a817c2b12265023e237808f19de143428f8525235209a4814902f0b6a40da8d4cfa11f3216d47cd46e390023b94362408f84c611c4030808f007a1b8c046810d0b9a1ecc8d446e3acd609a404786e31f6e0afc7ff82a303ea0b4463946e3807a018421d823b259a027c789802d0dc659b40d2967105aa471c05c831523651b8e21d8061007a08ec04f8f13259a11c44a383ad2c3a59c416a87af01721b8ab0ed2cd01c244dc2e6408facd609a42378cef08e255dc786803901f6111446188bb106623ac7408fb709920bec17880b72c4a023c43e80e12c393a061528e80ace30b54887966f817249d2b35c46f19de3e743058443118622ec41988eb08e255dc7ce86b12cca3e7423895770d6211bc677966b1f1659bc77b803901f602dc2638095093619d4580566f8476018421d803d259a027cb0e802d2cdb03849fd566b88de33bc238957704c601847408ef7007a59ac078808cacd73e7435884c89d0300e47405669807e599e04680f10991599617784c8ac63150ca8950198cae58c2740c0fb1d013e56086808c99df3e4c134900c960340641348f9492af09a478642f992ae0be417182e116010be656e82f919dd598ea4b80c689fb10ec233817309f9597e305800689fb159427e8602acaf00e4b27c60b0c4253527c7cf8f04d23fba956c6c101e64ab434156499826328417c8abcac873fb40838f30ac7b3fbc39f8ff2992f22ec45e8813125a325c31e56358fae1f8c3625631a86e0a6c05182d4ac5f525ca7d5625a2fa2aeab11c7ad21c55846a9b808cac0b1a4c6db55ed900657a639387568f6f1fe43db95e78fba51caae9c0e105a94e2e0ad8f5e89ab038c34984d50971414639385649e27195ca3a478b89b65852359c78b232a1aca5bdc3c71e262dec82851cb878e53448e58fd0983f1ccc60f51fba716375a748ce91237143d68fd937c8ce714d43394a5bac26486424944abac56232a052c0a50956124a4aec5af02b51f262c495d28ce71b54270c5850a09128627087c914b50bfe06a821f080a1714aef940d1166257445889371166239441e82ff0fee089435a868901aa181c25081030c9602d4058867321ea121a92ac22507c602d492a47cf8bce1f3a8d3d1a70e192f7e29f958c979b2f345f292f317bd57962c28b36a9b3014407b94d8ab9717a433d55a985fe1304adb553d8c2619faa91c1790e66448c1af824b073d544629f950d8c2e47ca1d7c55f08d507de1d7831e820f00fcb124101820207dc08354c18812059442f4f658a4614847b2547d8fe2064c2cf8bc499030354640521d81aa4874a3c5449873e0d72a20c80908514f6e1958fd2a74b2024a78539f89b61b0a9cbc0e1294a437410b869d1de54aae2f285f10e25) (q (ReplayFast.packedGroup 6 0x2cd4043800718ce34fe69f8c1898cf2d0463489d7087608b43ff94f102320e6c9a1856f12be319a59ad257099311c426480f32bb5001e003833b02122cd46849257183130ae8c792a30d012cd607982d48f0311c48be833b0d4634fc19d808f1856352c1cf86a30676023c59a8e850ade1e026a5c47106e60e747f586b11fdd34fe14580f32ba534de23387332b350cee238833b293634dc9578d09051534dea4d8471192e33fe34a95da992f1a040014c7b8daa1c4a63cc2c7254250da4f2c9e518f5319660982f3188d309e8d986030cae4372605c3532a1d2cc61808b31028e2dc219dc43b00c211c411c93b5010e022c874949b01c20cec5b1c19d044e085c08c80bf02e90cee045949b01c211c4a9b822f01e6046491c8cdd06752c06394934495b71fe43ab4aa5a9d61a024bec6510cae48e2001c471222e11c43608003197124860f2949289fb4b946a38b00899345f414541718bce4da20a4d2ff084a1fa2003c0612421000e23884c9275e550419d93fb08e213249d79541067605c400384130292038408680030c5e531c10b8131034a4b8474844c982e2001c20981491aee11c4030843b0992021c07080030c5e531c27e869f25c212e490c80ab005a0694b1f90a089fb001c26480e1000618bc0a48171298e021c6bb84710d82018421d84fd005a25f419d917926521ac44908c5c92fb48e4432810d18f113f60b88007099203840018e91082608bc0984003800e35dc030800325ca0b543f18db70d3202e427e44c988e21b040b8917d181905c668484710116445c360897d1ae1001e238911702921324001801508e201840b88007011a45f4a9b839c800f11c4360808b16c63424003433782e604c464b85d2800f052404584710d820cdc56d817107320524264800302e611c43608d671a7e3ca4096830108de344c0038f40866f022c0a484710d822a941c98336954b022c23886c1154a2d8e8be8b62954b15bc8be8cfe82e30524264800308e21b044af817101160e341c88c2682e305242648003011e11c4360806102e1257e60f8671826e446a0b8c171002a19c409b911b2c22546a338c35f183e1ca4a8d44c984f2526a0a4c4710d8234244af8149011613245b18cff154a0e0484c83368993052413e8471049613240a4827d0496257c6848b690ce2052404584710d824fec6c34671829209f4125808912be34246bb84710d82018421d802d01e6525c5b48c39213232e2264cf7121310526238814908c2132474890e9224604dca4d895f1a121b048ad828b1aee018421d8087005a0a440799238899305244af8d0908e20184047800329c6005404681730d820dcc84c8c690ce215c4632414992be34246bb84710d82018421d8149011e000c13e801500461324935862b08d64b9460c4b018cea0b42264c6c106e64264a8d414988e246e40a490f91c52526a0a4d1b91602526c90c80ab093635dc2378d1308e2018421d8c0b029242647f38feb098623ac45d8443116e1434b21414984e211c488b902108de403468984c311d622ec22184c90291302e4af84710d82445ca8d4b01847e257c68484710d82022c714824b1ee242644a88b010ade302c69b4b01950a2e1c1798b00981715bc2b88d4b1b06372c9af931f1b6a302a7b8c95f1a122da2714c08b12be342423886c1184d257e4af84711c5202240459117110e34243609663066d3ca6401925092bf11c488b86c112be361e61c8cb892bf38a4238808b222e361c68486c10af2092c19b45798af2257c1b683671a3d38a66c388871dda43a4401961a9b0f09f4001801500c258426bbc2390052000a6b3c17320a135763ab87f90e25355e36a85049a7f1c9c6b344c9a97a110c45b8f0d0a1a3d042648f592051344ead3900f0c0e4032686c6fd0e06180a684c47122f933f6a4b884e993f20149694c6598ca48a427a8c978fae1592626c22f0231309e67f8cfd16c52c064a88affaa062d4a4afcb7106c62e1a4a8d5291a26426c64f492992523dc42928f729253149c294909e924354e465c48f187da355a45ed0a91b0d1e066338c2705d23132374c7270e660e6a323c7ff1a1115e66868b7906f234fa1d4cf790a423dda19bcaff161d0a3614e829901af197c1e04007800611c4360808f08de0a3419b80d7000e0ea4a5e40d78a1a149c80f812d1e75001e19b80d7088e00ec26480071e861434096902a800f00ec28480230a1a14942bc812d1e523bbc7a28621000e1b5431e82bd057e2484795892d0c8e0ac414e8f330bce50c2338c08b1681191e9c98e370c8a4ea479c45799e7a4e1c78444c98a1a147c813812d1e7d0cde80790071f26188431e8925124223c449683371e021324805852323a604b479a44c99c7a008c26482b11fea251c87d81e91e6a213c288810902624022264d3931c6e191480291430936130a19bc0fb09910a36047847108de0cdc14680fb0af23e4c310863d0bc3249447884c88af3110c1d4c5e111763e7c4099500866f401c7cb84430c424e72146c0030046005423886c1011e11bc06b84431f263c04310863d124a23c489d84c881af053c01180151176204c31e86211f3e3bdc64b82a705623e2c7c8894721f63ca42e681e92222022c1d44003811e035c19b860b0c8e1ac433885e10dd2110c04780d7066e191c33885e10c161ac428f80031e16) (ReplayFast.packedGroup 6 0x277a21ec021087a48dc7cb854f132e15ac4ce454f8ada271a21ec021267d04d62bb940f0889009e3fb82e90d6d0086010802713aa294c2cc95370af6132c4c5816713b616e42db85ab14ae26dc528897b2bfa293451f87ef0ec2064c4c180d50c021014205854e804f10e421d84d708e900865248e29004227445294021939a00ac01080270032265409a821b087656743f1843d087e158c10884bd04161f742cb8409040a1f5c7148a53149a28fc52b85c103261fb43b090f7245229444bd898301aa12ba4e6c02b0042009c00c85b7132a273452249eb87ce4bec958931c93c720148fe49df9316276e2b68a4493ab15bc4c5491ba75a5312300c5c10402217448d89050c0127464c589d10b7226da4e8c571148904d621d843f026a287a4e6ce290ae2294a0e1c21f0326070a4e5c7610fe21e3a4e4c7291399271e2b78a6293870bcc05a8bc4937b1ca41ac49b983420ef2277c5c30b8213ba4d5cd1717c926a6402842893471ca46ff49538c1e254a2a7c54f140d262e0158021004e00644ca49838d161a245038e91147d189689c844884931894124477385e64952135c26504d518062ab85808af710e421d84748a9f1dcc2a78f2f2b4a2c8a2a7c773146a089c07085fd005617ac01385f9087210fc8c889831b6e4cec2bd831b0c02268499b829f0e1a48d491c87d901e647f47c9854e8af7260c6db91910bfa17ac01385f9087210fcaad8c6b0e1a262c1f8829f246a48e47c980f30a9f153c509857a93170384013933b044e00842fc85f3085a109c3ec8d632472268414f49839306556c11380e10042009c2fc85f32676262c91c829f07e226846b184269317089c3f187d90fbe53c48fe834f03aa44c24c1c0e10bfa00ac01385f90be60c6c99d89a1053e48e43ec94f123fa51640f481f28ee728d47cd89f70ee6497c4c5898293430fc46c3498b8bfa17ac2dc85bb0e2629144c58f8914a23f8c21c843f215d262e7c48439087e280c4fe89f91f3242ba4c1c33d004217cc4c1825f1316268a4c1c5fd005617ac21c8019087e10bc1c989bd1306055c2b889b90b6e4e3a4c5d1db10f126263f989888ee727dc51a87731f35262606a84c10d120bf431b91de8ee717ac01385f90ee626a44c189ab131607a41f8829f13a226224c6c35104bd262e2fe85eb131226341c789a11316267438683eb0dde400a4d5c2290bd617e4a5b867d004e17e478a81e907e20a7c8708988935328e43b9c97b0ee6271c4e191db139226a41c789aa935329844d489a300ea0df476c49c9a32226f24e3c773087610fc4d58135232228424d5d19113551dce4bd85fd0bd6271c3b987370e1a272c37789c92ab626ac4f683eb13aa4a4483d82f7144127562f580270bf207a41f8829f13a31a0c87049c987021cdc8ed89d113920e6c03a8ed893a310ec21f813513a201d44ea49d18dde3b8a4e5c43b087e289c09a8a6a8ee7271c4bd89c323b61dcc51389e314e201d41be89ea9387556c4d58a23130308a499b4773938e25ec2cc8e9123b6277c03a898113a2268c4e189c9071e1dcc11483eb296e0fc455489db139613043f786891fb23e824efc5eb0bf227fc4d189c313be2724114838f296e19f47f389da93ff0df44ff82ef1da927fe4f689ff13d70e3c76c49c78bd625ec2fc843b087e26a450d89eb141208a409a955b142a476c4e380750ade34bc1c794b70cfa285c7f3c66b1dc129ae2b78a6a942315bc4dd49f7946a28444fb49d58ade2752791c1650812497497d49f793ee3c8c40485eb0bf2487a791c97b016a06c40138019018617ac2fc867d14a20bdc7918fe38cd6295a508ca351f3625ec748925f13ee294405a85ad043a166417b8a4d147e064c06a84c1020620dc42881c507d228427ecd19528f53e8633593549f374c0451a4f938bd6009c2fc83f103c60a7c7c94f998cd627da7cbc5fd0bd610e421f870d0a8d3e4e33e90e113ed298611483f7238915ee21c843d087e4f34842908f211615ec5304f8f85de02d477d4f739012480a7b8c7ff07e656148e34f2f80560084013801925a13a4634f843b087a03b425e4e85841608140f74e298e4e56726e5c807257936de0d192e68f7f03b43df4d87a1b247f26c1c38f0e520d6c10291609aef17942f88dba8dbb1b7427f4d4b882e3bf269bc2ef05da2be268bc3e717992f965e68be51a2d34266848f4506523cba684c32706663f8a633d1091e6516363f4858d18cd325e3098c2698d708b48b04c699ffe09a47c84c678db21412627d189076e468261bc80724452cd66398c1305ca32e24e6c8030ead271660f839492af02a424c426584ca3e3a34bc9571ded0cee7ec9010811f08bc6a8400793ae271417489cc8007000c0038697100211c436287e30e9e184c328843b0676023c34186910ca2273c68646978d2e306434b8c97000e000c238806123221144043822d231e1ebca3987e309da038c25c922f02311a5e0038c970ff20cec001806108764b9427694732bae184c3cb87af166a463c216808d040e005c34b8c26966b000c003806106764b9414580e105aa1f8c3ec8651110e36dc3a786131a6e0e523c0c43b08ce4f7482844c98ca2194c3f440079a120cec0478781166a313c59a87810676023c634847109922d040038c6b0006199461b914b045e16642e6400788e20cec04784c90f02)))) (q (q (ReplayFast.packedGroup 6 0x645b14bc18032325a591c0191a192ace00c8d769553006497441078032041a383c0190e0d299e00c8a6689170064245448f8032123a54fc0191b75114e00c845295330064a7d4a8d803257c21d5c0190755067600c819c94fb0064af74a71803249ca0d4c019035101b600c806c94df00645464a6d80324d0a535c01922a929a600c91b294c700649524a6180324b120d5c0190355297e00c91e894af00648644a5380324612526c0192251291e00c916882eb00640ba468580321a12042c019010900b600c802c8c0700643014a3f87ce4c9c93b8792947716bc9804a37aa1229f2518cfb1054a3c1a516c019010e58bc08c4a2985925592512d3db1f79288e79591091f75285e1ce83730041111601c84448cdb17a433649ab87ce285a4cec5211339009e345802685c310544d5400785c2001a50cc3e728f928560c386d293ff01bca4643d197820f42315c1a513fd0ebe31583ae83ef04cc0fb4a0d844a577a505c7232bad27064e082ce93e3027c97f4115822a387a4f7c1151ced278608a8e9a937f04546f149bd822a3af24d7c1151d7526b608a8e86934f045473249a5822a392a4cfc1151bf9260e08a8eae92eb045475c4863822a3a9a429c019057a0b3c8f844af881212ba336c5f112e90fbe2cf958887a3196c42943c987924bca1e7c21f15650cfe1b6935e848f486412342c18c1e19b20c6c2cf04760cfc1e789f50512413c16789f50582063416d919114610f3e11e823b031a457451543cd80ea03fa19fc2c1031a464419f823d047606348ae83cd14160f744f743cd867e0f2c51f433f847a08ec0c6915d145228341e889f085830b0411e823b031a45744d6833f079a0b3c14489a4879b08ec7d442e58052005c0ab42e1859e0b841728a36858327d40c6955f233208f411d915d058228a41e68a2286831ff4943433f847a08ec0c6915d134d0b061eb8a22831b063419f83cf23320b3c11d8a2905b6496c861418d84760f3c0c682c1059d0cfe19f823d04760ef40d0955e867f063451183ce831b06341e79199047a08ec1f283ef10c626e44d7418d879e466411e823b147606341e583e3145a26e44df418d879e0b3c8cc8a3b05b608ec0c689e1067e09045128a47252e28b219fc3cf059e466451d82db142906361e782cf0476063451682c185123ea20c6c3cf059e466451d82db0476413c19f8361233228ec1e782cf05b608f411d83bd034226fc10f84191166260c53685c1148e28940c69199147626fc10f8a19059e102c0148239002e267c0ab8165028208041608f46867f0f3c167919914760b6c11e823b067e0a245168983077a291c0d08a6d031a28944df85c1043e28641b183411166106219fd199147608f411c823b2076414c82a833f144a26f45378387133d28062cf92fa86830b3c205823d047208ec1b19095208a41541a082c104010f3e8cc823d047629345008a53079e0f9c1de81a11349294e167823904763f047d482bf1f212946403914e949b46644f849bd847a08e41c889bc879f0f3c4f84a498b861c6c48b4a47847a08e411d83bf077a1f74aa34a4582823cca4f4c6370d6d269e4d389e913de0fa44d649e987a20f4c4d249a793d2282c1eb89a6947f0f244f44a39abf20fe251ac7f12be9289e06a95e0943b1a2461d493da9e624f4a0443cf879e27ba502c0d50fee101a1e6ca05134a0f344f74a0587960f8c4d649cf81aa2822431c9f114760f645144769870a18dc43145bbab5e3b222cbd341073d13f63ea92228057089401544078706578a167ca05047208ec593935922ea1f6416792230b764854b069246859f281411c802509fa28149ac823904760b3c10387d90b9e2814593935904724b9411d9175059e033c10387e31532289c10687df04221f642cc823d04760f1411c85d3147a26cc5158979143a17140c8821d080e291c2b3847110f209fc4e74407847a08ec1e28a2b080e290c2ff80290aa605bc8e1885f0b2e24243b48a4a944f1f642e791650b6e485492345fb8bf617b433f823b2c1a4382511c23b1f82288677f82a51f51287e42888ad0831286e3b787b8942f167c4e54a15847240fa509c22100ea062a508d25b21c1260e0d6898294131fd4af047c1845616e40f647958e520e523c9c7950f821e4a503c143028a2f42501c3f1280527fe18883c493fb1c14af349f987820ef432f944e8dff006430b88010d82114c08b86ff258d27de1ee83d1188527b631e844313bf176ca2d49db8d721aec36949d58c163f3a4ddc03b137527467b28f5e939b1c9431849c78076048c4ddd413089126de3f893ed08352676292850f21592666290851f0a1642c24cbc1bb1e3d262e1ed8d22930708f411d877b07890be617c8a9e92f7520420c48638fee48c2408c8010e9d1d7e8f08f4919de09a47c34601918a25aa2fec2e7242d17e62028193199117ce394835c8bd702d4778442b87e210aa2bdc75f0eba178a21fc81100f110f68818d028877182c903861f10c50086aa78fbe803310ec21f80190ac60814010959d08731f5c2e74159a1963ddc28890ac80571a24ad44019804217f42f585f90be610f44cc8019246e4cfc7cb8a690ae2297a00cc021005610e400c843f233a10f44dd85f90be617ac2fe8999004200ac21c8019087e297c0ac814321963ddc2a7c50b1ee910f6010843d27c2) (ReplayFast.packedGroup 6 0x2f5460b84db030209ee40088870d8906067cd808515223e62042c08527a60602042c27b03022f5460b82a3010a3e5c20b8fb704e2136c400818d2c1e00643628cc9235627dc618427b854602147db81811f2e09c463d4181854602147178f9b030209ec142827d00be0e2e4008eed13462b1213dcf97082e0604a20939b054602143a38fb68353312c0634181855e0a8c0428ef918de3c540644085831a021432b827b071606a413d8bd5010a195c9668f9727a603cc157957b03021a0c3fd84dc84f706a45ea80850cae0a6c43e801b182e09ec34087710ff219fc2f280b904fa586c130427b83522f5404292cd0cae0abc7cb841704f6060433f427b99e20b7c6c241a9810a195c14d887d014e4e540c68f9b03520e94079827b0ff61dc433c827d252612f68e78602874b06341c5d3ef0eaa184c53e4375831a1f7c05c8a5f2b2e352213dc1a92882021432b92cd055e3e5c20b939b1e1a1d0478886130d0506a60428657259a0abc7cb8c6f0852587c402867d146e06063098f0d0e823c42042c2b11f2e472c99a8cab010a3e6c5ea8f99182e20049cf4085a396027c14c944f0bde32ac7cb82b1266a35dc20b8085074a03c45ea81a904f63b841ba8011008609847a1833d065a06041c588a1104a00021bac2b12036472c20b89a901be09440358067097a40541ba931b01950dd60889023093a35ec69e8375170526a60c6802d04c2069418889f88353027c14c944f031a00f403f81a9135227e21d2d1cb013e53741d249a99f022da21d2c9a92396027c14c944f0bde0ac472c8f97031a09ec7708a7b074a06047a192630086072c4fc90d31f02582a53dd1cb013e0ac472c8417040a081c8978f43065a55224d4d1cb013e0ac47cb8f1524c6213c7a18ee1065a060453d82dd16b102169ab8085135231ba042d35723963e5c5ea818d050a04340878109010a445c6e085789f372a74a2091249f3331ec7cbcfe505460ac41578fa71fe24b3477e4c7b97aa31ea7c9c12b005931eeabd95792af92a467f282711ffd1e263c1878920f52a0e30b853918f529ce5418a9114f6051c5394a91828605145484a8395062ba40a08a969f13291c3da4c6d98da32227c3c3311fa53e06188829700593c2e78590311f993dfe097817a9a3b0a9c7da4d0ba0ce06e478c493f927e13aa5b7cd1d16de0db46854f798d0a158a675c9010ae50b6617682d919d53dde9d78fc8946328c47e446db8db60c6a7bac76f035d39168ad924922c520be01b882f1c893d263ac84029e8f204c3204f2f8b9a172c10293509e3f52249904ed9a95a0efa6b1cd631e652f1630a8bc49d7b0eb48ad4ebb8ffa49ba75cc4a723713abe30493d88dc304dc3708cfa962f14d458b4ea78c1243c274dc60b0c3e4ddc178863880fb185c03e47e184e618843f049398a6224e48d1949e9d23150c8664e8b807e1b1a289ce8b0a263e042958f748a27144c28a8f789d173dfc7c14ad9881a0d441a78ad902913a1e3949556985f1254249865d0b2529ae0888a6a86cb0d946178d2f06de30c250fc361291609bc76a43cf843e0f7c50f83ce8ea729f43a9448583961b1a22dc5df0bba1214005845a9cef110423a4e65a87a1274a1188c89c97204c9f14a4b904e2f92185ca4b2871092618582489c531504a894e1f80460a7a6ffc01125bd37f601f943e9bc71d1c94d48db908a236a090c12106460532420c8c511e6210237ac77f0de934362aa8d0d1d164dd26dec03f02ad34362aa911488670354344866b086533ce6798d7317020e0468c4c1ba7a2097a52ac6130e21293e2fb85e90cfd292e435882517c9290e30a867e947b00449fb472b80a61caa515c5ad2b8d24f61c28637127928465348aa8941f004c8da4a01807a4b0a4fad2132b02097237fc4db0dfe1b8a4bcc40d10121b6242ac1dd22211cae2aa8183024615d447d880f11e64efa349c53b23b917fe39581730ac5110e39f8443057322fc45d8931102643aa00bc0172bba0ae22fdc7610b3e26da2f6c1931401174610e80b510a90b9634984cd0d890ae62fd89f482bf14fc23e40db8b3e3432014c7b10805007e401934c802f036c0af8025097e00a400f801722fa4b420afc2e5149e057c06d84bf2c1a494c6de415f92f226cc50780db02be0ae452142e782823bc215cc807097e00a400f8025002e26546da85cb14aa16642d589eb0326292a0afc025059e0b9c014801f002e14240af82b913290b9606d8979098228f206dc0db13ea1a8c2fd42b982823cb206dca4f14220b9411d84d7004a005c06180db183627d206dc4d7004a005c403818d059e08f4014801f047619943cf87b30ba24b6c10c8203078a27d451e897913664b4451580db016a0ae2172ca11141e201c2ff801f0bda17d4172870d0e26135c2e585350a7e370c235847485cb08f417284d71fb9284611d960d13ea48dc5084dbda4b6491a6ddc4f902a61522034c069291d36de2cf917e9b0f02d417992609aef02ac330829c9ac7400c1958fd681d703ac0164d23a642044a68bc7b10daa53fc8e34d0d8326413496b93268e571584977872b06352ad604e8ab499df450c6de4cc98fc61f643a84c978b56173c10280f4984f011c096853b02b9190e36a85392385190632185d50c812f9601993b6959b189c566478da20e4e6200cc0190f192f1600c8c2696c7)) (q (ReplayFast.packedGroup 6 0x582c13082272661002608980fd13ce01ac88b86c129a202147ff8edb2002002413982a71f52027c14c89f90c0206fe13f8c5c81fb01ac88b86c1010a5144892827f07260e3407993b300120a8c1588fb91dc2408c80a8d7701fa406c25a8b14801301ac7ff8edb20023fec7fb80fd054e31447d480090715044e03594d1010a00f408981c9021e27dc1c980f3113228dc0df82a305623ee481a944f22221cfc2f385f723221c3481c41c9822601aca6886c1222e0b64045810d000610b43ec897305b60a8c1588fb9204640546bb81c9203644cc53d42db800601ac88b86c129a240047fd82a71f5235dc0e4878d18d2318a16cc06b29a200f40df82a3056208d664e8fb8837f01aca688181a0020a9c64e8fa8822701aca68803d010a0264acf86c1153a1a8c64e811305460ac47dc41139ffe2e0c7d4409998de022c60b406b82264b3416d80f1010a063416c8181021604442be84db1142293c131827f047e061c04c82a31f6e3b4c0358fad037e011430a92c70cfe142432994db046a3ecc5f685551196513440b803326ea3cac18f8fa4846b1a4c29c8f2b2b563eea0dfc113259a0b6404c82a31da6063404282db030215f4450827f08f201ae11f8187099e136c088810b00d618bc23593b3069e446ca958c4b0262060c1d591411e55026616c8181022615f4450827f047e061c13182db099e4f2426d8a4f0222042c96680f1010a3ffc76d8fa91ff208d421a8099037e3fdc2208ff5008a1854963867f0a12194ca6d84d51ffa2fb42aa88cb289a205c01993751e663f5c18fd10d06920c7a26ac6930a723cccad590028883014c3058035289a4f5c03b85530a122074406811f09c6470c7fe41bf847e061c042818d00d618bc23593b322360d3c098952b189600b40c180431e65060616d8c2b05b2044c96682db010a06340c082a31f6e11040df827f13ea185437f92ad0caa19dc26a847b276646e419e8349223605c47d28693144527d616c847c837f110408992cd03020a8c7db82d91da609cc0df86b105b6279c0c68a2113ea3e2c25b8fab0c2a1bfc95686530cee0f0c61683d907ca310a510c5e50bde17c400c92ac8883044c966818105460b6434084411f5636d4963418185b20b6c042818d1ffe28840c0827f08823fd430a86ff255a195433b84d508f64ecc8dc833d0692446c0b88fd70d26319c801418194423ffc16c8edb04e6044c9668fa9037e0b6c0c681811fea185437f92ad0bde27d47c882bf1845060613992cd1f5203c4aba818129363e42510c113259a06fc7ff86b11c290b6608992cd05b6022c0878109000606fc61592cd182e4ffc9e482d90f1a0a8c7d6849d1f5d1e367fc849d1fed0e9630594d48227219c43e80a305b61e3408b811309b608b43408c17074a09fa433ca2105460abc77c43a5810a21f432b83a500360a6c2f2936d29ad1e36615808b0006305c45091d905b21e3415182af1df23c1c7818d770f871274782478d9ff63bfc7fb82a5093a3ea41c5cd771ff10b6616c838a8bc33ffc1578f0c85b7466416d44b780a2188413980350c16219a1bacbb70d010b6ea2884d7153a51443c682af0546021416d827f06ea4b347698aa11f610dd677c887d0cae006c01180a705360dd436287d521aa0f0216dd451153a1e34151808504f20b6c9668fb71f1612dc7d592c715d6032225bd4510d462a74131965f05ba55ca16dca9d010a09e4a2886a304c61e3415782a31e1a3be47838ef71aee21f478280a30bc23c042378f03096e016424e943d119e206ca4382dd05b62bea2f0c6211e0e182cb2f863d05ba17823c6c0851ffe2a2c9668fa915ae15f47fd86b115220e4c3c680f31db649ec07e8add05122bdc06487c30d012b5ea2884d715ad2e0e131847304f211c47fa8f911fee182c15f952095af51443518a9d15164b347d48fff010a3fec3c68edb154303f4ab9478d84c600f413c95511f223fe415f965f1fea11bc7fb878d28792a2e7ff80851dfe0a947d4887d0cae004c00d8023014e0a6c61286a315ae2a2c35c8aa117060e3469e8c3095430a947d48657053621f400d8a0f17aa3b6cacc80f7154d2a2e94880851ff649ec07d87df01e60dd41e0839318d250fc5508a8b148a29d256bcc250d463bfc1528fa90cae0a6c43e80a701463ffc0428a9d15ae34f476d80f72ae534f6131847304f234f256bca9d0d460a947d48d771ffe02147fd80fb15ae35ec13f93b3297e46c26bdc26304f211bc69ecf912cae3fd256bcffb1ff23fdc25b849d15f60b6c56b4c7b8c164e74a5e4c259dfe0a947d48fff010a31bc8928c250726184c51b873f2005309632b829b10fa008c892934917070e4c1c680f3184915f65c180c9252215f2618c27f27a20982612c40d0ffe1b6c7b8486790ce18f416e94f497ab0974316875927a12e0e26d918f0d012a468929291019129ee24e8c6293ef00f48929291237926a61168118934700449b690d891432a7426d8c168c030d249d94441888211f226ec0510c424f9a20bc03d1939072601e805f03910e9672e94d08717309462443318662400a0e4d44f013e17bc4d4829883033fdc8ec838b27923fe2042c18127a602140c08f971ffe0a1413e808303921d1ca208429100a28da0e4d451010a38ec0e481808717182c6fa849d0c0224720e4cf9707161d1c0e441819f36) (q (ReplayFast.packedGroup 6 0x2452220c09f0cc23504677849885b701641579001054e3ea404f805f00123fec356884f2422092c13c8fe51e2a15e2157c05900123ffc01e8413031a0b6c1578695292e1b1454c87d5084e48d4086808b134231e42f281751de5109e34a949729b90b6e7fd86b1057a31a47c894e52cbe3fd430a831f12fa2a2a157c2af12fa022c27182da855f3fec01e8c4104f20abc21484271e2a1f64103911121b90abe01e8c4104f23f9412586b10af1016615784d900b10c2e13982b8855f178402c800901c2046411381171352022c1858695255e1b148f6878b0faa0abc77f844126720f8c1f28bb08883016408b80031e063c1c77f8009262a038408c8227296626a443382ed04e23bf41ce8349078235043e18be8855f002418586950d8a1f5402c878b23da1a8c08b808b0006178407094b3135203c4a6888670cae0abc7fd8aa11fee187c3058c7b297a09c445d8fe511d60e7426383490f1a0f046a0430b8012016408b808b0bc2038408c822713520c2c77f8f070d6211041f182ed175d110677f8bef07d2347a185c0090bc253444338657055e2a8402c81170116000c1578ff70c3e3fec358800901c226a4a9c8c7a80b3063400494d110ce01641578f0d08821a5c7648273055e195c20982bd0c5e3c0430a846d0cfe3c0c351861f00a61bec31e86091e2223644fa8eef06163bda37dc053123a2494407882517da2f9478486931ddd18be15782bd0c5e12dc77b462f8c1609cc157865708260b1c164862f1e061bec35186bb13ea4f8c78889250dfe230436c89650a323c2237dc0530c3e00d430582730cfe293c3098f110dfe18f417b93d7289a142429885190aa61bea37fc035123a249440788c126fa259475785530a12146437dceef23923c22317c4130c5e1bec35189f50dfe3c4237dc681031e1dfc15c8f10831f104c0c74697888201641578f0d29a2219c32b8009057a11cc2388f011e06182c37d8ef70d2e4e64879891d1d364f8c39f86a32a7a3c4237dd4d110ce195c02c82af1e1a1bec351867f0c2646647888c0d0e7e09e43aa909a8df701641578f0d088211c478184731e02182ca6888670cae0024209818d0df627d478885250e7e210c74d46fb80b20abc786844108e63c0430584711e065344433865700120af443593e3124e248c447893112ce0bcc33f86810c261dfc8cc92371e222fbc292873f07d21bea4b3caad060609e46a5486ba332259a220c86700121104a688657152211f2220c059055e5344433865700122a447808e7700b20abc43394d10012000c1318f0d1e0e1ac415e846f1e021104b2f8ef68883000c7868f070d62195c0c682c7059218bc12582791dfa110493d961516d11106209818f1dfa1d54a12418f8c262f04220867c80b329ec7c88c6900123bfca6888670cae3ffc15e8ad7031e3fdc9cc8059157e21ac87988251182247456e93c31db52b762398ff50c1600e49bb856b0891063e23684711fea063c76d4ad79ffe18847fd86b118f62a865488ff494f7219c0048eff29a2195c209818d1ffe29ec76d827301ee00c45508ff50c2a2a4433f86a313ea400c304951d08da3fda550cedb1ffe0af430580f704e608fc32b95d1217e230c45d888f10262a9c1258af115421a8c33f86810c261dfc15c900295430c0c19f864094f753444338657001229ec7fa847315231854545c67f255e1a0a53dcfff151600244338eff14f63fec01c84711fee187c54882f707492a467ff84711fee187c01c929b154e1d1c13c8fe49517219ca6882630012104c0018ff71dfe29ec7fd80390c16195c0c691e71e66149c22488bb10263a6c39f90030c2627d433f4a7b8c160af435880fb297a230c45d888f102623ac2638a7b27c619041818ff70e6e1054001824b04f22bd47f24a7b8936098c00186750f1929c653883c0896f12dc17b945694d7010c511ca6b156a434a4fbc4db063d27d630984bd0d05276e39f86409347319455349a1813e3c4c32b8413031a00f402f802d034a0f0418a812f0c0631e41278f94897b19e43fd89db0f2e12f2406c6150d051bfea5d873f1e8e22ea2bed4a705a9138e04f8f1305920384209818d007a043451681a518f205d40978ef3238e322a26aca7d14a511063d186d285731cfc29282b929750eae4be867e87170c7c5a89496863f011406342dba94e48e20e4c681022748dc06440fd9c2a0bd416f8ce8810b011464e406ba0020a9c20b8fa8801301aca688085022600240e482a305623ee472c8ee1206a32aca27809f053217bc07e889905b2044418f827305b60b7c61142db84e6317207ec06b29a2072415182b11f72513c2f7809f053239640048113010a228413f80fd09b6042c08882db04a20d241c58a6b1fc20bd416f8f43064e336a1c5c10b056239641518fb904a20d2464a8a6b1fc20c9c7a141c98012044c03594d1010a38ec7ff8edb20021aac13982a71f5232aca27809f053217bc0e4889905b2044462e831f84fe0e3416dc2612c16068499042d9a89e17dc2f7809f0532449413f838d04c2004400e911119f626820e4c06b29a240041538fa91ffe1aac0898009010a228413f80fd09b6385207ed44f0bde027c14c8cab28a21afc06489a319390026089806b29a2021436080fd13ce002415182b11f72513c04f82990bde27e40e4827f2332305a0e4ce590692) (ReplayFast.packedGroup 6 0x41e079824d001209e416890192ac603cc126827905a2002480c83ad05aa039410882bd059e022455480830116254415183991a1e0d7c39691a5020e2b0c57e91350aa1041e004810706ea151c0a987b308050dd6004815b07ea1a0217ac24d0116022415e82cf05ea0dd40c0966286eb02240458009226e0af41678279072610dc15193f30af20dd4168457980123c4c1fa93490c260cea17ac24d0112022c0799662849b093430a827f049e00242bc86810f561ecc3d782c91dca437410385ce85930af416784130cae0b2417a457984fe092c14280090d021ecc2aad3010731093600494f904990eae1d5855516320bdc6e645558aaa0bdc6e78d348aab2c6c57443abab060eac59282f71ba10eae37895831a720bdc576424d849a0bca1bac0b914d2282c93a433b9a1e00242a88afd028a348475e833b0a4a147c7c1424d86ea002408b81f312fa09fc126824b050a104c267867f0d0202e43cf87ab0fd2155423c437586ea185416d838a86eb0a1400483ab072603cc2bc83748afb29cc17b830186022cc45c64579a80e48e21d5c0090af20eac2be45e18f3e1eac3f4457984fe09341258285001202e42bc857da6321a043d595188af311e491c89f108261a043d587e92a661556276839889c72d4416a44b78412085408d44278d061dac30143af875e11e2179c42705e60bdc6b84499813e27e414c4441aae2539a0c0c69d030110dea72884e862b37b44b2430b8c5a263217ac4d50cf90bb62bc82a305ea0bdc577836715c90a8e15182f52a090a8e53f82f7170d099eab7957282eb08fc0c3821702ea582a11ac25f033a05d410b41ef803a2a62035c20d040e07ba02cc7dd0faa1d42004c26700d601640048235008a1a54a4b89f70545074e0ef81d3042d0ac67958fbb12723e92151c0c703d6032a11ac23509ae099e02c8009031a0a8ca728267008a031c07094a524e20b5414987e30fb202e4079869d0e9e1c1c8f942af85b60c7a133c05900120a8ca72806b055e0bb406480c70362010c22082b11db63e4413384988563002415182af00d60af4158900f1dc23e7c25b903485db0abc00482a300d60af407882ed05623b6c7fa8f91060701441338be285db403c7708f9f28ae40d2157c2a300d6016400482af01921a048c8827f05150abe070897d0af90a8e03580590012104c18a80f101c20abc02282db05463b6c80082a71f52027c06582270236138c23684411ffe3fdc0198c5085470164022800901c203c4035841305460ac47dc8ee1013e032c113811b09c611b42209035202a00cc139944d0306154c2aa91c1205640e4098864285b725f452142af80120c54070806b00b2104c18582af1db640041538fa906060b6c271844103062e4a16dc31501e20abc18590011fea0c0c02c82a71f52027c0358edb001203848b3811b044e032c6b8804305da0b6c22043038d563ffa157c30b00120c5407080f100d6016420982bd05460ac47dc8ee1055e10dc27184410562403c68990350bc209cc1f18303111a2304a5045e1a01e344c81a827308b5138e0888a6a886f0abc0358009062a03848b3811b044e10da157c30b056201ac770805905463ee4004831501c203c420984e3044e030408d8a23055d138e18582b100d63b8402c82a31f72027c18a80f10196010c157c44105e2403c6898183055e5282185c009062a01ac4be86810cfe1dfc30984e31db63fd47ff830b2005138e02c8009062a038458290dd1e2625f433f86130d02463ca4b8a4f0826063411a81110bc2032c66e84e3008618bc605831a8c5f3424aa18d1e8bc3038420980c103424c4c98d8a6321a61a147bf44e3862a1a048c782f517ce0fa468c443797f60f8c6b8431580b2002418a8045018e0324a4b87d90172453c8f9431580b2002418a80c90086079406394970fb2488a18ac4371a26016406481b100d6110418a82ef09320ac4770845b201d12666898edb1fea116e2938183294226ec461800d14950c5621b84411a26016406481b100d6116c1588ee1201e40d4139852703060c549eb445ba0023ffc3558b0e88833d0c1588f32886f072402c4427a9962c3a18ac00d13750b6e0c188b7055f45dc000423588fa01ae02c8009007a01ac11a917523da327211ac427246a043c08686c10d2a525c01e8a9908263c4c63c81a5025e4c5c1e0406b80d60ac41518059007a0b6c08782af04690b6e02c803d0012063416d94e5086e03840409271005a069418a443780b2002416d8ae2862b063493882d50fbe02e41e0831514d10b6e03582b100b200f40048413031a017c16d80e1021a022c0019315086e027c271802d2046405409884412036127488b8c6305da35e48c78d3307d6371a21bc00905b601ac15882a31f7248e44be80b915150b6e02c803d193a01ac15882a300b200f4004818d1f72310412782792cc606063f187d9017203cc328927516461d42035c059001201ac0c08695292e537a0c0c06b00b2043c01e8181055f043c0e4406b855e1b0402c82af20020a9c7d4809f007a00240c682db00d60384086808124e20b5401681a50fbe29c2035c059055e01aa16dcfff00b200f40c682af20020a9c7d4809f00be00b400482c71ff61ab4209860705b603c4086808b0262000c7fe93151fee10dc30f84411ff21e343258a5d098e23a440788c508b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb4114879b08010216026888d010a07cc4f285ff00124ca48898273104a21548c8889107560e0461c8425229d215641289e50012215444883f5070230e421194b490ab209431d821b13ca00241e389710fda22441d586ef02824c042d583ef18b5133e2ff888d009a02140f982f3100a480c0049329222609cc41284cf03060a8c0f39300899f01342ff888d100a480c9948273104a18ec267877f11220fd40a089fd0e0a0a8c86f87b50a820ae48b744cf809a17fc446880524064ca41398825001210bc980840107ea060c1498291076a0a8c2a0833b057a0b3c2098149049a186453e42f381e62264434839b1871095e4029161071e252cb0d4085810a0024a7b888c84ab0b541188ad9085d021620982bd059e013404f80e1111a08b40428c6b01e60b5412a8257046a032c02282f2846b030411a42f3911a459c2678009045a02140708c6b01e60b5456c94f10ffe095c12a8401075a448cac84085801227c444685ff009a104c42a92e51246249c10380e9059622640428951100a0bcc3f44951927203244b889e500120fc444894750dde05c43e149398ffe2ac2493c8551246027c604888c9247223444fc4d922cd215600489f1111a013420982c7113e2154008880b0ef123a60a0889090ab444442a88e8913f0024209804d111a0b1c11688e9013e534c44f48e987e20744a3a82170bde3bca44fc04d241d223e0268d371345223643385ff100e480a435c04508f91e363fc961a882f1a7420b45ff809a104c00486570f1a1eac3cf886b07e650dc00d85ff1cba02e43f49019061610ba435c6c710cf01349fe484399ba4502412ca7505ee2d023e1c86907363fca3c6c6c70d0117fe15e82cf08261a5433c85ff2c011e2e00184748ef3473c12f45ff8fd2473c083825e8a5b45242ff438baa9a3eaa158c2b112723b8c81b838b202d0ac676b8fdb07163f7a153c2a705623eaa0c7c865015e063a0c0c1810a5e14b480841819a3a0604860476b8a5a144a39dc5130a62478a0f7c01103dd1bfe94a872f0c0518c62fb829e88cf119c318404d809a1b1e34a861c8d5f4bc4a85951d1199133623c847d099a46e234bc6151d11187640396028afb0a9c7a744d5a4721f64a784417857a0b3c0798699164633221d7c7790c050dd62b996510c810bce2768478859304c48e142b38a4e14a429190b4820f1cc43968602809f1c1c30c404d809a09f412782f311c2041c15e82cf00120dd4432804f13020fd43aa870505921c1a027c04d020e0dd461c82f32ab62384434404d820e2384179955b001210941c980f3009a09e420982d105aa03940a4804f04224bd415e82cf0112214c15983f12322299414f83ab0bde17dc54687352c1204e2159c2f30012109402684231c22041c47082f32ab60024212839301e6013413c841305a20b540728149009e0fd428482bd0112214c994821125ea0b3c689916f05660a8c01d84491176204c1d783f314ca0a7c09c85ef0bee582439a43af87ea0e4c079827905aa0224429800908260b44072814904224bd4212955b04c60af41678401075a04e436c960909f21cd4980861b162e46dc39f90de8567041c47082f300120e4c0268279009e0fd421194b505e60e4c02682790276041c4708009009e0fd499493010b3258c42d590df0e7e2e546d68009078e0bdc35586af15362c9458f821b28fd013e079841705a10136179839300121094470810706ea01348c8914f0755013613f810706ea2194163911326520bcc1c980090846238420983f5009a113c36382a30566437c5ef9300809b041c47082f306ea0fd4284827f10ca0b1c8899329049e08fc1c980f325d60d84aad826308260024689916f08fa11e401a838b089212fc46188bb104e204c1d782a303062f945ca8001009e013439d82f70c7a2de430e8347113e239425184cb17390ebe21183930d8e44340098149075e1cd493385f72a3d0ebe97f84610ab20ebc10b83b3080206bc6a085b10b1d0dd6179837510ee00221d5c70f0756437a1fac57d02b60a8a1c5c05312ca4f5c45d82f71c950dd647080c885e72384179433b857a0b3c34e8699062b1c1c77242eda7f6031c0bd8c4a85b719743f442c985261002159c73f03062e52151ceef05663d0a126c74b0e9a1fa20c7cd13206a40547708315201d0606298852f2165041e15e82cf0546041c1c99337100a09f40c08755040e08fc1278a151781041e151824d020e11bc30a818f07160024164868105b61ebcac342c9849e092ca2c82c905da008216dc2bd059e104c1688681139a195c26a42a3849a041c30a818f07160024079868105b6556c1f9886905ea093ca2c82a285eb406416842db81e600240838615031e1a043cf84130f561fa43d7824d12a215e415e82cf04f20e6416887310e5a195c30142a39cba00820c7c2db020f0934083818f00121a043d78754831f002434087af0012022c13c83930d021ecc04482bd059e0a8c0c785511dca151c0968aa885472c14168418f8546002434087b31dca0cec80c83f502b5041e17a824d0116022415e82cf001203cc083827d049e092c1ba88690042195c163818f1fe61a5c34087b307e64644a1b802302ae154234bc3ab232215f433ec15b1e6118be7db82a51e1915e6b1e87470e8640da1bac0f3057a0b3c4a88f7b0042195c163818f2c79) (ReplayFast.packedGroup 6 0x8fc0c390d3005a03f408580b902ea4b0417793d081fb08fc0c38239009a0024a5f8a212c160e3407e862b07f50c4e18986c485bf00048bd80011da2000416f955f19ba136c116811b10d629b21d5c80924f60c4eb0788a485bf002416f8001080627043fd86790cee0c4c2298a0b25590c4e02688a085bf0004768800900024c8416f83ab01e64cf418983f887571afc44c87fb08050c4e000804d001209fc1428313071a0d441c8840301e61d62189c2611a9218b444c8f4885bf4c84000804d001209fc142823f030e0b7c3fd879f01fa2b1216fc27f08064f440bd826085bb0b7c57b82dd19cd0b7e17b82df15a10606567818080030134000831305ee0b7c56a4313961e0b7467b42f19a020bdc16f8ae085db0bb4aa58c5c85db013416f82f11845000600082d989b2045a158d01305ee0b7c53c4291aaba337a042c08505210a9e1c987528523337c80981411791060657982dd19c5021617b82df28a50006042804d000206040bd9124831f2014743418189b2021400493cf010a08b42068d4d189621ac065417b871a0a12000c085081a01340048181008a000400b9125111609fc14293b308461094b058417054a179406482ed23e60fc48c8848f234100060048181010a08b4022840d009a54b400083f1232202fc0f182990d0252e43e3817b267a0bcc43c831282f7002400081e3009a02fc04283f10532464434087c72972060c0bd82df174a2e8c5bf8b7106d22de20bdc18f16b10006042822d03020114206955f264233740658a6d1896046c0bd846d00022014393874f29da5432000d32119ba0214116840d030201140658c4b02f6154c04f8843001254b4078804d054e1ffc49c94f104c609fc148960b29721f1c2f2818323e60004284962b10450a9e34094b90f8e060c547418f96ca2d6c5b3836916b90606042840d009a00241d5912504c609fc14293b305b20e4c2118425146e4fcc20b8261239e063c3cf879b0301063e04283ab009a4494131827f27660a1416c8393146e00249f9840d0846105c1308c8b0bca17c43868181a9721f1c0198d13001203249fd931903620fc418b8181054e0ac485b90b90e7a063a20bc0111116434a1d5c4d908f90c4e0c1952f16810bce869825885df08fc0c3879f0f5654b415240fd81fa0022169c355069a0a0a07ec79f0f5603f2152d1cf2c150a4611f818704720134004879f0f56473c07e826112ee004400d80df044e07440ba40fd847e061c1a8839101e61fa2027d3b1040e013a05cc1110216085a043c1a709fd021602680fc809f314c2f7960a809b1b1c042804f009a219c05c82a52322021c079869d082e0e3c8e884370521021e042804d2322013c05c8cfd10ca0bbc04342a5809e021443380b9009a0a94b378865007a023402f9208854b013c04288670d02437407280b929ba219205cd239294a08b426a80f30d3a4584a2c40858172497c04242358c5e09cc76482a51da5021605c808505a608d4079838f082d08d604280b905a60bbc8c8804f009a48e486e88910c76039411a814100122194a2f87c685df1ffc027841300121e7c3d78e8701e60b4486e87e9040e0d448af42d38172021464f804d009e03cc91c823501e6013c05c90dd009a48e444880e50d020024432945f0f8e050443b863a84ab041c3f441a18fba0ec41ad40b9809e02e491a888e81730214027804d057a0b3c004828b24721f7c05c80f314d2282c1fd83131db1021e00482550ffe1e7c12b4085809e0134004808503422014043886505221a548ba921b04ae018c3cf8c1a8523013c0268865100a002412a879f0f5e3b9412bc41305a24374031877884ab322cb37960683df018c12f4087801201340278085010e53da0d0c04d009e021407982d121ba081c03189390342306c44c41a1809a013c07982d121ba018c12f85e50be2002404282071272021c4f289710e1a224437787c2810f104c07094a5045a07cc1699397002207442204085809a02143638c0c810b013c02682bd059e104c00480e12472529416987e30fb202e4079801100ce29a404283f929120744a664085810a06842204085a35e5652027c04d010a22342ff8009009e095c07981ef010e03cc44c800913ca0234009803d007e0a8c12a83f12322224414f897102e21bbc86f4255846a23a431d4235904a0bbc1788a84810f03cc00480e104a9013e004804d010a013c446822907e208d42ff808705e62014901829103de02348a78041007e20a48b7852705450a4634c8a0f053d07be00d81ee810f0024026888d010a17fc027822907e208d4994919100060af4167841301c20204043819d042e0a444028e7907564cec16a80230fc602e4772817b14d21b542b043aba3a21de418585e50be2468497f874f00461c4c247817a85230e6c61c82710e8e317a11ac2bd059e104c04f81d128ea28048ff85ef0cb6038411a82d4809f0eac0268085000622342ff800910aa21a4402920307ea0cec027896d0801013e15e82cf08260a4c14883b503de411c3f4808d139a29f4020804e90d321541d585ff111a01341794855875617fc042888d009a104c070822d02323a2c26d82a3099e0bc45fd8b93028234b2267cb3d175a050461943ab810a027c59c4085911a17fc00484cf04ae03cc44c8009111a133c0428257900a360c743916104ae)) (q (ReplayFast.packedGroup 6 0x6692b8a0f29ba00620fac00103e900668be925704f6005c360870d24ae09ec00b80190d8109ee1cf96350d82495c5078437008209ec046805d00b6017c1ae910f04d621f42178a17182510de21792570d46187434a8441153a09ac21b87ff988e2cf41bc8c328f8f000479643a9807a4fdc0464385870a2cca079c51f01e50ace15983a881e7149407947c38a9a15442d9850686d745141b541f7843607da083c10704720d5a3b5c5170ed642c23cac3811b011dd61bd8379173d0b7616e8b9486d72e041b58b76838f4ac40e347498fda1bbc3a44753931634421e4c3c911e11d469d9827e8e7b1a142b2473ba3c61cec8f585128e5f1524098946c88a7515422946ff8dfe1fa2396c801156518ee31d9353195d0466208811916c6099a386ca0b05bd1bee85183168dd729f401087970fd11abe1d88318815302a4249469d992232943758c748d3302fc060802c8d2f0ec4a424693a1b6417c7c38f528ce3105431d840320bd19be10f84208c770f841ef8bc28c5f1a1c362441b8fea106a316ca39080518ae30795c90cdd0e26008846a870b0e14656838316a90e161c28389169517fe11f825b0afb061c8e744dd8ec226da26dcb4d196a15bc65d43d787ae2f3a1e5c3cb07c62f821dfc5031a4106961e181a50db60efa26ac0231ca90066a2a8018898f1e543a740199002006225bc31b295d0066b1a957f0031123e50f933288cf00ec77741ab82e606aa221c72f08cd110634a95a2886f3c64834906104d6595c81e4425881e085a20bd10d026215321fac0011f190f6613684dc875f1274263964512d50eae5bd8f4a8717000476a43659ac2353c1ec8d74866b0f741f483eb17e10aa6000833506ca0aa47d1436580023bea19ac0011f810bc600091cb1f810bbe0008fc285db00047df42df8ff619e422942dd972e2df41b48b7685631fec54f42a7970235cc2b78d6c854b00ec79642a3830a06247674107820e0d6a148c03d236a0a4214cc0a72a3d0a464a382de846b041c1af41ab89ea158a0c0c1e3108505d61e28775075d03ce1598f828133132433f408580862ad2026c6712245008653e874e80130fcc1cc4001809a08d401080012ad21142000c085004208d4026800126ae05d4443400181e60024000804d013206041f9808507262604010823504fa21941fa8b011d6906060428001009a02641c98981046a0ac4010800901e60a44200800910ca30e41d683671b060602079c001010a013404c8981054502160108235009a03cc042845111322a72042c0f3004206ac04287fb0d7d02160d580010112008411a804d001202641588a3723220fcc148808507020bbc1c68c3900124fcc14c857d1edd06ae079861d000202240108235009a02641588a3703560a441c08c3900123df414cd111013e0fc414c42a3846a03220d5c001009a02642068235146e0bc4044802100120e34211818105220da437782dd07e202140d590e121be0a8c0b88c531d1506ae00493f322221f1a010c235002e013400482a70f5e008422886790cee06ac0268009054e08d40108a9d07e649fc8c880c90f5e0a92010c009054e1ebc3d58001009a020c01082ed0726063c3a8827d062b1c9413042ed8042002415387af046a005c0268c6f0cf219dc0d5ca7d10210086000808300120a9c3cf87af0f5608d400b804d01e60c54176840d23220fcc3f4927f04fa473c130872d019206ac0108a36862b03cc000826300120a9c3d787ab0efe08d4026836105da46441f9838d24fe0bbc36280c908e618bc1c595550627182c292844285df013400483c7056228dc148808503020b7418395451136225419a42ed81e608d4026861d18dd0a9e34082a71002135c18942a7854e1a0216fc03d1116280214dc613278108d611a917b05bd08d6004823505361ebc16f84db0dc50b7e000808b009a0bb214dc2350d02136c4008312846b002411a87ab0f6648aa133cc4b019508d611a8267274a1a02133c0f30002022c026861d182d08d607982350d02136c93d42358002022c1cf41758726099a07ec68f06290006000956900020b7c33b804d001203f40ba8a9d07e60a6c33c9191019208d43cf87af1012103400b82ef14fa1fa435c8a3129622a9a177c04d153a00241f9829b054b0a9455742e595460d9c53a42df82ea013407e8a9d0002135c1d542a781e61872010d5550c5e1d0401042a58c5e1cfcaaa41f7828222220bac285000205d440480fd002e07dc33b867900121ebc15380f307e61e7c02691910f660b94211827f0cee19e4404840d0fd2041c8e782a5035609844bc801b003a395489541f7850a00040ba83ab0d724f44404840d04c603f4351804d0012108c1c6839305be1fa41778697101a11b413f85f702e2582c130873503ee082c20b85630c5e5554349873f0c12431c69786410d5e233497880f70df50bbe0ba838d27a2013413f91f704c10b7e9e886530d0609fcb0583b72312467a12ec6d9238505d6026826701fb00048bd80011da2000426d82df000203f48c883aa81fb000416f82270012074425b8d4d1e3e046c07e80c1009a4b344e08a2114da097443c81750ff61ebc33c86770d8a3b949564175a97e0134004831307f630b440083c50c5655ec1cb915306ca3fcc3778c3281fb002416f81d10182013496680bf044e000413f82850472) (q (ReplayFast.packedGroup 6 0x11cc25f806f073e56b47378e6b20c23c64831906b08ba573c01c800b0096015402b88c3011a20cc01f8f51187202ec05b821d03664a7a123c665004a12fc00c82470996099217ec7ad0d0109966238c5d154e2cf46198c55044a0de450e42478032091c00b801914564d8c50b880304ca17bc4fa91d084cb184c33d8a4d0c521baa123c26b073e0e5439489d080c3147c2938f5e804b00642da82650082018417e82470046009405589790949091e12382fd22f2018400c8a38848f00642da826500c20bf4123846f092a07d44b942fd84ca006403088a1141e010448f42f994e60bf418042e58c164ddc01c92ca84cb1e2c030cfc900c2099432c82e5144a0be2132c2e500c20064132842f1375099617282f9008201842da8019141e023402f82650ce2427462e42e585ca0184850842f05ca0be403085b500320dc462680dd09250dc632a8a4285cb01847df842f05f201842378041011a017c135805b00ba0064ad689c1110e17cc25d896f06e2130417246718ec6369495b4659885e54dcad644b18f5e587a17cd17d05f1091e32c8661048d0be63c582f92a6e018451142f992a2006433882f900c216d423a84b108c225c477688032c360dac7df4971ab5a41a461c906b0d5225c21bbc37d06ee2e024d1d0610a4e3d424a8ca0f0b6a4adc00c8da50d0119c600c828b141e01842da8493141e39542da44938cea124c8708da52c9628846428671194116c62d8868085f3000c98a82f8912b1c14871477d9dca1b6c4f242db8cb20b6a34bc019142919763d782a88b13248c7e74061a2fa0182252c1f5048f48e460c4061912a0e7c50b88030b960184047c0412a2101861cf8395142e200c2e585b5011e2284339911b1aa20814507801714121ca4208801908ea251c03084a50962118c12686d30cba1e642c484fb0e0e1df4123869707763f0c17889511f81091e1af949b048e0ed41788fcf134629d63548fd0928f251c01d80391de11bde37b893d1f85129623a84a52ad6162456646f7a18a1bda538cf871e59298e3e790e28b6b16d4626917d01c2298c00c8c1894d70dcc7df4a638b6a023c8be8a2a94bb1ff43404a578f3641c2529d61b0ef1292e38287549473000459a4a37825a36f2518c70314a525f630a897d0cfd23c609594988b6b23c42da8a25808200644508a0f123d2856000958e91e31e2c2dac0190b6a0104046805d00be016c8be88f11006172ca8890711dca28543aa48f1a2fa0e7c135839f2b5a23c22dac0190b6a45f45048a2b10063ca42e58599144a07ee6428abd1972304c5a689c319422eec3fb8a0d07be050435988af03f621245094a25a2fa438417887c7136e100c1fc8db50f620eb45128d2694570e7c511d5ad1f7d28866428c1306fa2d3250fc65f0cb60932504c8a128764c7c6de45b588ea0064030808d007e28243098a1f1006172c2da87ad1b86322c93a801f19c1287e4fb9659053528268be90c51412285e77288030eaa41c450ad61b072928268be839f12961a046da8d9a940305041f749f78f5a0a6a4fac4110e521322445c74d11151bde8c086f713cb289479640998d021fe404c874e93a31a043fc8adb0e9e0e54208809892fb17bc4be925884ab104412a49c79a8e12542498777049926364c6932893872d34ade8c129383017402f85f304d630fa4ddcadf189926a6835906520d226a482f491f83ea2a64228445d897e41ac78c906120d2418c01c860f088e187c45c88bb101e204c48f845d0aa6229406a89bb0ade28245c049bb8c721a9c6b949b79f86149c3e344678072119a4d4c6a917ad1bde7e184491fa61bdc7de498da18a1f1c86f8fc32ada17744c649a396a633342b68cca8d4f1a9c51349a18f8e14a486f489991322fea4c6c7c71f8600ec3e390df1f8622348c68f4d0d9a19ac82e498b8ace15840b9867292f329b44d449779aee43824b8caff19a125be59f8c3d06da31221b5c36b1821001e400800692d725ac58e46eb8ff21baa4b5c5250a4241fa4b3cf6513a214a4847495193aa111c77d8fa31e5a230c04981b72869252eae190690e7e41b24a3cf1d006e3d5249ec0391df524e65fd863717f9225600c88948133184c3d18098924f0814a2449239b36315c31b8d9892371794b2d48f18516317462f8b3d154e41942b784c118b2490c62a48e99b6235cc1f38bfc919b17dcae548a595022c442b78b0a914300548ea489b8aa215342d58506913336bc6b880db1b4d04768629181023a18dc7e1918d1fa5047684890811ec2047482d489580025322448c64b0c550efe28483be911f0004b24488d8c1650b4224488b8e961324383401989ae0062444c801178921de0008fc490d70f8c6c3486985f624f228dc51b138d0d7610f835c90cf00047e7469192de321231dc3cb17690cd619a863a81fb1a4407e404f858e013a432c5351a2d21562d98dba90534d6455448258002430a336c5f70cd9208e000947a8e2b200452b46df80021c5215bc001056d1abe36f86ae90231ff4515480d898248ca400cb27002d1e062c285330bce125c01185e90a091c3604480830116005c016457d8cf219dc92b80170c050cae11f857c823b0cac08e46b3843a246a2fcc21b1e4511063c0807a85ff130417f44378fde1aca1aec5c10bf10bde17b92dc829310340a442ad87c6270a13dc2ad23f5) (ReplayFast.packedGroup 6 0x1df23c5c99d216a143485d477d8fba1f8c37f476b8fba1f8c3f286fe877f0efc0654763959a180a3aecee50db6032a39dccdb19e20e045af472383ae06a2383c25b06561dc411f818704b60964179832b003600747ba43cb879655845f346f781ee4462369c12b29091b0e2b88cba84bb005412e4697ac0a187234ac001158d19ee52f86c28ce341ec83c878320e90b06160844a8cdb081c54681ec888f1dc41fc436586ca37721d2c44713be0e92160d12705810a0e14180c68cbb1c043848602818b312c06246418db213fa2d8c6951051031e063848f182506be00e81ae818f16c44018757110e1d5406386410c2a54dc276801714fa195c30e910b0551190606385b10eaa184c23e84ed09ae1a0472e865c89db54dc3148640818f16c43aa848f085e272406384ed182230e2276d53727464cfc06440c78b62200c3ab842f139254dc23e8479099613b4008801b018e0dac61c465997262a042608b8a85470a8c5b9464997ea02d458446419e520322314c4d7039116c62478867071616c417645f38ffa1ecc2e545b5a4ae297491445b18e8e06245a1458989ae1a022a7c6d32621144e40986a90c810b5e34f80ed05ad06be00d81af21a5133e3358ba6856b0ad47f844b1a99e35c2249c075044226221e1c8bf0e7e33aa15ac2b51fc90ea635a910528f10e7633587ef1b6d0e1600095f286e7088caa943538f622a0a19bc0e118a50c76622831c8567318462e42af8db64524095854a82b3432c0ac85230a9d03ce07982b284d7143c2948f3c83c3130451341db95f213046b441d5807e076c0e792c2828b36446c5856f171504d60a38145165d046619a8d1917a20f9c698410d844648940c540cb9a12358a04ec1351b122c242608d98811b584c87c408183c2075410b4019831a078c4774007800e54dc1d4400b83ba4482003c08d08e645f41d49257003234fc9b180190002002c1d48109021a020492b808d08e600f460c81f5070a525c51682af000e42645a98cd10ade0cdc6664007a4ae001c267839c8033002c1d4810901020234239846f007a0e7c08c925704d600641b9906920ca418c81e809d06a641aa04ec6a927d6546c48e855328890066135801924ae0d4c065809d013e02fc92b92290faa1ff420183c32b5a26a2065c4b101950d4e96382919b6a1a0208cc39f14d602341d48291001608e40408473007a04241cf801916c6032c04f810d02320d4c105925724521ff43ea83c5080619644d44291a4ae25f2046c08d09260a42270c5e524090a461d4800b021e1e2cad6808d07363efa046c00b09c2000cae2841105220232270c4e1085e288a148c00b007a283c4508291109e4a4448f44e1873e44fc1d444cf869e0462258d4e316c627744c2856f13a50236005803d011a017c02d84b087530ea400544b18516443c54e44a58e76144c297876a88bb200c3fe870e88771ca43a74025943e1c1a005c02509b21a5c005437787364bbc469412f86ee04ba02ad04120ae343483e400b8016015450744258bee1242123d49d0bee1382097cb6d0706346202ac4d90049012e6aa86d7026604bc2128318803356b4736400b804a13640128017114211cc005840d003200fc8f3943b1b7a0234114805d00b6298498d81cd039e3c5421687d7100a0e6c1af941b22b6151a00cc00b00aa012c123845d092600942398d13128e006403784a51f863f3c22388bf120212c45c68c5708760df47df44b19f86149c796443b86c210c439b86e5097e2e3462b8b091b3229046a18221081205942659199260215cc6c483c70b321ec42e1872101aa1a248c18d9d107220d441b883b0fde212446e89430fa6284c25187930c921d7421d44a59a4e26dc6424493873610ba22ec025114201541238d5508e63f0c02585090016344c4a38471260214d42238301917223cc08e4247804a11cc02580550016228418090c5081a091c22e8737100a3b9436d898d190d11762068247100a1df2180c055004a11cc2a69149048e1cdc37b42478736252c6978a711f7d012e02a800b004a11cc00c804b048e0c0422e96232601117620686530ca21f3c12684b08603103400b88950bde222c21742478c260e6c4fb84b1234d012e02a800b081a0094238847311420064862804b100a1d3c3be87230e4e349c2a8854d0b62141a025c39b0096252c697852d13c904767e28fcb28de3ef202ac11d0016327c02a870f27ca466202ac055004a11c4977800b193e006498085b9114a091c99484da848f091c26d4265972636842b78dac848f1f1c2678f8f12710476012847125de002c64f88d3004a11c4977833d08e6251c450801911361b2433689e51866047469640558016327c00c805513ee4c020fdca4f0e210156012847125de002c64f847311420064025d0c50b1215442db88cd1135002e123800b009650ec45093411b79012e0128247001601543aa88871dda11cc00c88032c3607ec9a0804a83f70dac4d18c39196506ee87083ad05e101560128361097e00640378055188e317455387f7144e132c62a4055804a11cc12384710016006402a4135961236646b580b79b121fdc51340579526280202ac39525de1cdc50b8055128e12fc26580571f8626dc09a8b091b3235ac5028d8880af32d4659856d169901563a6914f009751741788bbb037607ea005c02508e2)))) (q (q (ReplayFast.packedGroup 6 0x1dac102941487930a2c187c5f30d0105d672e867f148205d20cec19d08f907ee47885ba833b13340ce83c90c2619e40fd87ad0f2e1e8c3d78613099a019400b83930e961bf423c84d5061e103c7384679833a0f243cb87a30f5e184c26686650e0a19e426594b5229e0e645a8867f1cba08243f481a50e661b6e1e58a1e89ab07d4a2884130fd10f26032819d09aa51cc39383c904fd1356266819d1552019414587ab0f3e135455185cf0732082439989850ea513560ce84cd05161e7c3d583c70db62aa433284cb1546488c52781a702b61e2c26a858f15fa349c4278d9702822a8236dc4cd033a2aa40328679099652d43fe828b0732293c1018209045615443cf8eab1caa54ec4dd92ef0e66261449c467992da06722c8c73f1f9d067626686808187005c016819d0185133603280170b2219dc33c847d0d7209fc23c87fb133611e426693b50dfd16ee4af86da8b23162423e457d8192010c39144ed83ea187221dcc2f0b210196003806485931ae44e6857c80cb2a9c03282c914161e5c3a5874d0c26005c23c830f081a104c54e8e30861f13243b140fd81fa0542164d45500ca184c3898aa700ca005c9b393d1111501965568aa70b121fe421d83952602001c26b913515622a9c2c494730e4a1fe421d830f072a1c9c505936708f248dc2768a790462056c00e806505921d74690875f0c9216ec61a4ab1954e16243fc843b12da0e52557caa90aa12ab6003847c954f001c553475f990e1d7c6074aa7954e11f2554c7b305152a9e1cf91991547135ca7c4465802200742324aa197162e4c5c0802b15012a6ea408b2c953348dc0ad415d80860572105c20b238d2a5e142827d01062a461958260928f251c83b8621207d251e4a39077253641ba547c473050929c61108b808fc3182c3f04a3d844a48ec07f46938d2634ba194cfbd06523f02515c8ef26de1cf2507c2731d990bd617a8562833b067409c44bd8cee12f2242cf1f1479083e10784848fc300d43f044338fde10ca395c5110e55274e1d189d293f71ff497e43858fe20e12396c5432b19191e1f98646809f083402745f58bea1cb2165c65b059527b611e8f9293bb005c92b89fa93af005c92b89d69253182c4f644bd847212f2242c203090910ce260843285bf0b7c360489b90e60a1223bc47704fd119623289dc85eb082c108889a82ab0b5417a820d238d054e0aa815300590f2e1e595ba923f3284a618cb8912b195ca6b927e8abf157c10b47b995fa332c65f8ca50d12247a16bc7b91581023604682d68f7332fc6528ccb177a00aa196c1f505a25142145c681065a0a2c55b863b92da056a145c63b051628aa31dc32d156e056c31d80c912361a0400b87fd0b6e4bf43dc86fb0ee2055c00994370552321231dc32d156e032448d8a4f0d02005c0ad87fd0b6e4bf450d896d0f72151c37d87710c76055c28394290732004ca918695286e3f0415495ba8f7318548fc88948c773f546fe828485770aec69089292292471c1eb432da3320cb2099c31b063204cc8dd432d8c761ee41968d2f1a4e15c45b6432d8c2a1ee48f980150cfe293c34080cb065a0c6c3fe8a408f73185448d8681002e283a31dcab70cca1ee45388a8f218a0aea1ebc63b1a220f5c6414a1b8ffa16b450d42bb951e2f4c6438ae91a6a346c324821d0fee0f8c15d4a8f8002354a545c0b519091ee6538832d0732032c34087fd15161ee43b7877119da129457e8c9b1f812a2e06585ad19da446c4694a7199aa1a02165c2cb18a5123e300827e8667092ca71433194d24372197ca711a5d0cb6199832d06623cca196c32f065a3d12199cfe51fe60ccc7984359800e123a1abc35906ae29ee3eb930494f311e423e84cb08d529c639d838716b129ae6d784c11b25076e0ed8d7092b7256c5f34a6196262a542cf8b0c9347268c264426b84d640b42888f44834b194c20790ef034a2906208834d0991007e265801e945b15b45b54a259f0a07b23c9cb091b321e4c6b54a238a2214a48524a2183063b2a50fc8a504ca0a9c0158144943b285c2998f2e942f15842b187d7269d283e3fe8a4725f9282623692ee8a3b42247af851d211d28167928f20940341dc39f907a93ef34bc694856f16d924be310860b125d27d651b854693bf0d341d887e893bb039c25d495f881e0c5a414c82912be26724e9c01727ea299a045c08b000d274613c800693831ff4ae349bb8a8e1bec28349b79ba213046e449a98ada35b24d1c2090b9d1bee8fa8550859b3a3453282cd0df51f0e206838d2c1609fa3a8c38d0ea1105e20b87c2933b45cc16a47e18fc225924ccc80300410f261e4847c8ba749042e9432986523f4a193c3271f7926368a08129a39a049c09480b893130d441cc4477a76611da077d0d3069e03ba4c2c24b04fd25f65ba8d0492f3454c0b88235073125ce11f818692e309fc1c8960a92df09fc1cf47538ea611f24a8c85321b91d4e49c84788793132ca1742e18ea62f3417083c88ea70b843a98bcc919b21b48a4854881d723343f440e781ce03aa49cc4c92b721fa248fd48118751356ada9404834f13fc8e184d5034d1dae3b5856491df004c9c248cd86561a82450c2251875226e0568684912b291c3dc484f980a2fac54b802b18011b763b786dc906736346d384c116191e2e4cc878a8f2700ac6c4477d8fae) (ReplayFast.packedGroup 6 0x4c840f984c68ec71ecc8c7839e8ebf1d7c662875f0116031a3afc7a901161d7c11684c68ebf1ea43d9808b085a131a39dc409080a32322ddc7d7069a16ea1b7c7f7080a0dbc38e935b1419166e2658db50ba6234a12ec59b0a660972329c77d0ac1109e3298426837b1aacb2740bb812621d4416892d1bae02ec1ed81bc8e271a040fa871324f50dee23c84a708f90cbe197873b06f60de45b2475d971a1d743ba87948ebb34bc1c38d1a854329a41504753944a07c2175cc7319720bac55e47458bde179c95c8f888e4751d4391406d873201b41cf4723853207b22f4d5bf0891151e13e800680b301643da4477812a11da1acd2ff05961fa2145c26306b1069e1548997177503ce30a84d900ca19e42c487fd0c261d5426c87131552173c10284cb0e46185425f875308f202242a381a70a12482c07941a78c2618543aa87fd0516173c10284790a8e1e7c0d38a3719a9069e30a847900de184c3aa828b078e10bc2f48665034e213c9778b691fde1ee46cd8d6b16121d143b945478a8e1e2c2b192268df71bec6cd475388e21bb239ec08512e609fa263c73d010a131c1cf473d88224d941cc472581161bb2391cab70e271ae430e46f98b921542376c285018d1a168a4934725ed174e2e986848dc7324c60f44d5a636135236dc1f526ae514234ec23f030e08e4518469785f60e0c21041e18fee0782347c4fb01cd1a1626584610dda4a9c25d45d3899611843ec85d28cf3001c06346738caa54f203fc07f000d197e003811a8c6307944c64627a46e54c22f9c5432601121687081bb1c3e0c5a097c12f0ffd0a3e326828e88ef00e4a19928a804f0ba4a74802688770db41bc8d0687931fc43c843bd826219ca1bac5ab09e2325c2e787dd2a0d0b663f4834d14c90276106809c8577434c18542b38566304a109c3510425083e06f8d22833b3aac0ce41eba0e239ca03bc077237e340a042c08505b1044632f829c81af08b4a5a40cb86264ca2042c0cb24ae044404288430d0207944e0408582220dd40c680cb0086210c0428227017e07946a681eb02361214a418a6d13da054c09680d713f210ec3de9257104a083c6ee838d0c620aec23b420f8f7a0f246448ccb199e429c669411186ea06340658043021604444c6820f221a1a64869827e86eb0604065c4d9022e136433c92530cf2136413f81eb0c4e1a1426c8679044e046c0f58d4d13ce09fc92b868101820e341a48375019617cc06b83bd0df11a1633c81e909b225fa33cc4d908fa3534022822f04cd18c64f3822d22ce1f0a313d3b308f517ce065898507ae3f02066d2490c4e03322cdc53323e5029e1a580a7042d163e6d8866b1b59162e5dd8cb30b3a32da296ccb3196e166c65e44fb8fbe27c491c44178e4e51ca0e9c55103a61a1420b433580020cd45dc44d5863a0d7a266c7870f12424a24cd08d0f0a423a221d41d0779110692b81f52ba6103e0008ca12a4a32e2187c001061d0f5e0008c6c81af314c06b934a879322f46be43bf8d3a30521dccd5d0ea90dd60c6882514da1264188937e866b2ecc5df430f98ee332a14dc11901960a6a15dc5e523e50a6e8ae83d6814f029c1dc86310639084e55c87e8833b21f431641759b1a35a406d8d928153162c05441518c12511a07ed3471a820a7c3bb858e81cf1034a7381f305e50276108813901cd02666b2841880cb005c032819d04f2027407e815102ea0a6c04c8a630f5a296204cc72710e6084c04c429b8c260a6c98787110f5e1e8c207417581fa02740ba8727154905d60a880fd013a01940ce8089010609e414d84cd0e021e8c3d78613002e11c497781ab02aa0e640168a1123fa10b444a80c904060814103904b09f602b20a8c09d2ca603f4145830f033a03f4145809d08e24bbc551839881fb0194131819d09ae054407e809d002e58d40448a2b02ea184cb1090f70c3a4e04102868f088105d635190c502e907ee4ea8fc282eb154c7e78fd30e7e0dd207ec4d7013a01940ce8279002e497c0ba80fd0c260e640bc92ed05be25e20bac065033a09e404e815109ae098c92f8017011258d40ba86e307324bb416f81fb263e100c0648dbd066a28044a341fb9a5e3f3c39f8fd282eb008c27a873c82a301940ce84d703ea09e404e844324f605440448475073220a434a4155a5de14b204ec065033a09e4131809d02aa0f2439b8391072605d423a81fb1aa22964794830f0406056c15d86810f5a3f0c1df84d485770c3c33286810f5a0aea26acf8d125e3f3a1e4c155013a05d426693cb079113363fe85cb05931eb455441fb83ea514448d899c82eb06740ba806501061a5a0aac09d1b6a05520bac09d08e9055604e8065033a020c23a86970d010276032819d04f2005c238858902ea0e441c98a0b0ff20b240aa809d0e9625144d1891b14990276032819d04f216240ba8391072605542388a0b059201bc332836120e2132c91b815b013a0f1c89a81a70f161e4a04eca1b09fe348457e809c82ab11c450582c90ff253ac4fe87050fc607ec0aa91350a8e15449118a3682ab1c1448881550b7a514444a915d06520f5c7e0417582ea135c5278a550b1205d426b8a4f09960a2c554879f034e1e2c91341758b120674332801709ae132c91b87fd296a16dc4b6891b04060e64266861302ea1b6a266c9f5155d103e2fb86d5183e)) (q (ReplayFast.packedGroup 6 0x321400083af197632f41688c8f056e0da41cc8c9904664c0c5dd423385a20adc1d78399000232f41198212875f053c0008cbd09da0b4464782b706c207d40f980d710020e4c6508267169a0bac64295d32472088c4aa823f049e09e4457873d113a1b943a5874d049a00947b3875b060e575464c914d0a590e9e444806485a307d406b81f304960b5410883af06be0c141688287040e0adc1c6844104ce00045a68ca1044632141c88cbb06c20f2465e83e126c222bc45588971146397c1d3813b028232645dd898506220eb4900803d0b610f2616887fb0eb2406490143af856e07cc00083910e66136a15bc1f301ae13b447082b6866f4ee46b742fb843e2e02175c3c7233207cc06b88e104cd0b765b6836316ed0afe21d927c856f10bc133428d85ba2db2133c001123d07ce0f98678841f2fdc2b78b2e83e707cc39b839f000e035c44f820f142907ce0008cbb03e654dc06b888f142a1c4c7b941f383e6083e92b925f111d07ce0fa8267142a053c3fc80d70002574c0038cb918260bec6509191045a07cc8c78c6b041e13ec3bc4267800232ea06bc1c501ae202410ac1f52c05035e06b800105d5035e0e2800101ae2eec51c9191130232f465d8c8523320fc464c8369191e0e3421740d79472071499e82150002035c65e8233969a32ec64281f721fa32da10ac1c500022d3451c8cb3267a1b0a109c1b102b607845698aaa83c306c40a18b8d026a2db20a1c1410286349a0e3cb451ae5071620792570d2906fe1788997099906f668c8d2d1a4a078457341a9829e06a2091c5250a4e3d12088c263000e21e2085c5f1019104260958e9081c7053c3be40df83620de40a081c712f503762cf87610326087c45988ad10ae22a44a181c3038a48842c083c91e4e048c335882e818b2e445c98b2f15020e745cb40c18c9232ca03bcf431e5a1aac7a0404f8c42157a019c14f008a0312017c02f066e17bc070800101be042408580dd040e083405780331f923f447e786a900ee0a3406082152706013a060c10924ae06fa03bc0dd01c2037c01982870002038c92b83c700ee0adc13f887b18524a3c6314077829e0cdc2f780e101ba04440718207041a495c10a804f050a1dcc32882130f4e05c2019c2631ca221e2017c02f01c200cca4d88770216081c10a85ef1eee219c00080e301ba03c47e88fa30d520ebc24a8fc6806704241c5810b1eee219c01788250002495c078887907ea08cc31080511fa23e8c5f186a90c0e4fa432682ef13b2275c1ec891d008a245453680331e5a44f40968fbd0d9e3f2a017c14f104a037444980df0212038c070810b0422083413f82850ee608e401780c10d3211ec8dc8601027213d4a86847c805f053c41281090716219c131800101c20844103820d01e2099c0de802f008a21dca2681fb05de014c9eb856b00ed06f6142827f0ea2180431641878636452400e85411a29003e21a8095001d053e0a78187047e4de40de847304fe4d9a134c77715262a6a0dec7db11d9053e71881bd015e053a0dec1bd04d2022c3d2426988260afc9ca8268837b06f40458065082609a63f387db081a1afca2841bd857e1e8c0c382691c7a182c9ca81bd1c0653646f541bd9c7a061c3d18dd304d206f215fc187047e10442069379057e09fc1ca42bf8f46061c1348e3d029e38bc15f87a9123a2494879883127323a0472084711c911ea60c393790f4609a43108e3d082210349ea83988f4b061c11f82828f4739ec0c3823f081a1104209840d0d291e7e3cc87a5065519be3fb866e8e830c949b542758e8209d4681464f8a72564a2fbc64f2326206498341df84da3a9a0e9c1df014216149d48671014a17dc0e9479d843e0ffa03bc05300ed1e56a9f88808b7b356c6ce8d990b7a32ca162c68b05891e4e3f989e88293052420145338dae50c2123c7810a6647cc0098015048d1e460f281291d2115f6022853b23e61794a63857c8c63055472245419ace38aa28dc1830a350d662a0815a842b0d6490940a3842a028a023c04727bd08261048630854308ec150469784461a5a15dc7e5057515f6104857c8eaf1ff43ab45bb8fc616ea3b5c391000d17c692b876a8663097c2f882390bca0cc412c465192e20a1202bc3ed00ad03be20880ee874b181c1d241a58ca206923a8c7510509153e30b854e859b3a3c166478d8e0a39ca3abc76f16050c56401875713920c523c5c47f2a751e2620487ed0e3a1f4a3bed2d905391dde10d821d043e29fa3bac399130a0e7a3b5c08b098e39723b3c0f31cb91d7e30a88b48dd31ba43fb87f11b5d1ba66b887ef1ae919c69d485850bee029428294950261122e8ab848a89874c7cb2592b523e51276354849d1c6e24ac47584c28cbf00f4aa845e180a64eec9be41f18e7e32ea0d3c1f1034d13360f88bba893319c426684988b7b25a467a42098fb608242e781e51085157e13691011a090c363b3830d259d140e0aa850286b3038432f40a381460d62259c4b308e9141e2af87e8898f1854079847c810b16f404592570ebe1eac3b58615089e0dc45a8952d149e48b40c08725098e152c20683f70bc2021466e86e90a0d1dce04282848ed716f43af81810aa11d7e392918f0b7a1d7c3b1c08b0e7a0e7a3afd071122116f6392875f047e061c3ce87a9065616f404580850ec63b943c68a5304b6) (q (ReplayFast.packedGroup 6 0x37dc7518e9f1bbe1464485865f1d31146629b810b0a3114de32485250216394c0108e5b0c921844b1c890f2c8d146647f86488913184424444f18c92184404280211c0a3804244c5e92c71120e26c89a48413028404f85188217042c71f41299baa38742418650821704a424489a50412042c0e9c03500763752085c6490a4a042ca4f88bf120213c46ea86490a4a00ec0858de882532694244803d03a60794094815683a7074c3248525134a11c470d84c51c49074e3248525134a12240878017007a008409d803b121a042c7638ec10a563acc0e989d28a6314c42e18cd7297514ae24088d1089512266f78085810a2692212c5d31b2909ce2e285c304e6232c21286091d5910962e1873f275615ccaec8ea884e7170c40b89012c8215cc39f8ec083ab09cc73a40858042396c04286490b8a170c0ea84251d4211cc7568de900a6116446588c9102e240446a8e071d6613c424485090a1e148488f8ec10f023b0a244d64109123b02278c5c31c4a4994b16442588da3a820eac0850c92075423684711bbe13c4294850f0a42386474e8e9f084a00c474c85c50ca639d2212c4a72092109429b44f183aa11b432480850e7e170c2b988fb11e659042448e9c83ab19240428e430e7e18342e285c32756187c46588c9101e240446a891d0ae6381c31f85090a52143c290826309e211cc0458e191d3e07548eb44f188f2134e7238e53048e393a042c6490a4a0214244c4cb078717142e085c31b1636342788d88810b192401c890d07863b02010c649010a008426984890a56135c24484d900ca37cc2e180f30ece19fc6f885250e8619542b98dfb11f62314b2e452b8c9200842698085091214ac32a84d701e619fa295c6490042134c30896611c8d12264cf8039137a0f0e292810a80430f0c042899f0c2a19240108983012a14ac244873f137912262e285c10b8615cc47d88fd118a2504b2e8489134e175c2ef86f51d1114ae284852923ba0452010c3c30c2a19541b8875f24ae1fec00b80210caa18541b892ad13dd0f0e04286492b9a11b41e1852b0c3a0dc21e1c46d0c2a17142e085c3078637e475680950e7e18e42b988fb11fa23144a0965d0912398c2ef8e890efe054231cc5090a52477470d43c388e617142e183c32756182622c80531bd10f0e30a88cb1192203c48088d5123a59743048e670cae0f0c73e46098c3e182430a85c30e7e15cc31c85090a521a8c8ee8e5d1c1914ae2e18eb31d4a1cfc9d588cb120215cc284852923ba387228cce612cba3a62269c9e10c921714750873f09b2132c03287551b21133635c8b508217170c08543c383ea00042e285c30cfe1a0c35186bb13ba0f0c3b784cd09a233021e1c5c50b82134466141c9a2724eaa085c3c3293d02160428671039245649e4868109a62042042c1c909b219c434081c9010a260c08589e0810b0214963410b8c92042c29585190a6226bc4ba8f590229042e08589a72cba231445c88d7121e205c32486710d021dfcb2089750cee26bc7ac911d022919de2e085a283930724338c4d713de201c0fa86c482174b343638ab70215194e00086f68ca317142e193908c93035c73f451d8f2a258228bc5e30d16231c409937b0c7e45ac934431d8d2234b2113d31b0639046e0038227023514065118f32862f0c5c6a2831889ff140427f4225844a35fa03dc45502c601ea264c677099108be659926d01161364117811b822e495c340802f805e046a230cb8d06f2349a209c1e117e90ba621d84bc858b0ba4162916d0cdd05ce393869f231611843df817308261c2a0d3c641034d145628e85171eba14547a2464183ea4374a2844478f7a111c3da45f79e9e3db47b58ef50bee3da2297cbbb043e087455d45178a3a145c297908a8c770fa45224601952a2fcc2608bfa829f053c3c845eb829e19c20e9c14f03a504a60a781288a0f053c283425d829e09722d8c14f25b113560a784d48b1b053c32942d9829e0b62053c14f014d0ef60a783bc804b053c0124581829e277a075c14f01d515ae0a786d28abf053c320454f829e153a18ec14f06390abe0a782ae83ab053c0ea41af829e06ba040c14f0101002e0a7800a85b7053c16d452d829e271a27ac14f14a513b60a7872e899b053c37f44c9829e1baa05cc14f017112f60a78778849b053c12642f3829e0bca220c14f097910ee0a790d280d3053c0344435829e2b3220ec14f0991104e0a7858c8823053c933440d829e367a1ecc14f189504c60a781308793053c88643af829e1fa210bc14f042d03d607a84f12b810cfe23980c685d7470c0a789f30db104ce099915c85cf053c18c8d550ee200743f48a6915890ade01f946484cf29a491c4233970201d46234143a4da050a0f9c571296a2fd20a1d19102862a041c981f3165e032405a896d01ae056c0f08ef082870e4c0f980d702862c44697919117fa032405a81410c763bc20a1c2330285093e110821b246e2a520a1cae7072607cc06b8231246e52d45e880c902b6050c2f54233872607cc2b88231246e0324a5a80d717ea19240ad82e683e7093c5a640d7800207cc15b8b4d0466035c1c9824f997615c44b68cb281af00041688c8f169a059411984ed05d632e415b836103ea07cc06b8ca104ce088c20e80e12ba622bc11f824f04f2227419f873d2c321a7465d42338002) (ReplayFast.packedGroup 6 0x21400681d30912203c45c80210a1214d4224860b029f38946f484d31d8504a601081290081021600280851c9d042e28f93891d7d02160298021010a14f4704408580a6010401e936f1c11014e0068527010a395a006c00d0082278475093ab11922354104805329be377a029c00d00823a849d580051d3a042c7ac8e19119e209c02981d517c9042e0068021000a3a740208e9f0216377c2698e190253010c9b8410b801a3a849d580411192235410494df13c10426045865e8153010470e85eb1c4501f602085eb1eb204a2006c041008a0084002800d08e601f44ba400d8042185c002804111b2433c28485391c4209cc6f24005800a0104010800d0a12142c2888109036e09d405488d9029e3a7a006c005001a23d4463810b001a23d446381ff08e612220ffc00d11ea231c9d589bc836f23d4463800500422364085d3ab1d41003600285c50b82170cb13827509d2139c006811f0bba1b2422f88cf1196206c48080210b8615cc08581b71c3204547098e2508e61d1c6ea8e171aaa33ec19e81f99a0a382a0dbc0210a8a2784741886d064250aa085c04102ba0426020802128c23862002c5c50b82170c286810909d2139c00281f8821317142e188f5102e231c45f845708b21754a3340a9808200844d68109135d010605481ff021637bc02080390b8a17042e1850d036e13a427381f9801a17643128458836f01040ff810b015214346f780390b8a170c47a8817118e22fca008456815307fc0858021134a06dc0fc85c904da02a40208e210a4e021476041ff804226940db81f90b9209b405485c5094e11c40ff8e211bca060c5c541ff934a06dc25381f90082171428681ff0b563622085c021134a06dc0fc85c904da02a46f780410072386c754852702163ab2136c585014a0ef20fcc26d036e26942e285c3099636241e181f91b1509b60548353008106de054804104da06dc1a9c5270a3e388a0dbcdef036e58a446288b9088a01020dbc26d015201046f785c11d6238740db81b90b4a243c45f88b684db07fc2d685ab0b3202a40208def04da58a406b88c5117257441a985271c1d0d4e6f7804101ae269401c80210dca1f443e585c50a5636246ce843709a23662136c1ff0b5626942e281b7099636220ffc9a50b8a17042658d8c836f02a402085271c3902a64d284cb004202a42a185c50b862e6c07a8d8a815302a44d285c50b82132c6c681b70b8a17044ae8d8c836f056c27e924e815306dc054802108ba488c0ad41b781522694010853d036e07e62e285c10346129c6c680f586ea1f5c07a41a38ac229ec2b140a9934a132c09d81a30042150caf280a9036e19d42e2898b0e161b449e3872d075632fc6638571169d02a64d281b70f9202a42e485c703f20294254850683f3008405486750f920f1437287cb0b8a07fc0fc87c50b5e16b46c48bf31ab2364c1ed9526836f09b44d241a3934a0084436942b0642068c95f8013099602a424a86750bce14cc94441a380422694436942b06424afc00986d7036e472439981a3004221b436b89a528560c840db90d1239106de9a384cb036d0c8601085c50b82170c2a1853d268e446c19041b78b8a17042e1911b1b71068e24a845d05b503d63ea80f4808337bc25581b700820d4c2e285c10ba6068c6c643539c3217142e085d317e636340dc8e9f0b5636240a384c480830104136c5c50b86132c6c541a38b5e068c11581ec836f12ac020802108e611b40db826d0a1214fc29c83531baa37846f2963309110d4e1a9827309df58dc75443538042185c2e085c31c3638947118e210ca243d446586c91202243c2b985a70e6e507a136c473218e38241a980212a1a0054008846d1cae390c139872b0ca2014c0c185231c9e233c7298d570c86209c2e38587141201e4131826d097a38b2269c52304e50d4e2398dd8836f37bc236847309de38246ec81b700421664b1b84d31d520d4c74944d3ac6e194446488d52c52134a277cdef1c1206e47294321899636e2020c4ab13c2045427780411bde26bc0dc80210b8a17042788321180513c66f789af037200842e085c30ba60c846034041804214fc08a9511002a01044df963712ea355c6d28a8289df045401084ef135e13c44df963712ea48dc54144f1811e0082277c599292513162e28d24895738fc46c802089134eac3288de884eb1b3c09284ee8393182c224410b8c163364b1340858392481a010c0851bde192408580210a523822010c02104e9120e2368e1a804300844d2846d0c9213147214275821626940108e2508da3ab413984731bd109ce2e1818309561942085c48300422694239810b0c9209d426f850f04e509d601081df88da2692085c9a5004211cc085880f08da077c27b8de883bf00844d2810b101e11b43288ead2756390a085ce4f123a269401084730c9211b408589a50042011429d91f30c0a11b43248e571c861cfc13a81df1a0638e471682630af9042e6f48de1098a14847ac8de68043192408580210a6e23fa010c5190906042c71f803509e214c4010848900865542010c10b1c7e146401a84f1090614c402180211d8a14acaa88eb0891319243088449117e243c45c88c50042170424485a31d6e1e1cb2e8e9525aa39a2298c10b1c7e146401a86490a6200843248e230912389a28cc4830216021401086490a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x80c10387b5089a138c0ce4187965e0e445ee816507262f9c111813b06c2035c1b988af1092062c54a807300de22c449b88b311ca1a8c131873717fe046411e8601030e2fca11ed08309960d6423e41878fee503434486b5101a51e4640860710464e9c4158d02829717c491c412b82564aca02ec79f2555016e1d1805d00b504de38586d518f9044e03085231ea9036606b8fcc80b7016c00540cda35a230c42280d91f96052c1918ebd1f79029e6768864813305041ef8f32809f435c4b7404b814e012a01dc7fd2501002600487050e121b5c3d887a70f5e1e6c11e804f271a0c6c46683ad07e6007401d826715220e64042404f8f624c040278099018e0024382839e81331ec43d380992456044a04cc04f0f5e026401d811726122a3a04cc7b10f4e48ac91b83f90742505c02780090e0a14243d783c7060a1b940dd852f05a6042c0668361013103360fa824510e1013e3d7808b02261ec4004803b23de0fcc91b83c70dca022c0dd852f05610026027823d0f621e9c3d787450dca48dc00480cd0116044c09b938d0d0a12141f9827c826f07d409b80071f7e5564ab390e12602091209bc08b026e0e34003413786c20f1c18282a507f1033600487e30dae013c167847d08f21bb425680cd04fe04dc1a593e5289104de9c683f3072d03361a486e1237253842b24009809e1e9c3cd810b019a1bb41a6800905b10336003810b019a0d3413940cd8f5e022c0899237056e1b5c027823d0f621e9c3a2938d06364524342848507420eb41f98023048a02f41cc8282809f0b3c3d887a70f5e1e6c36b823d0e06013cb0d810b049a21b49c6831b22921a1453e83ad07e6008c00e8663030e022c08981bb019a296c54b40cdac36095c27a8274809f1ebc3d38703047a1b5c3cd87b1059e48dc54f873714de29a415081f5019a056c2a0815905b611e40c391b9067a04dc0888c1503f60e2c433804f07e90b6e3d79237110e0d841e383050dca022c003876b02260e4c9c682a583760a920c3c31b003a4524a709051047a11e421a8603030e44b433142cf8f621e9c3d7922b007504de388872907220ee2066c13722b6140c066850485431b5c1d68e3300460a82158c1bb056232845a6837919090ac618281bb01310a96134809981ae2eec5a68c851942050404c83388507125c2fb427d81ae36cc5dd8ca1196e32141e78cb284eb05641df403b8f6200ec91b930107f109566798b2f1a163d4201dc03b0dae185c11e82b0807700ec00a950d04aa042c36b803b06220fcc3d3879b0e0a36d4239846d03561cd4195827c84ab1b5c3d8803b062204ac00a83f3075a185c08987a7078e48dc11e87e305ce43845dd825504ea11cc13ec399050509d60fa82a484ab5174a86403b87e60eb4089923704fa07d4870803b28ba011c05e8f2c80770fcc36b8617047a095418d82750e2211cca5a844f08da081c01d802c84fb095436b831b0f4e042c2c0835508e60a0a12ac6d70636185c3d386d7047a19ec91b8113075a43845dd861711b209f436b871507e61ec43d3879b078e08f4a2882a52c3609546da8744854b29bc6508abd197232c42608c81210e06e47ad427d875a044c3d3879b0dae08f419583550c06042c8a881f514de438455e8cb9196213047e44275875a185c08986d71f0a1e9c3cd823d002609d419583550c060b6c152427580260fcc13a8731059e5434239827d0e0a09fc4934275802609d4167cdb52a1909d611e86d70f4e185c1d686030026044c7c28275054b02b4103827da96a543213ac2db08e60d34376427386aa09f2136c2bd059e29a2002c0050f110826002836e8403001494e41ff800a17e20fcc0052981077e00284ae83ab001498541d3800a24620dbc00510b505de002885c82bb0014430414f800a0802096c005102904a6002885e823f00144b14115800a245a085c7a70f360eba054c28504fe09344c440858a8e0a0a03ec2a51f85016663f8b4680a71fe402c4041887609fa01dc06d0dd9008630f9042803321ac0fe82ac801b143483940059cae014c006800503063762002c00d000a149c01d85c328220722002c00d000a010401080191d2e218c02284732a1a378429c84ee8033077c71f400d800a003400c81150906386200cc4ab001b0104010800d00fa010c29e80850152010402180210a7a1b548e48019002e04b48f2802c81530104010853d0daa472400283d90ab6390a042c22b241500660968043241600640e581d70d3229b40bb821680fb045426c8115001a0104010807d1baa18a4713810b0b3214d404280a882170454265800d06a60f0a042c95311a2120203ec0051c3611c408a400d800a003408a8e1b08e20034712800d1baa074c710850d00fa02140c48e16810b00842e085c312ca22e487988f309d209d408f8e131aaa0cf41a481f880fb170c286807d0ae900360068e5680fb17042e188fb120223cc45f84e70bb21122006c00d00a7269400284711c8500366ec860b006a003422488b911e6010401085c10b86269472784e904ea047c71a815d28560c846aa400d80820084286810a800b001472780850912203c45c800d0082008403e89bd137e014c4b281150a3e04b474889ae80fb014c09481b7029e02140068e250c1601f20a7c085001a074c244880f1172053c30583530891053e042814e836f) (ReplayFast.packedGroup 6 0x1bb403385cf0b96080c103800701e61d9c23986410112020c33f894b12d6195405686fb00590136309804d246e061c340404d810a184c2da80e50ffa030c3d787ad0f2e03242e784410ece133410182070dda19cc05690dd00be001c54b831505521c3402684da81cb1624376805f0d02184c2da80172c6a187487b880719fe107452f8d49040a1b5c08340e185222f62061c7fd0f5a172a040c72700ce1ccc2aa406785921a02031c0d7079641d202ecc9d06590126106866c807303dc181403381ae3d4200ec43d17d9004612089610f9a0d1a005c263000e21e4131880523320a2c21180390022002c92f85cf226a007418e8fd0803b173c91b8f710f423aec0d784bc8023098c00380c704c646640058805084600cc1f880390092083400e801113c9012613188052332108c1749071002258c46e240398d5e2eac174401184c620148cc842300660fcc00883f1000e00e4174843b0fbe0ed4347825f21ba4aac6e283b1042214d429f813910a6032402440398e960fcc1f88423100a0edc0d683af067616fc6e24033a332108c131800b100a0b340199237007227940088263246e46642118805059a43a411c805d041a084407480e103de039417491a1255616cc0f68063005a13e4061406384c6001c022847880bb017403380811b89017691b84bd04be0cc42f791a1255616cc391403984c620140059199084600cc91b90e904720734174843b05760bcc12f91a100724aac9918a8d082100e61319199084620140058033039a41c41744033859a08e42008707006627946ff815b061653aa019c74b02161bf43818a68803b37fc75584bd25fe0cc2008c25b05e6313c2ff400b900a0044116842d04120e3c13180070222039c0cd806300ce002c990401184c6001c43c8263100a052c104838f007208c4980919908a243a400b800708f20174a6381ef04be085c0408033002200746ff8a2912a207cc1d982f90b5606ba02ec5e50bde266429f805c8073098c2fa920304b6044201ac039006a3b22104c263000e09ba0f9ca0f1e81066e25e84fb04b1052e8be8263000e09bc1c7819b04c6246c0fa8a4f0222096c0f7814b074d066e92b86b9002e019438986150991061e4039257002e135c2299568829f0d8c5a44097997633e46d885fd22da28d203dc07b041e2cbc03d814f1776061c04b8bfe830f01ec11881f2829f01ec597814f09ae15c45fa8db517fe099c5dd414f81ae2f9c0c3948100f61fd45978387084222c449b88b311ca2a542e98bf301aa154c4d889b517f618040a786890d6a4934a069479044a192c319863508aa4df404a92ef1192231c5ee88d50bc61d94104418780f62cbc9368bff1776025e133857117e901ee5fe807b1366135c04b9257152a135cb0a8bc701a62eec87b823117ce372c59782211006035c5ff838504e622ac2df887f030e18bc161418797760a1c1448be10806500a04bca0b05bd01ee5fe8b2f01ae2fec03d8be7080a1fdc111809704c60e0c34b88af116622ac424886f107a22a4a9b8a9500ea053c26585d321062fdc2cc8167031615b45fa85b70b562ffc3408bf90ec2061c11e8bc701a64c340038eeb147a04b401b819b04f508f687c808d08fe08fc2bf82770aae1a9408a418780ea101c48381fd178e4aa42c1414f952a2fec3fb80d717e61804513409797fa54dc5d68bfb17fa01ec5f387f7165e26c44da80d7152a08f41b0839106e62f7445788b31162059444e88e5126e025c971834506862fdc311871f0ba62fcc300940d101a51e435a8a270c962afc3038516812f2ff45978bfb00f62f9c06b823d06c20dcc45988e5115e21245d6839117ba05945e88a95030e088c20289b1136a0c14183830917c2093c13a8bf5140e15b40c58bf700e6174c5f980d5281a2034a3c814f012e178213ac771296a1c142db8db504061be43c695f9089a3972127cbfd17f601ec54a8bff0232093c597807b17ce088c06b802b17e6174c8418bf70b3215b493c8bf50b562fe2127cbfb049e2ffa11ecbfd17f62cbc03d8be71006035caf489c917ee2f741b6823d17fe1a04835824f8cd62eea11ecb2f149609d203dc23100f64cdc5d6407b965e08c411e8bff296a2fd45038bd101ae0df413e8bf722fa12fca9b8a95049e01d46518bf3230620e441a884911ba284c03d947884fb2cbc118823d17fe52d413ac56d17e909ce1338bf701ae495c87b84d71b96201c54a8219046216642d58be717f210143f883e5146a1d8493c88ab115a19944a189cb0dca1b1435e868714922ff2133c26717f6495c92f8dcb152a2f9c2cc85ab146a1fc41f28bf9115a1d844a1878f0dca59545fe8f2717a1099e2e98bf30cd609cc5f38267165d09ce2e98bf30d121fbc06b823d227e43f45fe8a9517f21ad41d48761126e115400292ef17b9099e344866b01ae088c1f2802b2b6e2a5425f897f0b3216ac93c8bf884af208c1f591950ad108f65dd87ef0cd6099c12b8959126e08f4a9b8a9484cf0fac5e842578cd61fbc12b93010b324be45fc85ab17ea1bcc5e84257a8d215a211ec0d70d6a328c5f9419d889a3e220c3c6a30276035c1b0839107262f745f38b2f02ca088c1b988af109222740c5806f033a54dc0c3419d82b62cbc5ee81651bfe0d843828a0b29d627f43fc95eb1226439438b8347047e52d42db89fb14f2)) (q (ReplayFast.packedGroup 6 0x1d5c5c8807b2a6e57f45b68b8d00f6035c09a88a72bfe056c7a28b77064a063c1e78b8082eb54dc540807b03221fe40838b9301ae1c145b68b8d02b607841e98f330f624c0484185cf17022e2c10187f7298a1acc459859d11ca2e443c5880c81c3056c070414b87d22d3209ed1610015041e00a9568811f1a2406a882310d6031c5cb401f81ae3efc00f917d19e6023c2398106811f1d54083808f14b104e60f08032820f1d5446c80d705460a141458b3c81ef4c041cf40f587f648dc1fc40f38a4e00ca074d27d057e0b72054c0a9073d039e16a834f042d03963ee81a10ad60d6a01ac0351dba00c478040e382b648dc3e740878daa021a01bcf01006e3cd2070c1e11e65036e06b8ee6819f1424a868966818f48dc03d40c58fe2107c4e540bd9e8e24aa056c97d12c9025e0ae88830585020e0c980b503a901960ad8b850065015e05e867c807b00f402b8dc50106354202bc03d00ca11c404b853d00ad025e01e806508e2025c2a18056812f446c980839922364c045b480d71f7d02165c08b93150232045c540658b9a150c8be931f00c9020e2a1847100ad00f601e803b034616e42cc8a17097e020c37290f700be174c042403d815a020c977958b035643dc01d85d30a7a14d42ae93010b9a173c6e284bf0faa025ca76806f01c201eca488e85007a327425b40ad8ac6159c29a843881071364045808280af1b9401d805f0ba6015c405930122fa44fc92f914f0b3212fc042c07b2bfa02140568d311a5a34ac573839d190902b606b8141015a0fa40628dab1b262c4c0c980c6818b035c062819307de1fbc5878d8f018f03542e840c59b4e2c346c680b5086502b665c8cbd196e1fbc1f683ee810b03145a640578076174c02b8a5104564c7c9a085b9229e12fc26c81710fae1f540428a830daa11e422a855b015a1bb41cf8cf30dd2035c06384d5183e033c0358753078e02bc071822501b62c42071cd7115f235d46b48ca114e210ca06dc0d7083608944598b0f160e2394a3b40c781ae0d2412580e31db252bc061c3651f8102b61cc889b018d02162dc931f034611b42a4405780ca372c02b406580ca0d84af68cf280cb166401d811900f61b9402f806700ca0504042406581ae346469884dd1a55015e01d86e9023201ec37280d700be174c032953714b2371439384bf040a159c2b2845509be57b41b08067113205d405688b30cde35d46b780571a3102b6344807b10ae2394251947903fa298497d8ae680cb00ec08c807b0dca017c679806700ca02162018f3280cf035c5c08b970bf62e42032c6e901ae154c284814100ca34640338d3081032e045cb80db172100ee91b926d019252d4102904b015a02042db8dcb0e0a00ec2e9896d24da021491b80c281c333cc06b81bd02822e045ca8a81139e2e2a061d2ef073233cc03d80d7018601bc0de814104a9030e977839901ae0a8c12a403b815a16dc0618549296a08148258081002a49b400b8709148e00ec004865d040625b43fe92370ab20ebc32d862c818752d4102904b015a02046da85b708da14e40d140ad81ae25b405680c30e0a33cc1cc8fbe818752d4102904b24da005c2db87fd002a3e242268618815b52d4102904b24da005c6da85b70ffa005488d8a090a7a18647c44085a96a0814825926d002e25b46da877f0a120204382865d0c8a025c1688097141200540428f6300fa0b047aa409796d20e640194085802a01da040d26d002e16dc3fe8015033a3352033c3870f3a22b44a188b31152215c3fa87370436154c28483e70102064c2cf946b1356070c9258a1925f2019c26f86e50dce04ec09e847f015e152c2a684eb0b8e23dc46a8e07245222ac45188b3002e11b4226844f0ac6163417a8f7902c60a1c14b8295277a067c672408187ce0e1c3ce88b1126e22cc472883d0fea086c02f85531b4e174c6c68689010212fc26c8c3b0d6e2c343198c8123062034a3c80b126f623e4243408180be174c6c68da7070e1e7445988e5107a086c0408b0d1066460ca3c806f08aa020e50e84788103017c6d383e7070e1e74456894312fe16640408569196d020602f86ef1a55019e284855322fa36d4374805f00ca1b9c1c3879d115a250c45988a910ae22ac202946b0386492c50c876125f204f427588f711aa381c0be873906ba127c08a4065836235cc6d888e9250a22cc45688571152250c6d485ed0b3e070ca3589ab0ec204f43659147127d017e2d580f4809b035c0df401f88e61bb200ac6650b6a005c02680650c2a017c55b80c9003e1d9c2658589099a290c48d84270ffa0ebc0408015226a0bf4a1080670b6e09748cc81a505521ca418b82d70536140200ac0171236185421387fd075e032498085cf0406081c00a808313f6069c488854e81071ebc3168a41055d0056064861523e6477400a81a70b7618b200fc05f003e29742e5401f8b6a0134032805f06e2185400b80e1226a11ec34082fd00ce246cad8842713f6594c00f838923e5017e2da804d00ca185430e8dcb21ee135c67f81f5284208ac0c380c91e5a1ecc2db91f3002621f415480bc809b020c2da805f009a18740fa894b09ae33fcaee8755085e061c26385471ae62c446c8823f012d020e02f8dcb21ee08ac026861d03ea252c3aa87b30b6e056c349405f809a1d542da842f002e2adc34087fd0192) (q (ReplayFast.packedGroup 6 0x37206fc0b71b32497c6b5800f06f232cc06b822f1612006407480f901be4b2403d40df87ba037c2cc8dca816f08bc5848019097e32cc2608d890ba6365405b807b01820fa48be8d6b01ee030c6cd40f781ae296400780dd8b32037a061c56f001d02de00c86a3097e035c79492371b461a043878ad321250066061807b027a366465980b701ba54dc0608019265e35aa00cd53716120f8c3fb8019190216648418d8881bb03dc3fe9229018632cc05b80dd027a03dc08990bd1ad6003c6cc8d9b16120304640856f084a3622089c143027103de08980c3827a366465980b701ae030c6b5802b246e088c6ce8da307ca03dcadb40c382fa366c09e8cb3016e48dc6ce8da30d02061c6ad85bd2ab6030a0c3cd9d07e2349c3878ad307d642aa0bec229266e02da06ec4611ad605f46cd8c9f1a860374693417d801e0e0469340ef8982460a074c22301ae0ffc459883d0ade365487b85d30456362403d80d50dbd030e69383691a8502de0be80c318ae001c00780ef2a6e35ac5848383016e12fc79480e8816f035c7e484d7099602dc6cc40e981ae03a20becc57001e01d40bac22f1611044e109807a8187030c089813d81ae135c7e441138186043e25f80150d81030e0618c571b36003c6cc856f1b2a043c2e98d88821f124c9148b0881ef1a2407b8d888187201c4918d991b36315c40587fd1ad6030c00788b1126e15bc6ca8d9901ae174c6c486891b4653ca07bc4cb1f9103be118813c81d3104c0ad8ece80c30184089907e818703a4007400d801a41ba05fc4e114f102e61c889c88103020403d405d9746133c5aa404183ae072c49080f70082017413c80b92582092c1ec84cb01dd02e60f2933f01720e6202ec04103c607940eb8043246e02e42e78c370faa017464e94db018502e60f29300808303dc49081e3031a072c0eb8043017e02e40878127008200b20b6c00b07290536980859681ef079499f81e501ed052e1ef83dd177504fe2db80150f1904d63de84991979046e4ab8442814f0fb42f6407f8a6a029a01bc467006d016e03f805a822f086c17d40f18c2e193a074c7f70d2d03761b3800e81a3000405a821d038102ee02284c2811f182c9d0408d855602ea012c23b0049022698a90e90119021605a8b0f0cd62c4a040ca8b15cd019e2c78cba805f132c6da400f801e0d84217800f06c200bc4e480e8805f33cc007c085005e02042018b6d01ae02145cb802f00f602045c09285116224dc1f380672a6e2a040838b930fde03840078b8b0cb2023c5a6400f81ae02145cb802f00f602045c09285116622a442b83e700ce54dcafe8a81131e126c2e99083171e166409f80890b562e4450c81932442037405980d1001d0386070807a81bb4a1445988a91432064c910835d016605b400740898b3200bc03d8085172e02045c083e700ce54dcafe80d7147e49e43798b910b562e32040c0672a6e2a040838ca30cb202145cb8b93005e046c03d4067805e01ec04280670a12084a033cb95005e01ec0428b97020e2e4c4c880d7171a04d48be8b81250a22cc45480dd022e2e2c2e980670b9617343ea87d90406081c23284b9097611fc231924b1722164c246848b09f211344ca80810c6e11f40448b3c8103035c0428b9717024a145ca8b8f0e3622bc4a4874913ed019e017807b171a04d48be80dd022e2e2c2e98b8f1502035c0428b9717024a1445988a910ae0f9c17d85990b562e4404080671432064c91092790386139437780b31c0e236c0a640dd805e01ec0428b97171a45f45c083e701ae4a140838b9301e225fc06e85ab1721045e24d82fb170202145cb81071726263c4c980d71502196408b4135805e01ec0428b97020e2e4c25f84d909962a0408dcb8b0d12035417b8b4c822f035434487ef080a4a14513940d16761da411288b3115618d431986670166239425193c5103a207c48a857b0e320452017c107172600ac59e802f1702045c5c6931f268213642658b952b5a2a049ae8b8a822f045c0a5811b005e2e040838b9301ae04d4a9b8f29150212fc45041358296046c0178b8100562cf40428b97020e2e4c5ca813510d1052e284810717261a245c584cb0ba63ca4469411b810a2e5c0838b930cd62d3208bc02f005604ba017c085172e202c8a78b8d029645f42658b8b010a00ac5a6802f1502041c5c98b970fde19ac06b86b5126a250c405914f171a57dc51d8b90805f136408d402b845600ac5c0880b005e05d426c8b61022e2a020bac0852ab64cdc873828c822f02145cb8107172600bc2658b8b0d1212fc0158b81169a208c49a8943126621fc335880b229e2e343f78969232e2df41438a0308562e441c98ad32bed00be015917d170100ae0838b93010a2e5c5a6866b07ca00bc540802b1716132c2e99244805f02145a681070d0208ac04584d9005e045a0a5c6f316d904d61f08b6c810b49b45a6814b1702041c91b807b07c604d454080b50b36021209cc07b02b604e20a5c14b167a050c217414b8516052c1c7800a8297041c5c98b950c6e035c7e74135a46e54dc09a8b7d0ee201ec3fc810717262a040a580150eae1ed43238b910b322e045a681930fee0ab20a5c07b0e0a2db40ad81e102ea052c7994175878e1ec4540807b020e2d3405a93012106021209ac7f9002a05d409a85b713fa1ed209ac01502ea) (ReplayFast.packedGroup 6 0x3146ba8d6f037e01ec4ad8193018f57ec65040c5a682453c3e08d730fb20834b0b932a8113003c623836b037e34ec0b2809700be05341108d6f002233a406b8089097e460c057c5d31ad102260df80d7011235a40778cff1ae1004620480d701a6031408284bf263e01ec0c9815d036e220c44e8010813334ec007816506d6311c0df80af013233a407c80c5907220d444e887f0021026605780c11aea06fc0078221029a025c02f8d6f188e035c0628839106e20f44a488511276026468c40c5837e035c07f810101aa12fc0448d688137059404d40c18076025a04dc1bf044204ec0c58d751a3221344a6884b126e211c428805f1ade035c04cc0a700f629449a0931f1ae235cc25f809a812f02dc00785711ae60e54af64093832a065c6a78d6f0ef643b2046c169087d01e63268093006201e421f881d104243fc48a808d061a0a3a032c01503d50136026801314ae39ca014c00f1352041c2848097002a01ec0328d19028e1c9c0ad8803013205543a78013026e0674014869a8133174c0ed8d711ad206fc03d845528f2237c4738851107e03446504097802a01ec0328d19028e035c284938a80cb16742d08d6f1aea004c3ab405786f210540d8809700ca015a04bc80306f206c40a5821f082a005404b84030266026475580c70dca031406040c78362105400a809706f2087c4018133018e1d52062cdc50406081c29e859301fa1f7c0b890dd081e3f02060c0d7196e32f406080c4826705040d8814b0b3216ac65b8193038627ac42881ed115a283420c82151971031e0d8801500ca025c06b8403002a04d2060c59f1979025e4018013035501960d8801502b6026420180130eae035c1b08cb3079e32da02cc0130eaa51cc00a8b89009a0164714805b082e41c491b813f00ca030400789a1010b15b465a406580261d54026805b01ae3bea02cd237002641c477284bf002a105c3fc813f0eae056c2af8d210031014e0098052809b004c00a87b68027004c02c930080270164042819b00ca016400a87f9009a1eec00485cf04061bf438187052a1a004c04b826d01ea2ea4afc4097849a007a026c015010a016491b879b01920132032c0d700c1016602c8705246e1ec40704059801e1ec48cc923700f6066c2b6805900ca01fe1f18c8480b316b402c40658336019406383df0b5a003c2b6805980b21f8c3d886fd246e0f2c6b6807f0aca150410540658f62466202cc7b10f32093402c87f90851016638287990ff20ebc39387b12c36019412687ad033648dc04b813d16de28b41f18058812f032415a8056810b1c1454c4065a46e052c38187990ff20ebc1098727049a586c3d687b103361bf43829237079604cc1438661052611a4042809707d204f40324097977631c439d81e3046a32346538ca901a605bc0c98177012e241425041a9936e075207cc2e301f1046e34d811a81cb1f540724171802a545a008c2e3002103963ef80e4829b08cc0df40bb817652a2098d23701c61c3c14f904f13c60d9206fc20901bd033e77d80bf9f9e3f0c1728fc4814b001c052866507ee260487081710e1e0a643e040a587ee26042f9870e81370dfc31b87930f9a1d2202dc0d70136032491b81d103d201040ee80cf0aa2016c23c8069014300f499f80be80b7032491b809b019e016c02081e90aa215240e881dd2602453c01e933f000e0e643eb87d51c8a425c0de821109d9016e064804103d215442a481dd01420dec02d8131014a12ca050c0a10a5a05c48a140a590aa029409840cf813603240f4804100c202da02dc05b0435026e04d8473019207740f485cc813703240ee81d1029a09fc21d81e9008201140679237002a088c10e81a901364b0411c90cf0bca3f44130921b1b4508e60a680c903ba01140d492c103d24d042aa414d847203240f4814c847303240f48041008a033c05b408b8116537206fc08b01bd021604586da8103022c04240498116020200bc017009108d6045852e845f022c32c40c181160302116c08b04d108a600b8234813b005c04e4153802e054a0edc08b03b506a604581a8844b022c452422381160c7a10ec08b1939086e00b8a66842f005c5464213802e29f2107c08b2bf908260458a8683fb005c53741f581164c620f9c017148d032604580c883df022c542402d802e00b20f6c08b159507960458a7683c7022c55d41e181162a220ebc08b15cd07560458b248397022c59041c181162c3a0dfc08b15f1057e0458abc802f005c045c4d9257613648be84d912fe54dc392808b09b21d8c0af870e83130624007418f831e02da0d7c571001d02ae05581ae837b4c942ca41af81fa584a0d6c0d71dd106ae2db8446834f035c83041a58a2622ea0d1cfcf1f1a3f447e186a92c9d06860c1800e812f102c04b419f83f63f3c31e8925118211247e1419d87fa0b84799419b8e0a02da0c8c0411085063e503800e831b148c2908f44830f003c0a0807a82fb044c00741378e4e04da0b6c515016d048e0918f350a5240420b0cf0d1e1e1aac77d415982b202da09ec13d179e2ca41b68bca827b04f45968363165504f61bc836717b5044e3e38183071503e611080d3079903de0b6839a81d3058424a40df82b629cc01940dd8462457a05bcd27016e36641178019097e32cc06b925f001e35ac1ee80df1b363ca452c807b0182)))) (q (q (ReplayFast.packedGroup 6 0x1ae2a29237014101a600082ef127a14240e488b911e60bc40ec81cd02a601a408e403f802a00047e882f126520d84036838b02b6274401f85450a8604440ab82ef024e24f4007806b0846100ca2e80050ffa172c265877f007612fc0a283a50d4e0892035c43900d501b600a80810fae1d2c178872d00de01b42e74081820e0204037801505e24384035842302b6100ca2e839f0e02042c384827f03fa2ae2040c01505e2438499480730002049c02396311d56056c1778f0b0a1214f4a5580fd117223cc7e58fbd129e39347e3406d8e961f8c3ee8423015101ae00a90e105e216c41e8810b0291019e00a82f10376002407a80a508010116510800e805b007c033805b019206442368473008a46641158081268216e40358e85251a0f64036802c8103007c0c88f2d016e14a47e94067820e007c00a8fd11f92020402d80c91e524c7c91b822f0122024c03390a90f0a4242049c107012a36b2048c107035229ac2b881748103007c02d80c90322011405d91991e524c7c2e98b9924a243e427f87d9097212d404e846f091e0e7a033c01514e9015e0838089002a015c0008fd1012212c41ee809300ce4d0406484031e36020403d409380ae024c0008590812700047e94091820e202c8a78089002a015c0008fd1085e002c2c7919900b6041c000807b0102281202bc0d700ad023663f814e80af041c04480151fa20244650808d00ce4d045dd8057001d0236044808d197902460448cbd020e022400a8fd1085e002c033808d8dde3f4a005c107071e0e4c00582b2811348dc3fe85b7002a4c042234083820e51c2039c1bb285501c6ac692b901d10196079802a80bf3f447e087851fa50086310802080b3004c032403180263b92015c01f034d00a635480bd1c6d005e00987548023003c002c00500220a9c00280171ad9004603d81bf005235a406a80051ada059c0088c4700ea088406b80071bb600ac7738059107220d40188849025a3b2c509805b036a06b202cc1bf0022311c03a80d7005235a411080ef00e6460a018c221107220d4424812d0366284a015c011025d00a60028d6d099657746b8856f1ae6420c794807b0ada02dc0148ca0802300446b98005018635b2008c02b020e35c40088ce91ad21a3465081bf01a600146b680b91a761c84204880301ae35c40ed8fc900b200c2015c0051ada02e469d872102de102400a8803037e035c3638d71194200446b481db01aa1a240078221005600c66ba86e909620bdc100807b0ec20cda015c1bf01ae48dc009875700f6020c6b740119942200c0028d6d1842132c794800f00f60044014c1bf005e16ac6ba839d1add005e9a080118ada02da002c00f000a02dc00b809a800b001488d84df002201ec0df805f007635bc4ad8d75032651ac4848859018d005e002911b09be004403d800f002e02dc02f803b1a3235bc6ba80a7120651aa00bc029002300140bc81bf01ae08ac00782210022200c9a092ef1e5241449dc8455097e33b46df8391029a434487b8d69243a35c2008c00f1ae602546b9800f037e29446b88011188e124c0574011800a05e427985b9045600441258333183e089c10b801700b601aa008c00525de115498f84bf14a235c491b8d751ae61fb40df800f044233a42e98d6924d222146504005945e28cc0df80d71a7600440388ce901a600140d89237045600ac6ba822102ca174c87b8d6903b635c4374868d011a35cc5b4871d0a3a090c0e3805f011235bc41a89330ec2040c082882303be02440188093281502562b880b6811b01c467485d31ad21a34002822b21ee35c40ed92371aea4cfc2cc96531a321b9412b8ca0800b00140838d7080e7043c6b840058d4600142e981da800b001401d80b7005206bc6b9400580f60014039807b1ade064c4ad81bf00e233a4069809480e7017c01480b6800b35cc04c8d3b0e3a1a8c3748d7500e233a4345801104c610243b08005023e20ec04680ae80e334ec03888031ae61ff46ba87eb00221b1c04b8d71057a154c2e98d6903b601cc04ccd6f00be06bc05b40738d121c741318409037e1d8400281d3023e238c44e808d28f201ec55f932d005501c600886c7012e35c41318d3b145e28cc0df80d700e602646b785d31ad2076c06a880d0d12239c46e8933011a01ec91b802b1aea08840fc882301de040c0cc8197006201c4a05408d837e03542048a2f1466035c08b819301de040c09481f9006202c40b5808c813302649dc807a8133003c02f80b7036215c404c40959a76346408c81ff001d01ce36385d303b6035c039807b037e025c08b8d6901aa040c05a8ca080e7174c0df80110056088436392371aea08ac8a781b1012e35c469d8a2f1466035c6b481db01aa03bc344810300e601c404a93b90b9e35bc2cc81c72ca61b9409b8d1908aa095ca3c940b11ce065c0fc409b8ae235ca04bc83d127635c404b92371aea174c6b481db0d12208c6504097812e02dc15e800f1ae220d446e8839113a00441318d3b0aa606fc2e98d6928f22afc9968099805235ca04bc835011201ec007805f1ade064c08b88351a7610240df8165025a0354057408980be35bc6b88d3b08124d0491b8d731aea1ba438e8761022a1a2405740119a7606fc623809700be35bc007814d06d608840b280c1013602640088ce9011220e441b889d10a2) (q (ReplayFast.packedGroup 6 0xf401485790eaa00ac00a800500023cd47a08f431e6e224430f8f39111a042401b4003807a00a42bc80010eaa00ac00a911708ea000c131803f030a3cd47a080251e8500f62bc80010eaa00ac00a847308de445c01e803f030a3cec7a08f431e6e127407d8f3901763bba014c579000200ac00a812304d611cc237818d005214a479d8f411e7e3d0c79b849d048e3ce2014d039206e409481982710052091c80e402b800e098c01580450086015c2388fe91fde187c024808e80af3fac01580450086098c0008fbf0d5a00947f740498d563efa022c0151fe1010e01585251fe60194015850d26e63fb2020c0330e863d12016c0010101009631585db011d00863588a74800b061401f4001802a00140008825013e022c0008005104a0874021817c8037003c0c18ed4800300140008021005a0014a31801a8043001400d850929fa00040fa80608037001402d801b00420014239800103f6060403e800704c6042423881f5004a02dc2a482ed0c623f0c7e784491bc6230c30f88451eae048482c4025800a00040c08f2d030a3efa010c0210009006e002801b0043016c376401b800a0604010801b000e098c0008fc900fa00047e8886705da0bbc0e487470349008600f801b80b6001600a82f100de00047e8804905de43840028c391df6006c01087c7030a033405a81e10cd60102010c0011df601bc1778fd1003646b445f8931000a30e430790e10092008486f87430e823ef421794188043000477d806f05de3f4400d91ad117223cc00290e100e658c47de8f0b00424dcc7e5894f01563f1a010cc3903120e2a00dc06f05de149428f852721be3c2cb1887c6800b0114002801b000e05f200dc06f05de00047e88efb127a012402280050f8e149c99481c91176204c45c80210036183c218826312521aa47e48057004a2e8438781130e6e0252012c5350049015e87080011fa21b5ca0c8067037605ec18c402580023f2c9948fd10d523f2433488f3009200148708fbd023a08dc3678471122a044c30d8633004a0172022c02100de0bbc86f804505de0e2ca5d88bf12621494000932908f20ae40a8826302221b348b88fbc808b437c00382630195008600d800100de0bbc49e8fd10cd6008486f8525089622ec4098045000e098c4ed9328808b000403782ef1fa2006c010866b00020bbc1c590df0a4a02dc49e93290e7e22342ee80572b4100860008fd10cd6183c00287c72652149c05b853500420e2c0898045008202d428d8fca8043000449e866b0041006e000806f05de24f47e88085000a4ca400d866b02fa008600389d104c6593c7c6401b809200047e8806f05de02149948005127a3c2c28f844b1176204c45f890f02fa147c7e8800713a2098c49486a91f9211c401091b70e6e16a438781b10035021603782ef1e16147c0008fd10092026c2a88084813700047e88f0b21be1e0c03782ef127a147c22588bf12624384994831302a20444366812b1f7901be00f809b00023f44024800f0226001471490df1e1601bc29080570109026e00f80011fa2001c23789d104c64ca42398fc9013602744bb82bd1f8a3e34a7793ea813b00047e3409b80023f2477d8fc51cca3e3204bc5b7031d012604b92370092000491b80c91df5025e04b9237030d025e91b809b0f8e3aac0ad8ac90112005400980971871026e3e38099a46e0034044815a812f0d842178cf280f322ac45188b3107a241c9418079247d0256003847308e2098c05f4093820e0baa048c10718b902160838da280bb041c02e4081820e32e2037c107063901b6083833480d7041c0754069820e099202ac107061d012e08383d6808f041c3504041820e07ba01fc107174500f608381ca8073041c6d64035820e34b200dc01b001a14fc06495b300f5006e28481111f9e00547e8800d00fa00840cf86a91f923cb40648efb00f6003c0dc814101b227dc2e4803c801b0644002c00502b6151400d89d108fa151400d89d1006a0034a13853d0a86142406b8fcd1f9e3bec7e58fc31f7a072409288b9108223cc7e393750aa63ae200dc00d002a15142848005003611c4083811104fe317400a8161007e00e4770900f206a1f847cf40398d5640347ce80391dbd00fe13f803502223f3c76a8f8d1f8602b41ea944a8037041c08880d71fa23f3c77d8fc900f61aa40e080b30345003629e85450a12001400d89d11bfa035c00a8fd11f8a015449e83010895001602080050019006e2a28478801b003429e854326824c041cc911b2682136a006c041246e0054387874d01ae4cfc11592510b5e23640f38b3723fa02dc007800d007e0d9400d8073010900fe91b870f0e96035c88d85610aca21b4236820500360d94006401b81ae01044dc92370e1e1d3447782870036079c098803f10da012c1dd82cb2c3500fe00d81e7050e23bc09888d9246e1c3c3a681cf01c64aac002869b166e0f043ef80151a2623bc14e91e5036200fc073841102e6046c77d8fc308ee3f1a01fc73723ca084416380ed20a2044423580ce803748dc99f870e800b005403990e105e200fc91b81d9000a23bc8f2870f01c64bfc3a6874b049a0a74051953526760f24206827f008e271468a4005802a0bc401f81d903ce00047e890e12652472c039813b06c2151429e8069003616c40b1800f00d601bc052810d0009) (ReplayFast.packedGroup 5 0xc600a8fd11f9e181c7e18017013200347e98313241a017c00dc1e70805005e7e18001010200547e780211f923cb403e8527039222ec4098d031f8a11c400d4009802a00240058001048a272404680168057001c06b8ed503423cb2004c00900563efc7f88fef13fe0a1401840238eea008a018c6ab012100be07b802680530d24014401381e2004c54140298222009e0008c12804b034c3fb8027298a1d1c3038633261a0b14af0805100f1008e0008c72803f07b45ab80751839005ea518b4a802300040f2400b80023212004c02b01b50016118880b22be035c00a800300163f42001c005000617243138009002e00448cd801f19e600ca00fd237012e000a008c00900061ec400b85ad005248dc04b807b016e04e410780411e8a33cc69783f3004900260018029004602dc06b80090f624312004c00f005202dc91b807b0012001426580e1005e00440a1801f0c7634bc61980351a4a124c0eb402f80f6052c03f4023800a11b4014800906ee001400480231412050c1cc40238052234a004c0030b5a00a43fe80130062594c2af826b016d000e00a8003005248dc1a09299233200042c580628007005402c93010046000c01487fd000a132c0048555073e1db4129824b06a201ac0f9879b0c31008e91b800300521ff40ad8005099600242399301009a15543ba839f0eda094c1a88a09038a011c03586dd021605b2004c0592602000c00287fd099600a454c83990b9e081400487b50ee21b8c46940098eda1e6c0048c1f06be08a43f18617005e124433a849500e23c5c0118092805f021c0ac40038006001401d802f08e60a0402993012b5900be029802f007600a43fe803d007200dc980875c80731ff401d800329c600e201ec03b000600243fe80dd06ae2da201dc029246e04e2001c0530ffa000c0149237027200e606e8b6880071ff49828029000a1ff401c835b00121ed43ab80e519da446c01d825104a6000c5478a7880770014014833f094a02da01cc729007200a491b81390ffa0374ad640398e5208fc1e38029246e092c01c803b01be08b41978083038a1a2c4b0887f115648f4008403b8ffa037201cc7fd01ba092c0149237005e00cc7df80550096051c036402f953200a6044801312da33cca5a821912da00ec0178089002648dc3bf807b002200a4459883d001e035c0a2822500d203bc0bf82fe806f1ed436e84a48053035c1ff95530071009637883251b52229c6af401f8d86003a002d659246e36d40ad80d7012e3cb2001c02b0006570c00f90c500fa3cb47e98fc3030a527c45f89010aed000e3aa802b002a15e40018077030a2e52001c00308e2))) (q (ReplayFast.packedGroup 3 0x2eec0fb8cb6802710bc0044011a3320022002c0050011003606b8ed48013002406b800b0002270c7df80151fa200bc00380291daa004404c800d003e0ca400d920c802300ac004c0d70012005400080811f9e00847e480130732004450484da8023004c7e780090002004400681f11fa500467e18431001600240098399067a00547e88fcf0c0e0004040802104c63cb400b8527003a3b5402780230306116c19380111696261c10f8024803b0004040801500423f24131827908e23e341248fc4802700040408009002a3f3c0108fc900163f4430382630e6e0e44018847308da3b547e2801d1f964524613801313c9) (q (ReplayFast.packedGroup 1 0x1c013800d00ea2d5431b8fce80070024000800319790026009800500220024000838d00164c048be84bf1976323c00783690ae2326400c83f10b56) (ReplayFast.packedGroup 0 0x815f000200b4002800301ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34470 : (runProg 6 (evenMask 217) (s34470,get4 s34470 0) p34470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),(R (R Z7246 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4310 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5165,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2539 113),Z6087,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3539,(R (R Z7528 u88 88) u116 116),(R u100 Z174 100)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z4742 u38 38) u76 76) u102 102),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R Z1892 u38 38),(R (R Z5328 u86 86) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6402,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z376,Z3729,Z376,Z376⟩,⟨Z1203,Z4856,Z1203,Z1203⟩,⟨Z2131,Z5507,Z2131,Z2131⟩,⟨Z2997,(R (R Z6907 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z579,Z4044,Z579,Z579⟩,⟨Z1410,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1410,Z1410⟩,⟨Z2318,Z5736,Z2318,Z2318⟩,⟨Z3192,Z7162,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R (R (R Z7275 u18 18) u82 82) u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4460,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1631,Z5211,Z1631,Z1631⟩,⟨(R u49 Z2598 49),Z6147,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3586,(R Z7715 u116 116),(R u65 Z227 65)⟩,⟨Z1075,(R Z4770 u90 90),Z1075,Z1075⟩,⟨Z2001,(R (R (R Z5364 u38 38) u86 86) u102 102),Z2001,Z2001⟩,⟨Z2855,(R Z6559 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3795,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1289,Z4901,Z1289,Z1289⟩,⟨(R u44 Z2148 44),(R Z5540 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3037 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4120 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,(R Z5041 u76 76),Z1447,Z1447⟩,⟨Z2367,(R (R Z5804 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3213,(R (R Z7187 u18 18) u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R Z7310 u88 88),(R u65 Z65 65)⟩,⟨Z922,(R (R Z4593 u38 38) u102 102),Z922,Z922⟩,⟨Z1712,Z5245,Z1712,Z1712⟩,⟨(R Z2672 u36 36),(R (R Z6198 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z284,Z3639,Z7851,Z284⟩,⟨Z1141,(R Z4792 u86 86),Z1141,Z1141⟩,⟨Z2040,(R Z5391 u86 86),Z2040,Z2040⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6663 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z471,Z3843,Z471,Z471⟩,⟨Z1355,(R Z4934 u76 76),Z1355,Z1355⟩,⟨Z2180,Z5606,Z2180,Z2180⟩,⟨Z3086,(R (R (R Z7050 u18 18) u82 82) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z693,(R Z4190 u86 86),Z693,Z693⟩,⟨Z1496,(R Z5086 u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5830,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R Z7502 u88 88),(R u65 Z118 65)⟩,⟨Z969,Z4656,Z969,Z969⟩,⟨(R u100 Z1796 100),(R (R Z5284 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2745 113),Z6311,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3683,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1187,Z4812,Z1187,Z1187⟩,⟨Z2084,(R Z5430 u90 90),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3881,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1394,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1394,Z1394⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5679 u38 38) u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z713,Z4250,Z713,Z713⟩,⟨Z1513,(R (R Z5129 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2520 49),Z5995,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3256 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3299 127),(R (R Z7251 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R Z4372 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3546,(R Z7553 u88 88),(R u100 Z183 100)⟩,⟨Z1025,(R Z4750 u76 76),Z1025,Z1025⟩,⟨Z1897,(R (R Z5337 u86 86) u90 90),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6458,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3741,Z380,Z380⟩,⟨Z1238,(R (R Z4869 u38 38) u102 102),Z1238,Z1238⟩,⟨Z2136,(R Z5514 u90 90),Z2136,Z2136⟩,⟨Z3008,(R (R Z6911 u18 18) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4060 u76 76) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1414,(R Z5010 u76 76),Z1414,Z1414⟩,⟨Z2329,(R (R Z5789 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3197,Z7172,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R (R (R Z7280 u18 18) u82 82) u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),Z4470,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),Z5219,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),(R (R Z6169 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3613,(R Z7730 u116 116),(R u65 Z238 65)⟩,⟨Z1084,Z4777,Z1084,Z1084⟩,⟨Z2006,(R Z5368 u86 86),Z2006,Z2006⟩,⟨Z2871,Z6579,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1295,(R (R Z4907 u76 76) u90 90),Z1295,Z1295⟩,⟨(R u44 Z2152 44),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3051 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4136 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R Z5057 u86 86),Z1470,Z1470⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z5809 u38 38) u102 102),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3217,(R (R Z7191 u18 18) u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3434,Z7361,(R Z87 u82 82)⟩,⟨Z941,(R (R Z4600 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1736 u36 36),Z5260,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2705 49),(R (R Z6206 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3645,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,(R Z4797 u86 86),Z1168,Z1168⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z5398 u86 86),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z2912,(R (R Z6714 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z481,Z3860,Z481,Z481⟩,⟨Z1369,(R (R Z4939 u76 76) u86 86),Z1369,Z1369⟩,⟨(R Z2184 u108 108),Z5635,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,Z7058,Z3093,Z3093⟩⟩,⟨⟨Z697,Z4204,Z697,Z697⟩,⟨Z1501,Z5099,Z1501,Z1501⟩,⟨(R u112 Z2495 112),Z5837,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u63 Z3238 63),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R (R Z7509 u88 88) u116 116),(R u65 Z129 65)⟩,⟨Z977,Z4688,Z977,Z977⟩,⟨Z1808,Z5310,Z1808,Z1808⟩,⟨Z2757,Z6343,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z343 79),Z3689,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1191,(R Z4819 u90 90),Z1191,Z1191⟩,⟨Z2105,(R (R Z5455 u38 38) u102 102),Z2105,Z2105⟩,⟨Z2968,(R Z6795 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z524 15),Z3885,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,(R (R Z4966 u76 76) u90 90),Z1398,Z1398⟩,⟨(R Z2241 u111 111),(R (R Z5717 u38 38) u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3140 63),Z7110,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z717,(R (R Z4258 u86 86) u90 90),Z717,Z717⟩,⟨Z1517,Z5140,Z1517,Z1517⟩,⟨(R u113 Z2527 113),(R Z6019 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7229 u18 18) u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R (R Z7256 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5197 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6118,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3553,(R (R Z7565 u88 88) u116 116),(R u1 Z199 1)⟩,⟨Z1063,(R Z4754 u90 90),Z1063,Z1063⟩,⟨(R Z1918 u102 102),(R Z5345 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),Z6495,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z394,Z3756,Z394,Z394⟩,⟨Z1273,(R (R Z4874 u38 38) u102 102),Z1273,Z1273⟩,⟨(R u44 Z2140 44),(R Z5521 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3015 u90 90),(R (R Z6916 u18 18) u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1429,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1429,Z1429⟩,⟨(R Z2343 u111 111),(R (R Z5794 u38 38) u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3201,(R (R Z7177 u18 18) u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R (R Z7288 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4518 u38 38) u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5224 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2645 u116 116),(R (R (R Z6178 u18 18) u82 82) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z249,Z3617,Z7758,Z249⟩,⟨Z1091,Z4783,Z1091,Z1091⟩,⟨Z2015,(R (R (R Z5382 u38 38) u86 86) u102 102),Z2015,Z2015⟩,⟨Z2878,Z6615,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,(R Z4918 u76 76),Z1304,Z1304⟩,⟨Z2156,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2156,Z2156⟩,⟨(R u127 Z3062 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R (R Z4153 u38 38) u102 102),Z671,Z671⟩,⟨Z1480,Z5072,Z1480,Z1480⟩,⟨Z2380,(R (R Z5816 u38 38) u102 102),Z2380,Z2380⟩,⟨Z3222,(R (R Z7195 u18 18) u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,(R Z7409 u88 88),(R u1 Z91 1)⟩,⟨Z951,(R (R Z4612 u38 38) u102 102),Z951,Z951⟩,⟨(R u100 Z1754 100),Z5266,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2727 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3661,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1177 u88 88),Z4801,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 Z2064 112),(R Z5415 u86 86),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2940 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z485,Z3866,Z485,Z485⟩,⟨Z1376,(R (R Z4945 u76 76) u86 86),Z1376,Z1376⟩,⟨(R Z2188 u108 108),Z5655,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3119 u116 116),(R Z7083 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z705,Z4224,Z705,Z705⟩,⟨Z1505,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1505,Z1505⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5872,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u63 Z3244 63),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z146,Z3517,(R Z7515 u88 88),Z146⟩,⟨Z988,Z4732,Z988,Z988⟩,⟨(R u100 Z1851 100),(R Z5316 u86 86),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2777 u38 38),(R Z6358 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z353,Z3694,Z353,Z353⟩,⟨Z1195,(R (R Z4829 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2110,Z5462,Z2110,Z2110⟩,⟨Z2981,(R Z6887 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),(R Z3986 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R (R Z4976 u76 76) u90 90),Z1402,Z1402⟩,⟨(R u44 Z2258 44),(R (R Z5722 u38 38) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3154 127),Z7118,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z722,(R Z4270 u86 86),Z722,Z722⟩,⟨Z1529,Z5147,Z1529,Z1529⟩,⟨(R u113 Z2531 113),Z6043,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R (R Z7236 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R (R (R Z7269 u18 18) u82 82) u116 116),(R u65 Z23 65)⟩,⟨Z758,(R Z4418 u90 90),Z758,Z758⟩,⟨Z1627,(R Z5205 u86 86),Z1627,Z1627⟩,⟨(R (R Z2593 u82 82) u116 116),Z6131,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3572,(R Z7670 u116 116),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),Z4765,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3773,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1283 u90 90),Z4887,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2144,Z2144⟩,⟨(R u63 Z3019 63),(R Z6947 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4098 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5030 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2348,(R (R Z5799 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3209,(R (R Z7182 u18 18) u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3394,(R (R Z7292 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4544,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5236,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2668 u36 36),(R (R Z6187 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z271 u38 38),Z3632,Z7768,(R Z271 u38 38)⟩,⟨Z1100,(R Z4787 u86 86),Z1100,Z1100⟩,⟨(R Z2027 u111 111),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2888,Z6631,Z2888,Z2888⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨Z1311,(R Z4924 u76 76),Z1311,Z1311⟩,⟨Z2170,(R Z5585 u90 90),Z2170,Z2170⟩,⟨(R u44 Z3074 44),(R (R Z7045 u18 18) u82 82),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z689,Z4164,Z689,Z689⟩,⟨Z1490,(R Z5077 u86 86),Z1490,Z1490⟩,⟨(R u112 Z2387 112),Z5823,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3226,(R (R Z7200 u18 18) u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R Z7492 u88 88),(R u1 Z104 1)⟩,⟨Z964,Z4626,Z964,Z964⟩,⟨(R Z1787 u36 36),(R (R Z5279 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z6226 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3668,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1183,Z4806,Z1183,Z1183⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z5419 u90 90),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R u113 Z2952 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3877,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,(R (R Z4952 u76 76) u90 90),Z1389,Z1389⟩,⟨Z2229,(R (R Z5672 u38 38) u102 102),Z2229,Z2229⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7087 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z709,Z4243,Z709,Z709⟩,⟨Z1509,(R Z5114 u90 90),Z1509,Z1509⟩,⟨(R u49 Z2511 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3525,(R Z7520 u88 88),(R Z165 u36 36)⟩,⟨Z1004,(R Z4736 u76 76),Z1004,Z1004⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5324 u86 86),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2790,(R Z6386 u88 88),Z2790,Z2790⟩⟩,⟨⟨Z366,Z3703,Z366,Z366⟩,⟨Z1199,(R (R Z4850 u38 38) u102 102),Z1199,Z1199⟩,⟨Z2116,(R (R Z5479 u38 38) u102 102),Z2116,Z2116⟩,⟨Z2990,(R (R Z6902 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4014 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1406,(R Z4988 u76 76),Z1406,Z1406⟩,⟨Z2295,Z5729,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z7136,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4288 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5160 u38 38) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),Z6067,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u112 Z3296 112) 127),(R (R Z7247 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4312 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5167,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),Z6094,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3540,(R Z7530 u88 88),(R u100 Z177 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4744 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1893 u38 38),(R (R Z5329 u86 86) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6411,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z377,Z3733,Z377,Z377⟩,⟨Z1207,Z4857,Z1207,Z1207⟩,⟨Z2133,(R Z5509 u90 90),Z2133,Z2133⟩,⟨Z3002,(R (R Z6908 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u44 Z580 44),(R Z4052 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1411,(R Z5004 u76 76),Z1411,Z1411⟩,⟨Z2319,Z5740,Z2319,Z2319⟩,⟨Z3194,Z7169,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,(R (R Z7276 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4464,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1644,(R (R Z5213 u38 38) u102 102),Z1644,Z1644⟩,⟨(R u49 Z2609 49),Z6155,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,Z7716,(R u65 Z232 65)⟩,⟨Z1078,Z4771,Z1078,Z1078⟩,⟨Z2002,(R Z5365 u86 86),Z2002,Z2002⟩,⟨Z2859,Z6563,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3797,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1291,Z4902,Z1291,Z1291⟩,⟨(R u44 Z2149 44),(R Z5541 u90 90),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3045 127),(R Z6957 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4124,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1452,(R Z5054 u76 76),Z1452,Z1452⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z5805 u38 38) u102 102),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3214,(R (R (R Z7188 u18 18) u82 82) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R Z7311 u88 88),(R u65 Z66 65)⟩,⟨Z934,(R (R Z4594 u38 38) u102 102),Z934,Z934⟩,⟨(R (R Z1733 u36 36) u38 38),Z5247,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2673 u36 36),(R (R Z6199 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3641,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1153,(R Z4793 u86 86),Z1153,Z1153⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z5392 u86 86),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R Z2909 u88 88),(R Z6691 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z472,Z3847,Z472,Z472⟩,⟨Z1362,(R Z4935 u76 76),Z1362,Z1362⟩,⟨Z2181,(R (R Z5618 u38 38) u102 102),Z2181,Z2181⟩,⟨(R u44 Z3087 44),(R (R Z7051 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z694,(R Z4192 u86 86),Z694,Z694⟩,⟨Z1497,(R Z5087 u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5831,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z7503 u88 88),(R u65 Z126 65)⟩,⟨Z970,Z4668,Z970,Z970⟩,⟨(R u100 Z1797 100),Z5289,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2750,Z6315,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z335 79),Z3684,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1188,(R Z4813 u90 90),Z1188,Z1188⟩,⟨Z2087,Z5440,Z2087,Z2087⟩,⟨Z2961,(R (R Z6763 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨Z1395,(R Z4963 u76 76),Z1395,Z1395⟩,⟨(R (R Z2237 u108 108) u111 111),Z5688,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3128 63),(R Z7093 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z714,Z4252,Z714,Z714⟩,⟨Z1514,Z5135,Z1514,Z1514⟩,⟨(R u49 Z2524 49),Z6003,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u112 Z3300 112) 127),(R (R Z7253 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4374 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6107,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3547,(R Z7556 u88 88),(R u100 Z186 100)⟩,⟨Z1044,Z4751,Z1044,Z1044⟩,⟨Z1911,(R (R Z5339 u86 86) u90 90),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6470,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z383,Z3742,Z383,Z383⟩,⟨Z1239,(R (R Z4870 u38 38) u102 102),Z1239,Z1239⟩,⟨(R u44 Z2137 44),(R Z5515 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3012,(R (R Z6913 u18 18) u82 82),Z3012,Z3012⟩⟩,⟨⟨Z586,(R (R Z4068 u76 76) u90 90),Z586,Z586⟩,⟨Z1415,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1415,Z1415⟩,⟨Z2330,(R (R Z5790 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3198,(R (R Z7173 u18 18) u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R (R Z7281 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4478 u38 38) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1655,Z5220,Z1655,Z1655⟩,⟨(R u113 Z2634 113),(R (R Z6170 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7732,(R u65 Z239 65)⟩,⟨Z1085,Z4778,Z1085,Z1085⟩,⟨Z2007,(R Z5370 u86 86),Z2007,Z2007⟩,⟨Z2872,Z6587,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1298,(R Z4908 u76 76),Z1298,Z1298⟩,⟨Z2153,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,Z5062,Z1471,Z1471⟩,⟨(R u112 Z2375 112),(R (R Z5810 u38 38) u102 102),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3218,(R (R Z7192 u18 18) u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z88,Z3436,Z7387,Z88⟩,⟨Z948,(R (R Z4602 u38 38) u102 102),Z948,Z948⟩,⟨(R Z1737 u38 38),Z5261,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6207 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3647,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,(R Z4798 u86 86),Z1171,Z1171⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z5400 u86 86),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u49 Z2920 49),(R Z6717 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z482,Z3861,Z482,Z482⟩,⟨Z1370,(R (R Z4941 u76 76) u86 86),Z1370,Z1370⟩,⟨(R Z2185 u108 108),Z5640,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3101,Z7062,Z3101,Z3101⟩⟩,⟨⟨Z702,Z4208,Z702,Z702⟩,⟨Z1502,(R Z5102 u90 90),Z1502,Z1502⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z5840,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u63 Z3239 63),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R Z7510 u88 88),(R u65 Z130 65)⟩,⟨Z979,Z4692,Z979,Z979⟩,⟨Z1817,Z5311,Z1817,Z1817⟩,⟨Z2768,(R Z6353 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z344 79),Z3690,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1192,(R Z4823 u90 90),Z1192,Z1192⟩,⟨Z2107,Z5456,Z2107,Z2107⟩,⟨Z2971,(R Z6804 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z529 15),Z3886,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1399,(R (R Z4968 u76 76) u90 90),Z1399,Z1399⟩,⟨(R u44 Z2245 44),(R (R Z5718 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3151 127),Z7112,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z718,(R (R Z4260 u86 86) u90 90),Z718,Z718⟩,⟨Z1518,Z5141,Z1518,Z1518⟩,⟨(R u113 Z2528 113),Z6022,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R (R Z7231 u18 18) u82 82),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R (R Z7262 u18 18) u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R Z4396 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6119,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3563,(R Z7566 u88 88),(R u1 Z200 1)⟩,⟨Z1064,Z4757,Z1064,Z1064⟩,⟨(R Z1919 u102 102),(R Z5349 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z6499,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3763,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1274,(R (R Z4875 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2141,(R Z5525 u90 90),Z2141,Z2141⟩,⟨(R Z3016 u90 90),(R Z6932 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1438,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1438,Z1438⟩,⟨(R Z2344 u111 111),(R (R Z5795 u38 38) u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3202,(R (R Z7178 u18 18) u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R Z7289 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4519 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R (R Z6182 u18 18) u82 82),Z2652,Z2652⟩⟩,⟨⟨Z258,Z3618,Z7764,Z258⟩,⟨Z1092,(R Z4784 u86 86),Z1092,Z1092⟩,⟨Z2016,(R (R (R Z5383 u38 38) u86 86) u102 102),Z2016,Z2016⟩,⟨Z2881,(R Z6619 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,(R (R Z4921 u76 76) u86 86),Z1307,Z1307⟩,⟨Z2167,(R Z5563 u90 90),Z2167,Z2167⟩,⟨(R u127 Z3063 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,(R (R Z4154 u38 38) u102 102),Z676,Z676⟩,⟨Z1481,(R Z5073 u86 86),Z1481,Z1481⟩,⟨Z2381,Z5817,Z2381,Z2381⟩,⟨Z3223,(R (R Z7196 u18 18) u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,Z7412,(R u1 Z92 1)⟩,⟨Z952,(R (R Z4616 u38 38) u102 102),Z952,Z952⟩,⟨(R Z1763 u102 102),Z5267,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3663,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z4802,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 Z2065 112),(R Z5416 u86 86),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2943 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨Z1381,(R (R Z4949 u76 76) u86 86),Z1381,Z1381⟩,⟨Z2189,Z5656,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z7084 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z706,Z4230,Z706,Z706⟩,⟨Z1506,(R Z5108 u90 90),Z1506,Z1506⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z5954,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u63 Z3247 63),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z152,Z3519,(R Z7516 u88 88),Z152⟩,⟨Z989,(R Z4733 u76 76),Z989,Z989⟩,⟨(R u100 Z1857 100),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2778 u38 38),(R Z6362 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z356,Z3697,Z356,Z356⟩,⟨Z1196,Z4835,Z1196,Z1196⟩,⟨Z2112,Z5463,Z2112,Z2112⟩,⟨Z2984,Z6888,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),(R Z3988 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R (R Z4977 u76 76) u90 90),Z1403,Z1403⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z5723 u38 38) u102 102),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3162 127),Z7127,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z723,(R Z4272 u86 86),Z723,Z723⟩,⟨Z1530,(R (R Z5157 u38 38) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2532 113),Z6055,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R (R Z7237 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R (R Z7270 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4420 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1628,(R Z5206 u86 86),Z1628,Z1628⟩,⟨Z2594,Z6135,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z221 65),Z3574,Z7671,(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),Z4766,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,(R Z5356 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6543,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3774,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1285 u90 90),Z4888,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,(R Z5535 u90 90),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z6948 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4100 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5031 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2354,(R (R Z5800 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3210,(R (R Z7184 u18 18) u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,Z7296,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4550,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5238 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R (R Z6190 u18 18) u82 82),Z2669,Z2669⟩⟩,⟨⟨(R Z272 u38 38),Z3633,Z7839,(R Z272 u38 38)⟩,⟨(R Z1102 u18 18),(R Z4788 u86 86),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z2028 u111 111),(R (R (R Z5388 u38 38) u86 86) u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2899,Z6639,Z2899,Z2899⟩⟩,⟨⟨Z459,Z3831,Z459,Z459⟩,⟨(R Z1314 u18 18),(R Z4926 u76 76),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2171,(R (R Z5599 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u44 Z3079 44),(R (R Z7046 u18 18) u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z690,Z4168,Z690,Z690⟩,⟨Z1491,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1491,Z1491⟩,⟨(R u112 Z2390 112),Z5825,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3227,(R (R Z7201 u18 18) u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R (R Z7498 u88 88) u116 116),(R u65 Z115 65)⟩,⟨Z965,Z4630,Z965,Z965⟩,⟨(R Z1788 u36 36),(R (R Z5280 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3670,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1184,Z4807,Z1184,Z1184⟩,⟨(R u100 Z2075 100),(R Z5420 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2953 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3878,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1390,(R Z4953 u76 76),Z1390,Z1390⟩,⟨Z2230,(R (R Z5673 u38 38) u102 102),Z2230,Z2230⟩,⟨Z3124,(R Z7088 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z710,Z4244,Z710,Z710⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R Z5973 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3527,(R Z7521 u88 88),(R Z166 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4737 u76 76) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5325 u86 86),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R Z2800 u102 102),(R (R Z6390 u88 88) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z369,Z3725,Z369,Z369⟩,⟨Z1200,Z4851,Z1200,Z1200⟩,⟨Z2121,Z5489,Z2121,Z2121⟩,⟨Z2991,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4016 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1407,(R Z4989 u76 76),Z1407,Z1407⟩,⟨Z2300,Z5730,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z7155 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4302 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5162 u38 38) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z6071,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z7241 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),(R (R Z7249 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z4334 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5175,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6095,Z2541,Z2541⟩⟩,⟨⟨Z179,Z3543,(R Z7545 u88 88),Z179⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4748 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6415,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z378,Z3735,Z378,Z378⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨Z2134,(R Z5510 u90 90),Z2134,Z2134⟩,⟨Z3003,(R (R Z6909 u18 18) u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u44 Z581 44),(R Z4054 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1412,(R Z5005 u76 76),Z1412,Z1412⟩,⟨Z2326,Z5750,Z2326,Z2326⟩,⟨Z3195,(R Z7170 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R (R Z7277 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4466,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1645,Z5214,Z1645,Z1645⟩,⟨(R u49 Z2610 49),(R Z6159 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,Z7722,(R u65 Z233 65)⟩,⟨Z1079,Z4773,Z1079,Z1079⟩,⟨Z2003,(R Z5366 u86 86),Z2003,Z2003⟩,⟨Z2865,Z6571,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z426 1),Z3799,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1292,Z4903,Z1292,Z1292⟩,⟨(R u44 Z2150 44),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3049 127),(R Z6958 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4126 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1468,(R Z5055 u76 76),Z1468,Z1468⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z5806 u38 38) u102 102),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3215,(R (R Z7189 u18 18) u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,Z7332,(R u65 Z68 65)⟩,⟨Z939,(R (R Z4596 u38 38) u102 102),Z939,Z939⟩,⟨(R (R Z1734 u36 36) u38 38),Z5255,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,(R (R Z6202 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R Z295 u102 102),Z3642,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1154,(R Z4794 u86 86),Z1154,Z1154⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z5394 u86 86),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6695,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z475,Z3848,Z475,Z475⟩,⟨Z1364,(R (R Z4937 u76 76) u86 86),Z1364,Z1364⟩,⟨Z2182,(R (R Z5619 u38 38) u102 102),Z2182,Z2182⟩,⟨(R u44 Z3088 44),(R (R Z7052 u18 18) u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z695,Z4194,Z695,Z695⟩,⟨Z1499,(R Z5088 u90 90),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5835,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7505 u88 88),(R u65 Z127 65)⟩,⟨Z975,Z4672,Z975,Z975⟩,⟨(R u100 Z1798 100),Z5295,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2753,Z6323,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3686,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1189,(R Z4815 u90 90),Z1189,Z1189⟩,⟨Z2096,(R (R Z5445 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2965,Z6777,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),Z3883,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1396,(R Z4964 u76 76),Z1396,Z1396⟩,⟨(R (R Z2238 u108 108) u111 111),Z5690,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3136 63),(R Z7094 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z715,(R Z4254 u86 86),Z715,Z715⟩,⟨Z1515,Z5137,Z1515,Z1515⟩,⟨(R u113 Z2525 113),Z6007,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z7227 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R (R (R Z7254 u18 18) u82 82) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4378 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5193 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6111,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3550,(R Z7562 u88 88),(R Z188 u76 76)⟩,⟨Z1046,(R Z4752 u86 86),Z1046,Z1046⟩,⟨Z1912,(R Z5341 u86 86),Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z6482 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3745,Z390,Z390⟩,⟨Z1254,(R (R Z4871 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u44 Z2138 44),(R Z5518 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3013 u90 90),(R (R (R Z6914 u18 18) u82 82) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,(R Z4072 u76 76),Z618,Z618⟩,⟨Z1425,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1425,Z1425⟩,⟨Z2338,(R (R Z5791 u38 38) u102 102),Z2338,Z2338⟩,⟨Z3199,(R (R (R Z7174 u18 18) u82 82) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R (R Z7282 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z792 79),Z4510,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1656 u88 88),Z5221,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),(R (R Z6171 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3615,Z7755,Z244⟩,⟨Z1086,Z4781,Z1086,Z1086⟩,⟨Z2009,(R Z5371 u86 86),Z2009,Z2009⟩,⟨Z2875,(R Z6591 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1300,(R Z4910 u76 76),Z1300,Z1300⟩,⟨Z2154,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3057 127),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4142,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5064 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u112 Z2377 112),(R (R Z5814 u38 38) u102 102),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3220,(R (R Z7193 u18 18) u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R Z7399 u88 88),(R u1 Z89 1)⟩,⟨Z949,(R (R Z4604 u38 38) u102 102),Z949,Z949⟩,⟨(R u100 Z1752 100),Z5262,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2707 49),(R (R Z6210 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3649,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1174,(R Z4799 u90 90),Z1174,Z1174⟩,⟨(R u100 Z2062 100),(R Z5405 u86 86),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2921 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z483,Z3863,Z483,Z483⟩,⟨Z1371,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z1371,Z1371⟩,⟨(R Z2186 u108 108),Z5650,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3110,Z7067,Z3110,Z3110⟩⟩,⟨⟨Z703,Z4210,Z703,Z703⟩,⟨Z1503,(R Z5103 u90 90),Z1503,Z1503⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z5850,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u63 Z3241 63),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R Z7511 u88 88),Z139⟩,⟨Z980,Z4706,Z980,Z980⟩,⟨(R u100 Z1845 100),(R (R Z5313 u86 86) u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2774 u38 38),(R Z6354 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3691,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1193,(R Z4825 u90 90),Z1193,Z1193⟩,⟨Z2108,Z5458,Z2108,Z2108⟩,⟨Z2977,(R Z6881 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z530 15),Z3982,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1400,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1400,Z1400⟩,⟨(R u44 Z2246 44),(R (R Z5719 u38 38) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3152 127),Z7114,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z719,(R Z4264 u86 86),Z719,Z719⟩,⟨Z1519,Z5142,Z1519,Z1519⟩,⟨(R u113 Z2529 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R (R Z7263 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z4400 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,(R Z5201 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6122,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3564,Z7567,(R u1 Z201 1)⟩,⟨Z1065,(R (R Z4759 u38 38) u102 102),Z1065,Z1065⟩,⟨(R Z1920 u102 102),(R Z5350 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z6527,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z401,Z3765,Z401,Z401⟩,⟨Z1280,Z4880,Z1280,Z1280⟩,⟨Z2142,(R Z5529 u90 90),Z2142,Z2142⟩,⟨(R Z3017 u90 90),Z6935,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5027 u38 38) u76 76) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2345 u111 111),(R (R Z5796 u38 38) u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3203,(R (R Z7180 u18 18) u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R (R (R Z7290 u18 18) u82 82) u116 116),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4520 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5228 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,(R (R Z6183 u18 18) u82 82),Z2658,Z2658⟩⟩,⟨⟨Z261,Z3619,Z7765,Z261⟩,⟨Z1096,(R (R Z4785 u86 86) u90 90),Z1096,Z1096⟩,⟨(R Z2024 u111 111),(R (R (R Z5384 u38 38) u86 86) u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2883,Z6622,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z450 65),Z3827,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1309 u18 18),(R Z4922 u76 76),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2168,(R Z5569 u90 90),Z2168,Z2168⟩,⟨Z3068,(R (R Z7043 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z677,(R (R Z4155 u38 38) u102 102),Z677,Z677⟩,⟨Z1482,(R (R Z5074 u86 86) u90 90),Z1482,Z1482⟩,⟨Z2384,Z5818,Z2384,Z2384⟩,⟨Z3224,(R (R Z7198 u18 18) u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,Z7423,(R u1 Z101 1)⟩,⟨Z960,(R (R Z4618 u38 38) u102 102),Z960,Z960⟩,⟨Z1765,(R (R Z5277 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3665,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z4804 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2066,(R Z5417 u86 86),Z2066,Z2066⟩,⟨(R u113 Z2946 113),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z503,Z3874,Z503,Z503⟩,⟨Z1382,(R (R Z4950 u76 76) u86 86),Z1382,Z1382⟩,⟨(R u44 Z2191 44),Z5660,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7085 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z707,Z4232,Z707,Z707⟩,⟨Z1507,(R Z5109 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z5959,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z158,Z3521,(R Z7518 u88 88),Z158⟩,⟨Z990,(R Z4734 u76 76),Z990,Z990⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5320 u86 86),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R Z2779 u38 38),(R Z6363 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z359,Z3699,Z359,Z359⟩,⟨Z1197,Z4836,Z1197,Z1197⟩,⟨Z2113,(R (R Z5474 u38 38) u102 102),Z2113,Z2113⟩,⟨Z2986,Z6889,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),Z4006,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R Z4980 u76 76),Z1404,Z1404⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z5724 u38 38) u102 102),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3163 127),Z7131,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,(R (R Z5158 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6062,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R (R Z7238 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R (R Z7271 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R Z4434 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,(R Z5207 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z6139,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3575,(R Z7685 u116 116),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),(R Z4768 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1978,(R Z5360 u86 86),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6547,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3793,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1286 u90 90),Z4891,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2146,(R Z5536 u90 90),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6949 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4116 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1445 u76 76),(R Z5033 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2355,(R (R Z5801 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3211,(R (R (R Z7185 u18 18) u82 82) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,(R Z7308 u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4590 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5239,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z6194 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z273 u38 38),Z3635,(R Z7841 u116 116),(R Z273 u38 38)⟩,⟨Z1129,(R (R (R Z4790 u38 38) u86 86) u102 102),Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R (R (R Z5389 u38 38) u86 86) u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2906 u116 116),(R Z6643 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z460,Z3832,Z460,Z460⟩,⟨Z1341,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1341,Z1341⟩,⟨Z2172,Z5600,Z2172,Z2172⟩,⟨Z3082,(R (R Z7047 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z691,Z4184,Z691,Z691⟩,⟨Z1494,(R Z5081 u86 86),Z1494,Z1494⟩,⟨Z2393,Z5826,Z2393,Z2393⟩,⟨Z3228,(R (R (R Z7202 u18 18) u82 82) u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R Z7499 u88 88),(R u65 Z116 65)⟩,⟨Z966,Z4637,Z966,Z966⟩,⟨(R Z1789 u36 36),(R (R Z5282 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3680,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1185,Z4810,Z1185,Z1185⟩,⟨(R u112 Z2076 112),(R Z5424 u90 90),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2955 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3879,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1392,(R Z4954 u76 76),Z1392,Z1392⟩,⟨Z2231,(R (R Z5674 u38 38) u102 102),Z2231,Z2231⟩,⟨(R u63 Z3125 63),(R Z7089 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z711,Z4246,Z711,Z711⟩,⟨Z1511,(R (R Z5118 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u49 Z2515 49),Z5990,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z7220 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3531,(R Z7525 u88 88),(R Z167 u36 36)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4738 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5326 u86 86),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R Z2801 u86 86),(R (R Z6391 u88 88) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z372,Z3726,Z372,Z372⟩,⟨Z1201,Z4852,Z1201,Z1201⟩,⟨Z2125,Z5496,Z2125,Z2125⟩,⟨Z2992,(R (R Z6905 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u44 Z569 44),Z4038,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1408,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1408,Z1408⟩,⟨Z2315,Z5731,Z2315,Z2315⟩,⟨Z3175,Z7156,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),(R Z4304 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1549 u90 90),(R (R Z5163 u38 38) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),Z6075,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7242 u18 18) u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u112 Z3298 112) 127),(R (R Z7250 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R (R Z4336 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5178,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3545,(R Z7548 u88 88),(R u100 Z180 100)⟩,⟨Z1023,(R Z4749 u76 76),Z1023,Z1023⟩,⟨(R Z1896 u38 38),(R (R Z5333 u86 86) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6423,Z2806,Z2806⟩⟩,⟨⟨Z379,Z3739,Z379,Z379⟩,⟨Z1236,(R (R Z4868 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2135,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2135,Z2135⟩,⟨Z3005,(R (R Z6910 u18 18) u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4057 u76 76) u86 86),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1413,(R Z5009 u76 76),Z1413,Z1413⟩,⟨Z2327,Z5751,Z2327,Z2327⟩,⟨Z3196,(R Z7171 u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R (R Z7279 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4468,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),Z5216,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),Z6163,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,Z7729,(R u65 Z237 65)⟩,⟨Z1080,(R (R Z4775 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2004,(R Z5367 u86 86),Z2004,Z2004⟩,⟨Z2870,Z6575,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1294,(R (R Z4905 u76 76) u86 86),Z1294,Z1294⟩,⟨(R u44 Z2151 44),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3050 127),Z6990,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4134 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1469,(R Z5056 u76 76),Z1469,Z1469⟩,⟨(R Z2371 u48 48),(R (R Z5808 u38 38) u102 102),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3216,(R (R Z7190 u18 18) u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,Z7356,(R u65 Z70 65)⟩,⟨Z940,(R (R Z4598 u38 38) u102 102),Z940,Z940⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5259 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3644,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1167,(R Z4796 u86 86),Z1167,Z1167⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5395 u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6703 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1366,(R (R (R Z4938 u76 76) u86 86) u90 90),Z1366,Z1366⟩,⟨(R Z2183 u108 108),(R (R Z5622 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3091 44),Z7057,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z696,(R Z4200 u90 90),Z696,Z696⟩,⟨Z1500,(R (R Z5093 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u112 Z2494 112),Z5836,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3237 63),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z7508 u88 88),(R u65 Z128 65)⟩,⟨Z976,Z4686,Z976,Z976⟩,⟨(R u100 Z1799 100),Z5300,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2755,(R Z6339 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3688,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1190,(R (R (R Z4817 u38 38) u90 90) u102 102),Z1190,Z1190⟩,⟨Z2104,Z5451,Z2104,Z2104⟩,⟨Z2966,(R Z6794 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),Z3884,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,(R Z4965 u76 76),Z1397,Z1397⟩,⟨(R (R Z2240 u108 108) u111 111),Z5705,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3137 63),Z7105,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z716,(R Z4256 u86 86),Z716,Z716⟩,⟨Z1516,(R (R Z5139 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6015,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R (R Z7255 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5194 u86 86) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6115 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z194,Z3551,(R Z7563 u88 88),Z194⟩,⟨Z1048,Z4753,Z1048,Z1048⟩,⟨Z1917,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1917,Z1917⟩,⟨(R u127 Z2834 127),Z6490,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z392,Z3746,Z392,Z392⟩,⟨Z1259,(R (R Z4873 u38 38) u102 102),Z1259,Z1259⟩,⟨(R u44 Z2139 44),(R Z5519 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3014 u90 90),(R (R Z6915 u18 18) u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1427,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1427,Z1427⟩,⟨(R Z2342 u111 111),(R (R Z5793 u38 38) u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3200,(R (R Z7176 u18 18) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3376,(R (R (R Z7287 u18 18) u82 82) u116 116),Z35⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z4517 u38 38) u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1657 u88 88),(R Z5222 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R (R Z6174 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3616,Z7757,Z247⟩,⟨Z1090,Z4782,Z1090,Z1090⟩,⟨Z2013,(R Z5372 u86 86),Z2013,Z2013⟩,⟨Z2877,Z6603,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1301,Z1301⟩,⟨Z2155,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4146,Z669,Z669⟩,⟨Z1479,Z5070,Z1479,Z1479⟩,⟨(R u112 Z2378 112),(R (R Z5815 u38 38) u102 102),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3221,(R (R Z7194 u18 18) u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,(R Z7400 u88 88),(R u1 Z90 1)⟩,⟨Z950,(R (R Z4610 u38 38) u102 102),Z950,Z950⟩,⟨(R u100 Z1753 100),Z5265,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2719 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3651,Z300,Z300⟩,⟨(R Z1176 u88 88),Z4800,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2063 100),(R Z5409 u86 86),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2932 49),(R Z6734 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,Z3864,Z484,Z484⟩,⟨Z1375,(R (R Z4944 u76 76) u86 86),Z1375,Z1375⟩,⟨Z2187,(R (R Z5654 u38 38) u102 102),Z2187,Z2187⟩,⟨(R (R Z3118 u108 108) u116 116),Z7070,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z704,(R (R Z4218 u38 38) u102 102),Z704,Z704⟩,⟨Z1504,(R Z5104 u90 90),Z1504,Z1504⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5851,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3242 63),(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z141,Z3510,(R Z7512 u88 88),Z141⟩,⟨Z987,Z4730,Z987,Z987⟩,⟨(R u100 Z1848 100),(R Z5314 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2776 u38 38),(R Z6355 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z349,Z3692,Z349,Z349⟩,⟨Z1194,Z4827,Z1194,Z1194⟩,⟨Z2109,Z5461,Z2109,Z2109⟩,⟨Z2978,(R (R Z6884 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z531 15),Z3984,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,(R (R Z4973 u76 76) u90 90),Z1401,Z1401⟩,⟨(R u44 Z2252 44),(R (R Z5720 u38 38) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3153 127),Z7116,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z720,(R Z4266 u86 86),Z720,Z720⟩,⟨Z1520,Z5145,Z1520,Z1520⟩,⟨(R u113 Z2530 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z7264 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4412 u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1617,(R Z5202 u86 86),Z1617,Z1617⟩,⟨(R u113 Z2575 113),Z6123,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3566,Z7641,(R u1 Z212 1)⟩,⟨Z1069,Z4761,Z1069,Z1069⟩,⟨(R Z1922 u102 102),(R Z5352 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),Z6535,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3767,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1282 u90 90),Z4886,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2143,(R Z5531 u90 90),Z2143,Z2143⟩,⟨Z3018,Z6944,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z631 15),(R Z4096 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1442 u90 90),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2347 u111 111),(R (R Z5797 u38 38) u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3208,(R (R Z7181 u18 18) u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R (R (R Z7291 u18 18) u82 82) u116 116),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4542,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5232 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,(R (R Z6186 u18 18) u82 82),Z2665,Z2665⟩⟩,⟨⟨(R Z270 u38 38),Z3620,(R Z7766 u116 116),(R Z270 u38 38)⟩,⟨(R Z1097 u18 18),(R Z4786 u86 86),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R Z2025 u111 111),(R (R (R Z5385 u38 38) u86 86) u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2884,Z6623,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z452 65),Z3829,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1310 u18 18),(R (R Z4923 u76 76) u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2169,(R Z5574 u90 90),Z2169,Z2169⟩,⟨Z3071,(R (R Z7044 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z688,(R (R Z4156 u38 38) u102 102),Z688,Z688⟩,⟨Z1483,(R Z5076 u86 86),Z1483,Z1483⟩,⟨(R u112 Z2386 112),Z5820,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3225,(R (R (R Z7199 u18 18) u82 82) u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,(R Z7491 u88 88),(R u1 Z103 1)⟩,⟨Z961,(R (R Z4620 u38 38) u102 102),Z961,Z961⟩,⟨(R Z1786 u36 36),(R (R Z5278 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3666,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1181,Z4805,Z1181,Z1181⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z5418 u90 90),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R u113 Z2947 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3875,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,(R (R Z4951 u76 76) u86 86),Z1388,Z1388⟩,⟨(R u44 Z2192 44),Z5662,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7086 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z708,Z4242,Z708,Z708⟩,⟨Z1508,(R Z5112 u90 90),Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R (R Z5962 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3524,(R (R Z7519 u88 88) u116 116),(R Z164 u36 36)⟩,⟨Z995,(R (R Z4735 u76 76) u86 86),Z995,Z995⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5322 u86 86),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2781,(R Z6375 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z365,Z3701,Z365,Z365⟩,⟨Z1198,Z4846,Z1198,Z1198⟩,⟨Z2115,(R (R Z5478 u38 38) u102 102),Z2115,Z2115⟩,⟨Z2989,(R (R Z6901 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),Z4008,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1405,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1405,Z1405⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z5726,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3164 127),Z7133,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1542,(R (R Z5159 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z6063,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R (R Z7272 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R (R Z4436 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1630,(R Z5208 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2597 49),Z6143,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3578,Z7696,(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),Z4769,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1993,(R Z5361 u86 86),Z1993,Z1993⟩,⟨(R u127 Z2852 127),Z6555,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,⟨Z1287,Z4896,Z1287,Z1287⟩,⟨(R u44 Z2147 44),(R Z5539 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3031 63),(R Z6955 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4118 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5040 u76 76),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2358,(R (R Z5802 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3212,(R (R Z7186 u18 18) u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R Z7309 u88 88),(R u65 Z63 65)⟩,⟨Z917,(R (R Z4592 u38 38) u102 102),Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u36 36),(R (R Z6195 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z275,Z3637,Z7842,Z275⟩,⟨Z1130,(R Z4791 u86 86),Z1130,Z1130⟩,⟨Z2030,(R Z5390 u86 86),Z2030,Z2030⟩,⟨(R (R Z2907 u88 88) u116 116),Z6659,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z465,Z3842,Z465,Z465⟩,⟨Z1343,(R Z4929 u76 76),Z1343,Z1343⟩,⟨Z2179,Z5605,Z2179,Z2179⟩,⟨(R u44 Z3085 44),(R (R Z7049 u18 18) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z692,Z4186,Z692,Z692⟩,⟨Z1495,(R Z5085 u86 86),Z1495,Z1495⟩,⟨(R Z2399 u102 102),Z5827,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3229,(R (R (R Z7203 u18 18) u82 82) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R Z7501 u88 88),(R u65 Z117 65)⟩,⟨Z967,Z4652,Z967,Z967⟩,⟨Z1791,(R (R Z5283 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2744 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3682,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1186,Z4811,Z1186,Z1186⟩,⟨Z2083,(R Z5428 u90 90),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3880,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1393,(R Z4955 u76 76),Z1393,Z1393⟩,⟨Z2235,(R (R Z5678 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u63 Z3126 63),(R Z7091 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z712,Z4248,Z712,Z712⟩,⟨Z1512,Z5127,Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z5991,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z173,Z3536,(R Z7527 u88 88),Z173⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4740 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1871,(R (R Z5327 u86 86) u90 90),Z1871,Z1871⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6399 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z374,Z3727,Z374,Z374⟩,⟨Z1202,Z4853,Z1202,Z1202⟩,⟨Z2130,Z5506,Z2130,Z2130⟩,⟨Z2994,(R (R Z6906 u18 18) u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u44 Z574 44),Z4040,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1409,(R Z4999 u76 76),Z1409,Z1409⟩,⟨Z2316,Z5735,Z2316,Z2316⟩,⟨Z3177,Z7159,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z734 15),(R Z4308 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1550 u86 86),(R (R Z5164 u38 38) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),Z6079,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34470 ok34470)
