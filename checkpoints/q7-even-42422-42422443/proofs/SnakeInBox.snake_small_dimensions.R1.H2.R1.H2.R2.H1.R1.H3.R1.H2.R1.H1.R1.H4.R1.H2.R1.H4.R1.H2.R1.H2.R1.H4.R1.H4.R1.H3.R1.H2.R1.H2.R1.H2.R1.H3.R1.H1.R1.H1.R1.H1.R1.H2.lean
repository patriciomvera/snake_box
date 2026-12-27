import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34561 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522847) (lf 8560262117887677497380) (lf 90117)) (node (lf 10773348921001831055364) (lf 1008913531397734458) (lf 9003074076237361938520) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 13825114190) (lf 14698537163) (lf 14698537163)) (node (lf 7584161833) (lf 122610042732600) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624254603) (lf 3539279) (lf 882808885621522480) (lf 13624254603)) (node (lf 1053944578863022218) (lf 105562780467216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 927847084408291392) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946225) (lf 129749620490303) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 972880879511109688) (lf 7748434236364146507923)) (node (lf 134152365310100) (lf 819750793317302296) (lf 134152365310100) (lf 134152365310100)) (node (lf 1835225) (lf 891817738975625228) (lf 1835225) (lf 1835225)) (node (lf 66528305946681) (lf 7969876222341210996748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506840682645) (lf 1008913529384468508) (lf 9002920942854914785348) (lf 121506840682645)) (node (lf 516155) (lf 95668786282536) (lf 516155) (lf 516155)) (node (lf 843877) (lf 105014500982822) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 7969939277134040809492) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3359023) (lf 972868784883171366) (lf 1204363)) (node (lf 100616656707719) (lf 119857706909780) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906414733) (lf 138552827412566) (lf 15906414733) (lf 15906414733)) (node (lf 8255266859) (lf 1062954528037240892) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731940491) (lf 3359067) (lf 909835981346619440) (lf 9731940491)) (node (lf 855780147877691534) (lf 864770298930003984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 8043744299713359953998) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 1044957723592818776) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677910035) (lf 13087408144) (lf 111056043720760) (lf 1677910035)) (node (lf 1107989974220062870) (lf 113255335444504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 860280997248581652) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 7748371182666264117268) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 13087752250) (lf 8707908145663846449220) (lf 221207)) (node (lf 140750441922720) (lf 819747496795750440) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892515) (lf 909832139498405930) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 7969741127546529169444) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3211577) (lf 1044928579018096682) (lf 10000375941)) (node (lf 57727649128487) (lf 123156242038880) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717255) (lf 8855301942174068244526) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 1044957722250641476) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3162467) (lf 134148203872304) (lf 13892722831)) (node (lf 11216124835161333678120) (lf 79172890951696) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135804116066455) (lf 1008926169741606996) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315731) (lf 1099005860212703327) (lf 16846315731) (lf 16846315731))) (node (node (lf 5973155865) (lf 1597464) (lf 1098999263142838328) (lf 5973155865)) (node (lf 67624059232307) (lf 1080983764853276696) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890977949) (lf 972858889748545556) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 882786895388934164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 16107044899) (lf 8707836089169320017990) (lf 1564815)) (node (lf 127008023109831) (lf 105564793733166) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 107758515421232) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 882795691481956388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2751668231) (lf 3178821) (lf 97861903990832) (lf 2751668231)) (node (lf 127554691580068) (lf 7600761199080276983824) (lf 127554691580068) (lf 127554691580068)) (node (lf 7583965201) (lf 1080963973643927606) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 1098987168514957382) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662170764) (lf 3506545) (lf 972875381952938034) (lf 87970662170764)) (node (lf 133602945163411) (lf 11274616856) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882073) (lf 1135039055815180400) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 891789696731316236) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 13087211544) (lf 9002956967253887303740) (lf 1286173)) (node (lf 68723839311931) (lf 10469670940) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 882795693293994020) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 7748515297854340235284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813469) (lf 1080971124630487086) (lf 1062968266563715152) (lf 15100813469)) (node (lf 7047094341) (lf 138550679928886) (lf 7047094341) (lf 7047094341)) (node (lf 6912794663) (lf 882810542271004722) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 8117450188125295378468) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 8707908128071660404772) (lf 155655)) (node (lf 15369314469) (lf 1135014320964337722) (lf 15369314469) (lf 15369314469)) (node (lf 14698504331) (lf 13825409102) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 127556167467064) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624369291) (lf 3162451) (lf 1044938474622779440) (lf 13624369291)) (node (lf 26941189349391) (lf 123154966773776) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369477) (lf 981890279936835648) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084186161) (lf 134148203995216) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46731190509587) (lf 3539325) (lf 1098981670956531768) (lf 46731190509587)) (node (lf 31339772796967) (lf 927841584031383576) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 945860934504169484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 990868890010124300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572181645) (lf 11275624488) (lf 1044942872669454404) (lf 121506572181645)) (node (lf 1564859) (lf 113260972589096) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 909832139229970470) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 8117540251321749930004) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 882796791798988838) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 981902379597906006) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129755929673868) (lf 138553095848026) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906726091) (lf 909834883244310596) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537279629) (lf 3244381) (lf 1044943972181000240) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 864770301345923088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 8855419053356566134862) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 1044956072647655516) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 927831143100301328) (lf 127550328799288) (lf 5838921751)) (node (lf 66524816023607) (lf 1080977167783411736) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 105013293023252) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 81367618945044) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 13826023502) (lf 7969903275824812474438) (lf 86441664369572614215221262)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 972870984376451114) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 801730896981262372) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8117450191423830261802) (lf 13221666949)) (node (lf 31339370061861) (lf 756683904919994384) (lf 31339370061861) (lf 31339370061861)) (node (lf 999912930287337614) (lf 8855274924974350483510) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1639378441600868452) (lf 1098986069003329604) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13892706439) (lf 3424615) (lf 1098993765584617520) (lf 13892706439)) (node (lf 63225878470707) (lf 963849493148254224) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061472918) (lf 8855419057754612645974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 1946378251) (lf 107215269134360) (lf 7305793462074738245692) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 123153356161048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 1044916484390510612) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 945837291111645204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830105) (lf 1335416) (lf 9003056051943247773766) (lf 2214830105)) (node (lf 1035941177349128326) (lf 119858445107246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 5369225264) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 972867685371543588) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3342661) (lf 1098976173398310960) (lf 335889)) (node (lf 15570641060) (lf 92368640737296) (lf 15570641060) (lf 15570641060)) (node (lf 50033618231379) (lf 8855446061760190873654) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 990902981514461258) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 3277173) (lf 7748515314347014651954) (lf 1543675923)) (node (lf 12685041813) (lf 92367030124568) (lf 12685041813) (lf 12685041813)) (node (lf 8120901717) (lf 115461539487826) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 972854491231944716) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 10469531676) (lf 8707908141265799938108) (lf 51131384569877)) (node (lf 12953559227) (lf 131951865233436) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095537232) (lf 90166329475108) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513900345000124) (lf 891794095449096212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1008911880453062800) (lf 927848737836482614) (lf 1098999263142838352) (lf 1008911880453062800)) (node (lf 860229) (lf 123157785346106) (lf 860229) (lf 860229)) (node (lf 15638257863) (lf 990896933328093234) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 7969885242734605287460) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 846767993437683750) (lf 1106053)) (node (lf 56628540203047) (lf 981897981551394894) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722117) (lf 15033172052) (lf 14832722117) (lf 14832722117)) (node (lf 128108541542568) (lf 134153237332024) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944059559947) (lf 3342675) (lf 909834881834975280) (lf 15944059559947)) (node (lf 61026049810471) (lf 6715398548333900709904) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045651) (lf 9298167925027583557696) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184976) (lf 1044950575089516626) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182981046451145187346) (lf 3441023) (lf 972885277557686328) (lf 10182981046451145187346)) (node (lf 65424633258023) (lf 1080963973643681816) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 1044940126306500620) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 8117540246923703418892) (lf 2056315) (lf 2056315))) (node (node (lf 8117288054694580748428) (lf 11678277678) (lf 8117513256112264724548) (lf 8117288054694580748428)) (node (lf 35738222010417) (lf 123156577386536) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 1062954526560845862) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 9003001981259928535060) (lf 2056383) (lf 2056383)))) (node (node (node (lf 303109) (lf 3227955) (lf 846770192460939306) (lf 303109)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 16107110512) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 945863686705791044) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973575) (lf 3318163) (lf 972888576092618800) (lf 1140973575)) (node (lf 35737416622097) (lf 8265069165716397735952) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 1008919574282502222) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 1062970465587028060) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642887) (lf 981891930814890000) (lf 990907372917112888) (lf 14429642887)) (node (lf 35737953443865) (lf 119852807913496) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767837) (lf 891817739512496148) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 945837291111579668) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 1597524) (lf 990900775847329862) (lf 1564833)) (node (lf 1728707) (lf 1008898681950863400) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1062954526829281322) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 909817289648767012) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 581639) (lf 3350935) (lf 972870983906623530) (lf 581639)) (node (lf 57728185999397) (lf 927820693310210064) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223439) (lf 8043645207327418089526) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 122608834707526) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 3260781) (lf 1098997064119550000) (lf 26939175854093)) (node (lf 12550856883) (lf 8855446040869469945872) (lf 12550856883) (lf 12550856883)) (node (lf 5973401685) (lf 1008923972329013334) (lf 5973401685) (lf 5973401685)) (node (lf 13724936103172250681444) (lf 8559955859918876213260) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537361555) (lf 117658683621400) (lf 9002893916859104002108) (lf 10537361555)) (node (lf 138001260109995) (lf 8264898035527627112476) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520860) (lf 1098959680724262932) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180221) (lf 1098959680723943444) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214797329) (lf 16913031292) (lf 1098989367538090058) (lf 2214797329)) (node (lf 7047012421) (lf 138550143057966) (lf 7047012421) (lf 7047012421)) (node (lf 15906676901) (lf 120959097602096) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 1098968476816965668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3162443) (lf 111055640920112) (lf 1006739467)) (node (lf 10994736874783047434250) (lf 7600815242275805528080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 7896134307331279798330) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 115455096930384) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3375481) (lf 1098976173398556722) (lf 5570453523)) (node (lf 16443138197) (lf 12885426200) (lf 16443138197) (lf 16443138197)) (node (lf 6510288921) (lf 860278797688422412) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 9002812825677532119052) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 837759151358033948) (lf 7969885260326791331908) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 8043645193033766928412) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471083827036192) (lf 1044940127917113380) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056887) (lf 7748542319452104507412) (lf 1056887) (lf 1056887))) (node (node (lf 417827) (lf 1080963977066709046) (lf 8117540285406610391122) (lf 417827)) (node (lf 860249) (lf 113262583201856) (lf 860249) (lf 860249)) (node (lf 16577781959) (lf 107764957872184) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 972867685371740196) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1044926379994775590) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1080977173353726030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722061) (lf 119861129461846) (lf 14832722061) (lf 14832722061)) (node (lf 7449976939) (lf 945860937725395004) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094371930122) (lf 3408215) (lf 990899676335603760) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 8043600150440423374864) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1008919572671791182) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 1098993770618060882) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312403) (lf 107212047581200) (lf 1098986069003108408) (lf 10537312403)) (node (lf 135801968418983) (lf 981890277923356696) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 1098983321835044876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 738671705970737172) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615890572) (lf 12215148598) (lf 8707836088069808390212) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 6715398561528040243240) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876131) (lf 105014769418282) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 747687701318516772) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 6936777505910978658346) (lf 4630618117)) (node (lf 2751782949) (lf 1080983770423492698) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465414) (lf 819750795330633774) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 990899682979577924) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3473761) (lf 118753162035248) (lf 5301985295)) (node (lf 62126769446953) (lf 963849490866536464) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415315) (lf 1135020364117508174) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 1062977062656868447) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825410069) (lf 107212852920344) (lf 1062968266563715128) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 1008923970718318616) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839366271999406669852) (lf 81370236452884) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 1062930883168043028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 15033172003) (lf 7969939304621831503942) (lf 1564827)) (node (lf 1630279) (lf 8855446054063609479208) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 103358321360944) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 1044925280483147812) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 9003001993354556440618) (lf 11208417415)) (node (lf 7046832169) (lf 79172890460176) (lf 7046832169) (lf 7046832169)) (node (lf 53331750412305) (lf 9298023804341949300790) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 1044943978019749958) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5436219409) (lf 3408241) (lf 1062977062656868400) (lf 5436219409)) (node (lf 16308986035) (lf 9298239956233342550032) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769431) (lf 1080983765390327898) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936103172250566740) (lf 7969732107153134878732) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550627475) (lf 123156241842200) (lf 1044938474622943292) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 100066027552796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 860285396368900132) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 9002857866071852417044) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830161) (lf 981891932828155950) (lf 972892974139195472) (lf 6509830161)) (node (lf 663623) (lf 12214501430) (lf 663623) (lf 663623)) (node (lf 9003074085041038983332) (lf 129749620613168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033517067) (lf 3342667) (lf 120952453529648) (lf 5033517067)) (node (lf 129205167022219) (lf 9297915697060171284496) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092909203) (lf 7896134310629814681664) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 120952655151184) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3539321) (lf 9003056040948131495986) (lf 14161191059)) (node (lf 16443023509) (lf 15033171992) (lf 16443023509) (lf 16443023509)) (node (lf 15034163414) (lf 105012756152332) (lf 15034163414) (lf 15034163414)) (node (lf 1112522164304265398) (lf 846753701128798220) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86322065875085) (lf 89620667334684) (lf 909834882237677636) (lf 86322065875085)) (node (lf 139101174472861) (lf 927827293198991388) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942040) (lf 1098968476817285156) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1007711) (lf 990873288056635412) (lf 1007711) (lf 1007711))) (node (node (lf 1466531) (lf 927848738104918074) (lf 9003002015344788996178) (lf 1466531)) (node (lf 12175256455500754599946) (lf 123158187999296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642343) (lf 115461539381304) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 1098968476817162276) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 8707836070477622345764) (lf 155653)) (node (lf 10773348921001831055364) (lf 1080966176089964602) (lf 9003074085033454960744) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 119860592590926) (lf 15772278987) (lf 15772278987)) (node (lf 8121032745) (lf 120959097602104) (lf 8121032745) (lf 8121032745))) (node (node (lf 11476787339) (lf 3211601) (lf 103359462211632) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 113259361976336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 9298086860234290741312) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926084186217) (lf 129755190755408) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1220629) (lf 3416479) (lf 990895278289027128) (lf 1220629)) (node (lf 1098981675118133396) (lf 864786790262095896) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1794139) (lf 909832137485139980) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 891789697402585100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638221) (lf 1134996726765027356) (lf 945863679390908484) (lf 103914654638221)) (node (lf 516151) (lf 100066832859176) (lf 516151) (lf 516151)) (node (lf 876645) (lf 860290894061338662) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 8117513229723985657876) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3506479) (lf 1044926379994841126) (lf 1597579)) (node (lf 127005875314855) (lf 123158389325908) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611341) (lf 123159932829786) (lf 15906611341) (lf 15906611341)) (node (lf 7181262891) (lf 1098983325056270396) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246859) (lf 3391835) (lf 108857020432432) (lf 10537246859)) (node (lf 1071961176664260774) (lf 8043645186436697161744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 8265105228598277226574) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541484) (lf 1062968266563772504) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677910023) (lf 878297594512916496) (lf 972888576092618808) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 963883575726948376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 105013292957716) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 8117306064141126238228) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 12886237248) (lf 9003056050843736145988) (lf 221199)) (node (lf 565315) (lf 819747499211669544) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 105014769614890) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 8560036937906308562980) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 7969840210036866383914) (lf 11074117765)) (node (lf 3825541159) (lf 1135030264486920288) (lf 3825541159) (lf 3825541159)) (node (lf 113813078204559) (lf 8855364992568851546158) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639371844329750628) (lf 1062957277017636932) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11745222795) (lf 3260771) (lf 990907372917112880) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 1134986279256752144) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 1080983764853276756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315699) (lf 1099005867393450088) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210772) (lf 107214597963800) (lf 1062977062656868408) (lf 84628054252200188107210772)) (node (lf 32439015923739) (lf 119854821228568) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 990896931314827284) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419772) (lf 891794094777892884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826959) (lf 16107462768) (lf 9002983994349209714758) (lf 1826959)) (node (lf 118211393151111) (lf 113261375242286) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 108864469516336) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 891802890870915108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677860869) (lf 3227973) (lf 972875381952888880) (lf 1677860869)) (node (lf 127554691580068) (lf 702640712344371216) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192721) (lf 100063611879478) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 111063492853834) (lf 7584210991) (lf 7584210991))) (node (node (lf 10738606222) (lf 3539313) (lf 1044932977064607794) (lf 10738606222)) (node (lf 133603213598867) (lf 819747494782369816) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288981) (lf 105015306608690) (lf 6510288981) (lf 6510288981)) (node (lf 8121147507) (lf 909804095509233676) (lf 8121147507) (lf 8121147507))) (node (node (lf 33537051025429) (lf 138551552344088) (lf 8560280145480326545468) (lf 33537051025429)) (node (lf 68723570860061) (lf 117658213859356) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 891817740586237988) (lf 1827023) (lf 1827023)) (node (lf 139104127525053) (lf 7969876226739257507860) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953329809) (lf 1135014320159031342) (lf 1098997064119550032) (lf 12953329809)) (node (lf 663621) (lf 105565599039546) (lf 663621) (lf 663621)) (node (lf 108203214782563847118569510) (lf 97862910869554) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178773) (lf 8707745998485074772004) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 9003074047650059616292) (lf 155659)) (node (lf 1026913085091496068) (lf 113260637093966) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314800843) (lf 138552290541646) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 127550328922168) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624500363) (lf 3195219) (lf 1062952873400696880) (lf 13624500363)) (node (lf 26941189316623) (lf 131951059927056) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610195) (lf 9298140903429819285568) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722499121) (lf 972892974609006674) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15944596496389) (lf 3359103) (lf 891820483057057848) (lf 15944596496389)) (node (lf 65424767508531) (lf 100061195714584) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 972882532268441612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643491687329514818043960) (lf 1044912086343876620) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121508719730837) (lf 11274838056) (lf 1062957271447371844) (lf 121508719730837)) (node (lf 1564855) (lf 11274977320) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 105014501179430) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 9002983966861419020308) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3326257) (lf 1044926379995037734) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1008923975214694486) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137682572) (lf 131956428636256) (lf 129757137682572) (lf 129757137682572)) (node (lf 15906726059) (lf 107757508788287) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3277149) (lf 1062958370958917680) (lf 10537246853)) (node (lf 35737416622121) (lf 927820693713305616) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045589) (lf 981897976518230094) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255348851) (lf 1044956066809110620) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159251) (lf 927848735286345744) (lf 129749620490296) (lf 12282159251)) (node (lf 31339772715033) (lf 113257751363608) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 860290892853379092) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 846758097833033748) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 688163) (lf 9002920943954426413126) (lf 1319067)) (node (lf 1614019) (lf 864783495485456424) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 990896932791222314) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 90163711967268) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 9002893906963499352106) (lf 13221798021)) (node (lf 3288670245) (lf 9663873040) (lf 3288670245) (lf 3288670245)) (node (lf 1071978770998050958) (lf 9297996782744185028662) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091627) (lf 909835989198389318) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892968591) (lf 3211625) (lf 990910671452045360) (lf 13892968591)) (node (lf 11289668611578869858322) (lf 8265123208911926280208) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 981902374564741206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867123) (lf 666609713886167052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3959660571) (lf 113260637044760) (lf 882808886426894396) (lf 3959660571)) (node (lf 103916399648939) (lf 131949449314328) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 1044957719029415956) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245789) (lf 972858889278521364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214830097) (lf 983107) (lf 972888576092667978) (lf 2214830097)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 12818448432) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 990882084149461028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 335897) (lf 3162439) (lf 103358120001584) (lf 335897)) (node (lf 1400875) (lf 6420223621556246741008) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 1008906380142968886) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 1044946177043005514) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 3309941) (lf 9002893911361545863218) (lf 1812111379)) (node (lf 16443220147) (lf 11677319192) (lf 16443220147) (lf 16443220147)) (node (lf 5973385241) (lf 120959097626716) (lf 5973385241) (lf 5973385241)) (node (lf 7986798647) (lf 990868890009862156) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569869) (lf 13087506460) (lf 9003074060844199149628) (lf 51131384569869)) (node (lf 106115557187741) (lf 10469965852) (lf 106115557187741) (lf 106115557187741)) (node (lf 106389051217826615441096736) (lf 945860936114782244) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9445872513899808129212) (lf 7748524305053594992660) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 107214598209590) (lf 1062977062656868432) (lf 303139)) (node (lf 7047159889) (lf 131953878499386) (lf 7047159889) (lf 7047159889)) (node (lf 15638257831) (lf 1044932977064927282) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 8560181053094384680996) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 882796790993518630) (lf 1138821)) (node (lf 56628540137479) (lf 1008919577168183374) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906463941) (lf 16107044948) (lf 15906463941) (lf 15906463941)) (node (lf 131957033582760) (lf 882810542942093372) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 15944059559941) (lf 3391829) (lf 107757508788272) (lf 15944059559941)) (node (lf 91277957943850287122169870) (lf 7084333429808762830864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 1080969471739166784) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225898279995991999184944) (lf 1044950569250971730) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 990899676335603768) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 100063611633688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 1044912086343999500) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 8707836057283482812428) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615939732) (lf 11677491246) (lf 9002956971651933814852) (lf 8117414157133615939732)) (node (lf 35737953509409) (lf 131952670539816) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925349) (lf 1098983323579875366) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 8707908119275567382548) (lf 2023663) (lf 2023663)))) (node (node (node (lf 565253) (lf 3277107) (lf 882798990016774186) (lf 565253)) (node (lf 1384489) (lf 117658683899990) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 138554572243056) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 945863680263340100) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3375457) (lf 990902974870536240) (lf 3154255887)) (node (lf 62126769446959) (lf 8855364976076177129488) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 9298167932724164952142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7718199347) (lf 1098999268176199772) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 1008895936393117712) (lf 1098993765584617528) (lf 14429905047)) (node (lf 66524816023593) (lf 123151745450008) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 891794096455729172) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 972858889278455828) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826977) (lf 14362632278) (lf 1044943972181082182) (lf 1826977)) (node (lf 1613893) (lf 92367030485032) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1098983323848310826) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 90165322580004) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 1044928579018293290) (lf 4765048839)) (node (lf 7046766629) (lf 79170474541072) (lf 7046766629) (lf 7046766629)) (node (lf 7583965263) (lf 8265006136212335362102) (lf 7583965263) (lf 7583965263)) (node (lf 16175177957) (lf 972886377539240006) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 3342701) (lf 1044956066809086000) (lf 3288473613)) (node (lf 12282388627) (lf 1008885489422041104) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 9298167937122211463254) (lf 66526426882133) (lf 66526426882133)) (node (lf 13724936103172250681428) (lf 9002677717688710758412) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537361547) (lf 117660831105048) (lf 891816085681651772) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 756690507358601244) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 860278799299035172) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 846758099175309332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346521) (lf 878301994572759086) (lf 8117513259410799607882) (lf 4362346521)) (node (lf 581701) (lf 102266795671606) (lf 581701) (lf 581701)) (node (lf 16443547845) (lf 120952655151152) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 846766895268331556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2885787659) (lf 3244363) (lf 5369167920) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 8264898028930557345808) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 8043744288718243676218) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 118753631862864) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3424633) (lf 9002956961756329164850) (lf 10134659219)) (node (lf 12684927125) (lf 13825064984) (lf 12684927125) (lf 12684927125)) (node (lf 66526963769369) (lf 860280996711710732) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 76971183112204) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 878304192388087836) (lf 8117459212916736180292) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 8265006121918684200988) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474265) (lf 1044925280483532836) (lf 141302345474265) (lf 141302345474265)) (node (lf 1056879) (lf 9002920916466635718676) (lf 1056879) (lf 1056879))) (node (node (lf 1351843) (lf 1080971125167358006) (lf 8560262143176444936274) (lf 1351843)) (node (lf 12101532535098593296452) (lf 12885590080) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16577781927) (lf 107758515421240) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 990882084149657636) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 6936777503711955402790) (lf 1138823)) (node (lf 100617059377319) (lf 113260637388878) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463885) (lf 123159664394326) (lf 15906463885) (lf 15906463885)) (node (lf 8255283307) (lf 990896933999181884) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094170578948) (lf 3424599) (lf 1044942872669356080) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 8855256889685120040976) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076869) (lf 1080977167783460942) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419347177) (lf 1098993765584724050) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312389) (lf 9663963152) (lf 108857020432440) (lf 10537312389)) (node (lf 855784546461073558) (lf 1008911876090232856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 1098955282677751820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 738671706507608084) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 12214362166) (lf 9002983993249698086980) (lf 270363)) (node (lf 106115624304800) (lf 7084333443002902364200) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925351) (lf 860290894329774122) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 747687701855387684) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 9002812842170206535722) (lf 2483200005)) (node (lf 57727112241189) (lf 1135026965952036954) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 8855256906177794457646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 990899676537126980) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956875) (lf 3490145) (lf 120952453726256) (lf 9731956875)) (node (lf 62125695639569) (lf 981863889644453904) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415303) (lf 981902372551442516) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 1062977070374420584) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972893717) (lf 286744) (lf 1098997064119550008) (lf 5972893717)) (node (lf 11511308769138242289688) (lf 1080981565829988376) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12839492374438441861148) (lf 945860935041040404) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 1098959680723877908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826971) (lf 15033720928) (lf 9002956972751445442630) (lf 1826971)) (node (lf 5839118407) (lf 9298167911833444024360) (lf 5839118407) (lf 5839118407)) (node (lf 7315693637) (lf 105015977410608) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 1062939679261065252) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 97860293378096) (lf 13355901063)) (node (lf 7046897705) (lf 1134986279256260624) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434513) (lf 8265069186607118663734) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1044943972181205062) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170764) (lf 3441009) (lf 1099005860212703280) (lf 87970662170764)) (node (lf 16308920467) (lf 10469212184) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348761) (lf 9298239996915272777818) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549875) (lf 76969572433932) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 123158389325848) (lf 1062952873400860732) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 102265050841116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 105014366765092) (lf 778319) (lf 778319)) (node (lf 141304224653501) (lf 7305793440084505690132) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6510092321) (lf 1008913530592428078) (lf 1098993765584617552) (lf 6510092321)) (node (lf 729159) (lf 123157516910646) (lf 729159) (lf 729159)) (node (lf 1892455) (lf 134153237332016) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 882795692287361060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 127550328602672) (lf 9597722763)) (node (lf 837765199679471754) (lf 95667175669776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361344659) (lf 8043708263219759530048) (lf 133605361344659) (lf 133605361344659)) (node (lf 8855513644349823500462) (lf 127556167467088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3187075) (lf 9003074055346641010738) (lf 14161207443)) (node (lf 103366039732372) (lf 16107044888) (lf 103366039732372) (lf 103366039732372)) (node (lf 15034163414) (lf 860290892316508172) (lf 15034163414) (lf 15034163414)) (node (lf 66528440393785) (lf 7969840193544191967244) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572230805) (lf 107212853379100) (lf 7748542345840383574084) (lf 121506572230805)) (node (lf 16980091037) (lf 8043744272225569259548) (lf 16980091037) (lf 16980091037)) (node (lf 1013431976714764448) (lf 860280998456541222) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 974959) (lf 1044916484390387732) (lf 974959) (lf 974959))) (node (node (lf 1351717) (lf 102265520816186) (lf 8707854113463434182744) (lf 1351717)) (node (lf 12175328513094792527882) (lf 131954281152576) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642341) (lf 115455096930360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 8117513238520078680100) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 8560280132286187012132) (lf 286725)) (node (lf 1315106069256880132) (lf 1080971125435793466) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 123159127523406) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 120952655151160) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 3293521) (lf 972880879511109680) (lf 13624270987)) (node (lf 1433647) (lf 9664364560) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 105561170018368) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129722695761) (lf 129749620613200) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496403) (lf 3441021) (lf 1044938474622779448) (lf 15944596496403)) (node (lf 134153036398740) (lf 1080959575597105176) (lf 134153036398740) (lf 134153036398740)) (node (lf 51133398278219) (lf 105012756348940) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 909804095912099852) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719763613) (lf 1135014318951071772) (lf 972885277557784644) (lf 121508719763613)) (node (lf 516143) (lf 102265856147496) (lf 516143) (lf 516143)) (node (lf 942181) (lf 882810541465698342) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 8707809040083765051412) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3178801) (lf 1062940778772758566) (lf 1335443)) (node (lf 100617059360903) (lf 131954482479188) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137682628) (lf 131956025983066) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040960235) (lf 891820491177246788) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3490139) (lf 972886377069330480) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 8265006115321614434320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 963883578008715342) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663541480) (lf 1098997064119550015) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 118753162035256) (lf 3691192343)) (node (lf 35737953558569) (lf 981897974504865816) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 81370236190740) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 9002749779680795328532) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 12885450816) (lf 9003074065242245660740) (lf 778267)) (node (lf 581699) (lf 864783493069537320) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 93464864358442) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 765702099828031524) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7453367404769078444074) (lf 13221601413)) (node (lf 57728185999399) (lf 131952335061104) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 9298140893534214635566) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600868458) (lf 1062957271447494724) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892706443) (lf 3309923) (lf 1044950569250865200) (lf 13892706443)) (node (lf 11216124835161333628944) (lf 8043744265628499492880) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8191327264458147414166) (lf 1080987063388209236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 1099008064269221996) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 102265520603160) (lf 1099005860212703288) (lf 1269787)) (node (lf 67623924949035) (lf 1135026961187029016) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 990873288258060308) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 909808493555810324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 16107044931) (lf 8707854103567829532742) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 11677630510) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 111063492804656) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 90165322645540) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751668241) (lf 3260741) (lf 990889780730806320) (lf 2751668241)) (node (lf 127554691580068) (lf 8043483056850111528976) (lf 127554691580068) (lf 127554691580068)) (node (lf 12396716473473078771728) (lf 8855419040162426601526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449927727) (lf 111057050402890) (lf 7449927727) (lf 7449927727))) (node (node (lf 10738606220) (lf 3178869) (lf 1098976173398360114) (lf 10738606220)) (node (lf 8929061901273685835922) (lf 864783491727163416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769429) (lf 12818571320) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 76971183046668) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 10469269532) (lf 8707854098070271393852) (lf 33537050976269)) (node (lf 68723839311901) (lf 119857237147676) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 909832139095752740) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8117450179329202356244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100813457) (lf 837769597188259894) (lf 1044956066809086032) (lf 15100813457)) (node (lf 7047159877) (lf 113262180548666) (lf 7047159877) (lf 7047159877)) (node (lf 16040927463) (lf 945860937054306354) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 9002893903664964468772) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3326245) (lf 6936741474914936373286) (lf 548875)) (node (lf 1368103) (lf 113262784577614) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 14362001492) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992019110461608) (lf 127558314950712) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 1098981670956531760) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 9664659472) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972369429) (lf 8855446067257749012544) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129454063665) (lf 990907379560972370) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 3383707) (lf 107757508788280) (lf 46731190542357)) (node (lf 65424767508519) (lf 981884780365135896) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 972854491702034444) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445145505848) (lf 1062926485121794060) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730829) (lf 13087604776) (lf 1098986069003206724) (lf 121508719730829)) (node (lf 1564847) (lf 117659019165736) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 91265841102886) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 8560280123490093989908) (lf 2056431) (lf 2056431)))) (node (node (node (lf 106501) (lf 3162419) (lf 8560262118987189125158) (lf 106501)) (node (lf 8486285992611741450374) (lf 1008923977362178134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970471896088716) (lf 15033368672) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943819) (lf 107764957970500) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3293533) (lf 111056043720752) (lf 702640716170477700)) (node (lf 26941189333009) (lf 7896134284241535614992) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 9298140911126400680014) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 1044957723861254236) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 107212048072720) (lf 134148203872312) (lf 14429642899)) (node (lf 66524279136297) (lf 1135020364117164056) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 882810540257738772) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 882786895388868628) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1335380) (lf 945864778902536262) (lf 1319063)) (node (lf 1630403) (lf 8265069178910537269288) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1044940128319766570) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 882795691481890852) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3178813) (lf 891806190077001770) (lf 1105927)) (node (lf 57727649128485) (lf 819734300642705424) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998018190) (lf 7600923349557583544374) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177963) (lf 108864469598278) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 3178861) (lf 1044953867785797680) (lf 1187857)) (node (lf 11289920813158002606098) (lf 981863891657768976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777753) (lf 9298140915524447191126) (lf 1777753) (lf 1777753)) (node (lf 68727597867109) (lf 666609714423037964) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6107144219) (lf 113262784528408) (lf 8117450201319434911804) (lf 6107144219)) (node (lf 103916399583387) (lf 92369446043676) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 1062954525352886292) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245757) (lf 1044916484390191124) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4362346525) (lf 1597560) (lf 1044946171204337738) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 131953073193006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 6375997488) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 1044925280483213348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098951397380) (lf 3342663) (lf 107756703383600) (lf 9740061028098951397380)) (node (lf 32438747488267) (lf 6715371526736136437776) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 1080963974181027894) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 1044946171204460618) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3342709) (lf 9002902918560800620594) (lf 3422724115)) (node (lf 12013838485) (lf 12214255640) (lf 12013838485) (lf 12013838485)) (node (lf 66526426865689) (lf 860268902083624972) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 1044912086343614476) (lf 7986667575) (lf 7986667575))) (node (node (lf 85835946946058649289785356) (lf 819744752848519196) (lf 891820483728162884) (lf 85835946946058649289785356)) (node (lf 139101174472891) (lf 138548935098396) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095537184) (lf 972867685841567780) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9335178535360133824700) (lf 8707754996888236507156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 981891933365026870) (lf 1099005860212703312) (lf 319523)) (node (lf 729169) (lf 12483231802) (lf 729169) (lf 729169)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 9002902910864219226148) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 91264834207782) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 1008919579315667022) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13624713357) (lf 983124) (lf 13624713357) (lf 13624713357)) (node (lf 131957033566376) (lf 105015977574460) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9887580933094851559428) (lf 3424597) (lf 945863679390810160) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 8855220860888101011472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158341) (lf 963883575726997582) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991998988336) (lf 1044957723190165586) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 1044942872669356088) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 981886979388424216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 1044957718492545036) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 9002983962463372509196) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414157133615939724) (lf 13087653934) (lf 8117540277710028996676) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 11275272232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 105014769352746) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 9003056024455457079316) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 93463857463338) (lf 1409392645)) (node (lf 26940786663461) (lf 1135024766928781398) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028331806795) (lf 16912449656) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 972885284470063172) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3408225) (lf 1044946171204288560) (lf 5301739535)) (node (lf 62125695688721) (lf 927820696129224720) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215052822) (lf 1080977168320561230) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 1098999263142862940) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410071) (lf 1080953530431176720) (lf 990910671452045368) (lf 3825410071)) (node (lf 66524816023577) (lf 8053751832) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 909832138022010900) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019293) (lf 990873288056373268) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269911) (lf 14631067738) (lf 1062958370958999622) (lf 1269911)) (node (lf 11953940565910645915652) (lf 1134999473396285480) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 105015306240048) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 972867685371478052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 1062942977796210730) (lf 11208351879)) (node (lf 3825606697) (lf 981863889643962384) (lf 3825606697) (lf 3825606697)) (node (lf 5436465169) (lf 8855301946572114755638) (lf 5436465169) (lf 5436465169)) (node (lf 16980517101) (lf 1004421477447696454) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 3285391) (lf 1062970465587003440) (lf 5435957261)) (node (lf 16308953267) (lf 9298167898639304491024) (lf 16308953267) (lf 16308953267)) (node (lf 48934106603545) (lf 8855446081551400173658) (lf 48934106603545) (lf 48934106603545)) (node (lf 13724918087124272316500) (lf 738667307924226060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550643867) (lf 119857706909720) (lf 945859281344397372) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 9297915703657241051164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 860280998322323492) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 8560136008302017871892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830169) (lf 927848737299611694) (lf 8707836091368343273546) (lf 6509830169)) (node (lf 5973352519) (lf 105565330604086) (lf 5973352519) (lf 5973352519)) (node (lf 16443547813) (lf 127556167467056) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 8707709969688055742500) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3260747) (lf 115454224302128) (lf 5033271307)) (node (lf 102816082649227) (lf 8855193839290336739344) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 8855419042361449857082) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 122610042732624) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3449251) (lf 9003001997752602951730) (lf 10403094675)) (node (lf 16443220133) (lf 688152) (lf 16443220133) (lf 16443220133)) (node (lf 8120901657) (lf 105012756086796) (lf 8120901657) (lf 8120901657)) (node (lf 16577781943) (lf 972854491232010252) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 927831143905607708) (lf 8560181070686570725444) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 8043708243428550230044) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961569) (lf 1062954526426628132) (lf 123709890961569) (lf 123709890961569)) (node (lf 1056863) (lf 945837291111841812) (lf 1056863) (lf 1056863))) (node (node (lf 1368227) (lf 1135014320695902262) (lf 9002984000946279481426) (lf 1368227)) (node (lf 1663051) (lf 117660629778496) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 12818448440) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 1044925280483409956) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 9002812839971183280166) (lf 1204359)) (node (lf 96218610196615) (lf 1135020368882270286) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611397) (lf 131955757547606) (lf 15906611397) (lf 15906611397)) (node (lf 7315742795) (lf 990895278490615868) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094371930116) (lf 3473751) (lf 1062957271447273520) (lf 1206980094371930116)) (node (lf 131403384971407) (lf 819734305072136208) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672078421) (lf 113257751412814) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731837160) (lf 990910671653404760) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85771907383428) (lf 10939924496) (lf 972886377069330488) (lf 85771907383428)) (node (lf 1107989974220161190) (lf 1080969471201902616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 860277698713649172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 7231862348601457147924) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 13087719478) (lf 8707854102468317904964) (lf 270359)) (node (lf 140750441922748) (lf 8855220874082240544808) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 882810541734133802) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 7231871364596804927524) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 93463857528874) (lf 4630683653)) (node (lf 31339370061863) (lf 1080987066810892384) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929432590) (lf 8855274920576303972398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 1044942878508122180) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731956871) (lf 3514795) (lf 127550328799280) (lf 9731956871)) (node (lf 62126769446929) (lf 1008885487811330064) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441649815) (lf 1008923970718318676) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 1099005860212703295) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 1335320) (lf 1044956066809086008) (lf 48932092846101)) (node (lf 1531963) (lf 117655797940248) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 945837291984273428) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 7748434233061047418900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 15033172035) (lf 8117540278809540624454) (lf 1237135)) (node (lf 47834057990151) (lf 100067235512366) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 103360468844592) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 1098968476816900132) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 846774590507466800) (lf 13356032135)) (node (lf 128104447402149) (lf 6198808649475800924176) (lf 128104447402149) (lf 128104447402149)) (node (lf 7584096337) (lf 8855364996966898057270) (lf 7584096337) (lf 7584096337)) (node (lf 7584211051) (lf 1062958376529264710) (lf 7584211051) (lf 7584211051))) (node (node (lf 87970662170764) (lf 3457393) (lf 1099008059235991600) (lf 87970662170764)) (node (lf 102816619585683) (lf 864776894657298456) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901719) (lf 1135026961187274842) (lf 8120901719) (lf 8120901719)) (node (lf 16980549861) (lf 846753699786522636) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 131952334995480) (lf 1098981670956695612) (lf 14698111115)) (node (lf 1548349) (lf 105563585773596) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 860290893927120932) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 7453367392674450538516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813393) (lf 1080959575597105187) (lf 990910671452045392) (lf 10805813393)) (node (lf 860231) (lf 131953610063926) (lf 860231) (lf 860231)) (node (lf 7047274567) (lf 105015306289202) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 7748515306650433257508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10403029131) (lf 3457359) (lf 129749620293680) (lf 10403029131)) (node (lf 1053944579064422562) (lf 100065222246416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970954113218) (lf 8265069192104676802624) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974385) (lf 127550328922192) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 3219847) (lf 882808885621522488) (lf 14161240211)) (node (lf 134153036513444) (lf 983064) (lf 134153036513444) (lf 134153036513444)) (node (lf 1777878) (lf 882810539720867852) (lf 1777878) (lf 1777878)) (node (lf 66528306077785) (lf 8560136003903971360780) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186381) (lf 981874339434151964) (lf 7969903274725300846660) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 981870488727535644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564941984) (lf 105014500917286) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974943) (lf 1062930883168305172) (lf 974943) (lf 974943))) (node (node (lf 1315073083908046852) (lf 981886984287633466) (lf 9003002018643323879512) (lf 1315073083908046852)) (node (lf 12175328519691862294538) (lf 12885884992) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121098345) (lf 118753161895992) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 9002956954059747770404) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 9003001990056021557284) (lf 90119)) (node (lf 11342749829) (lf 1135009371618508858) (lf 11342749829) (lf 11342749829)) (node (lf 15772377291) (lf 131955220676686) (lf 15772377291) (lf 15772377291)) (node (lf 132506789404841) (lf 127550328660024) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3342673) (lf 990895278289027120) (lf 11476885643)) (node (lf 26941189349415) (lf 119856431841296) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133264076883) (lf 8043744292016778559552) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129722695729) (lf 134153237332048) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46730922074131) (lf 3506557) (lf 1062952873400696888) (lf 46730922074131)) (node (lf 1499191) (lf 864791188308672536) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 76972189941772) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950943288) (lf 972854491232206860) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386137229) (lf 11274616867) (lf 990899676335702084) (lf 103914386137229)) (node (lf 1581247) (lf 105564391079976) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 882796792805621798) (lf 827459) (lf 827459)) (node (lf 2105567) (lf 9002956945263654748180) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1098969576328593446) (lf 1597587)) (node (lf 127005875364007) (lf 13087211604) (lf 127005875364007) (lf 127005875364007)) (node (lf 120959836651660) (lf 14630715482) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846266603) (lf 891820484734795844) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940485) (lf 3178845) (lf 990900775847247920) (lf 9731940485)) (node (lf 1071961176664227982) (lf 8855301925681393827856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 9298122896727891165262) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663525096) (lf 1098997064119607384) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5838675991) (lf 878304191582781456) (lf 120952453726264) (lf 5838675991)) (node (lf 35737953558553) (lf 1008919572671741976) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 860285395295158292) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 9002776801278559600660) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 13087801408) (lf 7748542346939895201862) (lf 778263)) (node (lf 614467) (lf 8043645199630836695080) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 945860936517435434) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 7231889378995314442276) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 882798990822244394) (lf 11074183301)) (node (lf 7046766631) (lf 1135039060579942512) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998051014) (lf 7084387493895012302902) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1639378441399517284) (lf 1098986074036666436) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11745222791) (lf 3342691) (lf 1062964968028782640) (lf 11745222791)) (node (lf 1466419) (lf 8265105194513416765456) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 1099008059235991647) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 107214866432024) (lf 1099008059235991608) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 1080987063388209176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 1044940126843371540) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 81369229623316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 983075) (lf 9003002008747719229510) (lf 1318945)) (node (lf 963883583311200390) (lf 117659421818926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 111057050353712) (lf 16443580645) (lf 16443580645)) (node (lf 3252619) (lf 945846087204667428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 204817) (lf 3293509) (lf 1062947375842476080) (lf 204817)) (node (lf 15570641062) (lf 9297861653864642740240) (lf 15570641062) (lf 15570641062)) (node (lf 1728595) (lf 981884782378696758) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 972888576562495562) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3228021) (lf 9002857882564526833714) (lf 1204243)) (node (lf 12685041829) (lf 92364614205464) (lf 12685041829) (lf 12685041829)) (node (lf 53332287332377) (lf 107764958093380) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 945832893065068556) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 10940022812) (lf 9003002003250161090620) (lf 51129237020685)) (node (lf 1423205656064114716) (lf 123155772080156) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332555800657) (lf 105014366961700) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345131196) (lf 9002893894868871446548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15101075617) (lf 878307492667850806) (lf 1062970465587003472) (lf 15101075617)) (node (lf 729157) (lf 12482936890) (lf 729157) (lf 729157)) (node (lf 16577798375) (lf 972875382422962226) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 891802891542118436) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 91263223595046) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 963883583041880142) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 14630469716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 129755190755384) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 3277139) (lf 891820483057057840) (lf 1155085)) (node (lf 25841409253391) (lf 138548129792016) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 1008911877701107776) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926083956785) (lf 990907373118521426) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 945863679390810168) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 1008906378532012056) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 990896930777956364) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955257345633878072) (lf 1098955282677628940) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6936696433977169445004) (lf 11677319203) (lf 7969939303522319876164) (lf 6936696433977169445004)) (node (lf 1581121) (lf 119858042454056) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 990896932522786854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 8707854076080038838292) (lf 2056415) (lf 2056415)))) (node (node (node (lf 172037) (lf 3195187) (lf 93462246850602) (lf 172037)) (node (lf 8486322021408760414342) (lf 1080981569252753494) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137633420) (lf 138553498501216) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943787) (lf 107758515519556) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3342685) (lf 945866977925742640) (lf 1171471)) (node (lf 62125695688745) (lf 8043708236831480463376) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 8855446074954330406990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1062970471157170268) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 963877532305375248) (lf 972892974139195448) (lf 12282159239)) (node (lf 66524279136281) (lf 117653516222488) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 882786897200971796) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298289549712696230074) (lf 81369229557780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 688195) (lf 972886377069412422) (lf 1319055)) (node (lf 1663171) (lf 8855364989270316662824) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044928579018416170) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 891802890870849572) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 319495) (lf 3277117) (lf 909820588586516522) (lf 319495)) (node (lf 3825541157) (lf 864770297587499024) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092016033906830) (lf 864791189650931766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 108858027147334) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973581) (lf 3244397) (lf 1062968266563715120) (lf 1140973581)) (node (lf 11289920815357025861650) (lf 9298140877041540218896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287348821) (lf 8855446079352376918102) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867093) (lf 666609716033650700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107389979) (lf 13086916632) (lf 8707746011679214305340) (lf 6107389979)) (node (lf 138001394393259) (lf 756690504942682140) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 1098983322371915796) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 1062930883168108564) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830173) (lf 16912769148) (lf 1062960569982255178) (lf 6509830173)) (node (lf 5436399685) (lf 11677925422) (lf 5436399685) (lf 5436399685)) (node (lf 15906676933) (lf 115461539381296) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 1062939679261130788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 3375433) (lf 108856349229104) (lf 1138699)) (node (lf 10994736881380318601250) (lf 7084306408210998558736) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438002440724053245970) (lf 927843783457488954) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 1098989367538212938) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3252619) (lf 9002920932959310135346) (lf 5570207763)) (node (lf 16443138213) (lf 12482723864) (lf 16443138213) (lf 16443138213)) (node (lf 8120967257) (lf 860277698176778252) (lf 8120967257) (lf 8120967257)) (node (lf 16577880279) (lf 1062926485121531916) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 878301993364799516) (lf 7748524331441874059332) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 6863008536317934354460) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095471648) (lf 990896932388569124) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872510601273245884) (lf 9002902902068126203924) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 352291) (lf 1008913531129298998) (lf 1099008059235991632) (lf 352291)) (node (lf 860241) (lf 138550948364346) (lf 860241) (lf 860241)) (node (lf 16040911015) (lf 105015977410616) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 7969903257133114802212) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 972868784883105830) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1080977171206242382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611403) (lf 16912449620) (lf 15906611403) (lf 15906611403)) (node (lf 1925227) (lf 103360469008444) (lf 1925227) (lf 1925227))) (node (node (lf 1206973497100812292) (lf 3359063) (lf 972885277557686320) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 7084369458605781860368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 981897974504915022) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991730552880) (lf 1062964973599031378) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10182981046451145187332) (lf 3539327) (lf 1062957271447273528) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 927847081589604376) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1062954524816015372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 8560280119092047478796) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414155484147122316) (lf 12214255651) (lf 8560262135479863541828) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 138549740404776) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876163) (lf 860285396771553322) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 9003074038853966594068) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 1044928579018031146) (lf 2483134469)) (node (lf 31338833174565) (lf 1008926176385433690) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 7084369475098456277038) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 972885278027612228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239499) (lf 3440993) (lf 115454224498736) (lf 3154239499)) (node (lf 35737416572945) (lf 9298086833846011674640) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748167) (lf 9298239990318203011150) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846332147) (lf 1062977068226936936) (lf 16846332147) (lf 16846332147))) (node (node (lf 2214797333) (lf 1135014318145765392) (lf 1044953867785797688) (lf 2214797333)) (node (lf 66524279021593) (lf 981902372551442456) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492374438441861204) (lf 105013293219860) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019261) (lf 1044916484390125588) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269903) (lf 14631329882) (lf 1098987168514834502) (lf 1269903)) (node (lf 125357547602052) (lf 981877085797302312) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 12818251824) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 990882084149395492) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 9002956957358282653738) (lf 13355835527)) (node (lf 57728186064937) (lf 1008885487810838544) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192783) (lf 864791192066850870) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 990900776048754758) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398541) (lf 3375473) (lf 1098999263142838320) (lf 44533509398541)) (node (lf 12550824083) (lf 1080943083460100112) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 1008926171352268890) (lf 6510288983) (lf 6510288983)) (node (lf 13724936101522781798484) (lf 738667310071709708) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698127515) (lf 119859854393368) (lf 990895278289190972) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 95667980976156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 105014366699556) (lf 778331) (lf 778331)) (node (lf 141304224719037) (lf 8707709960891962720276) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362346513) (lf 107214061338670) (lf 9003002010946742485066) (lf 4362346513)) (node (lf 7047094343) (lf 113261912113206) (lf 7047094343) (lf 7047094343)) (node (lf 15369543845) (lf 129755190755376) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 9002857874867945439268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2885804043) (lf 3293515) (lf 118753161838640) (lf 2885804043)) (node (lf 129205167055019) (lf 756683910288834576) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 927847081992372288) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 120959097602128) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3506553) (lf 8707908135768241799218) (lf 12013707411)) (node (lf 16443220117) (lf 14362001432) (lf 16443220117) (lf 16443220117)) (node (lf 15034163414) (lf 860285394758287372) (lf 15034163414) (lf 15034163414)) (node (lf 16577650871) (lf 1044912086343680012) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 927848736091652124) (lf 9002902928456405270596) (lf 85837127663781805736230924)) (node (lf 16980123837) (lf 8855364982673246896156) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474209) (lf 1098983323445657636) (lf 141302345474209) (lf 141302345474209)) (node (lf 1007735) (lf 972858889278717972) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 864793393975787578) (lf 8707854110164899299410) (lf 1400995)) (node (lf 12175328519692063694914) (lf 119859653066816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1908841) (lf 6375997496) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 1062939679261327396) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 91264834273318) (lf 1335431)) (node (lf 127005338443943) (lf 117660831105108) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832672909) (lf 14362280022) (lf 14832672909) (lf 14832672909)) (node (lf 7315742763) (lf 1044940129527726140) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3539287) (lf 1098986069003108400) (lf 86321394720907)) (node (lf 131403384938639) (lf 7600923328666862616592) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076821) (lf 1135020364117213262) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011731837160) (lf 1044953867785855064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 9664225296) (lf 1044943972181000248) (lf 1237015)) (node (lf 1107989974220161174) (lf 105561169854488) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 860278798225293332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 738671708118220820) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 12483584058) (lf 9003002007648207601732) (lf 778273)) (node (lf 1153027620231151776) (lf 7084369471799921393704) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 891817740988891178) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 747687703466000420) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 972870983906426922) (lf 4630814725)) (node (lf 3288670247) (lf 1080987068958376032) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644899552838074382) (lf 9297996778346138517550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788193594314408036) (lf 1044942872669577284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 3539297) (lf 129749620490288) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 1080943082922999824) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 118211661586583) (lf 117655797940308) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 1099005865245966440) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825475609) (lf 548888) (lf 1062970465587003448) (lf 3825475609)) (node (lf 33539064487979) (lf 1008926169741606936) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 972882532805312532) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 9002812830075578630164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564823) (lf 15033983072) (lf 8560262136579375169606) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 102266258800686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 107764957872176) (lf 7852564549) (lf 7852564549)) (node (lf 1157563658807279808) (lf 846766893926121508) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 891803995751956615) (lf 3547567) (lf 882803388063301680) (lf 891803995751956615)) (node (lf 11342758052) (lf 85771570872336) (lf 11342758052) (lf 11342758052)) (node (lf 6510223377) (lf 927841586850152502) (lf 6510223377) (lf 6510223377)) (node (lf 7584211047) (lf 1098987168514752575) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731948684) (lf 3482023) (lf 882803388063350834) (lf 9731948684)) (node (lf 133603213631667) (lf 1008892084880637976) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973401625) (lf 9298240000213807661152) (lf 5973401625) (lf 5973401625)) (node (lf 138554908754148) (lf 882782497342357516) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14698373275) (lf 10939727896) (lf 8707809062073997606972) (lf 14698373275)) (node (lf 35738222026781) (lf 113260167282716) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 882810541331480612) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 882786896194338836) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12953329821) (lf 1080959575597277230) (lf 1044953867785797712) (lf 12953329821)) (node (lf 5973352517) (lf 12214796342) (lf 5973352517) (lf 5973352517)) (node (lf 7047274535) (lf 860290894866645042) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 7969876235535350530084) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11476770955) (lf 3490127) (lf 134148203675696) (lf 11476770955)) (node (lf 1053937981793255562) (lf 102264245534736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 8855365002464456196160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856946281) (lf 127558314950736) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 3375485) (lf 945859281344233528) (lf 14161436819)) (node (lf 134153036513428) (lf 16912449560) (lf 134153036513428) (lf 134153036513428)) (node (lf 15034163414) (lf 882782499154460684) (lf 15034163414) (lf 15034163414)) (node (lf 66528306077753) (lf 882782498147827724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88521223348365) (lf 981891931620196380) (lf 8117477227315245695044) (lf 88521223348365)) (node (lf 532543) (lf 9298140883638609985564) (lf 532543) (lf 532543)) (node (lf 1153045214564909216) (lf 860285396503117862) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 115457138689183988937637950) (lf 1098959680724140052) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1315106069458231330) (lf 981891933633462330) (lf 9003056061838852423768) (lf 1315106069458231330)) (node (lf 99740291233317385788735498) (lf 138551351017536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 118760074313784) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 8117540260117842952228) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p34561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6a96dc2a325b319dc33985aca5af07bc0398272a5ab4b548cb83dd22e14b561f483d3237d0e863de83a0a5a7036406a8edaa5a33ca409d9076a59f1e843a252cd80724b22965c1ef00f209ca964c5bb0769219e4588866a58f03bc01d8499249a491c08947e791621f9a962c3370da94b0e1d1816724a61f1c43487e990a21fa2960c04b041548662fa9218a57f13942b6444b8aba030422552bd8f7a15f295dc7b70ed54ae63de81e7073d4ade3318385056a02cc14948d99202240c46c437986f24ad63db839ea5671e941ca52b18aaa1eb4231856ea55f078c1cf52ad80e64a2a822c5b920894aae2de861f03de01cc92c82712456200a954c0e50fc54a9e0f2926a8aff1ef42bf52a5828204ec7a0482d80f209c2072c8fb1059037e07281af01bd2a4e15782b9152515fe2ae81e70afd4a8e06080dca34b4a8c2e085bd23494a8e7f185b91fc9121607f848486270e0c18952a18b96082a897c37f225d0b86014921d05c20c7a94fc5cb253b010c105529b8ac2487c014815103894a664868820a50f06c40e080dc82df15542b7816f250322d43fac9030fe949f62799238a4ef1c7c38e85aca4df078c935c0bf01c5498e7d982392029082e0f9820a845b07d4116521983ea486292fc3870741496e39085470ed51dbe2b180cb0edd495e42d88bb917a22ea897c1db0731233e02080f3005121c638d814f068d1f56334879a8333079c1d04197832e06ac0cc47cf8b1e4a1c32347c7895a03b408a42038b6e080a3e1c80511fa1f52206c66f0d4508162d79257226e172c2e48fc9222207ac01f820524ae44dc2e3913b10161f3c43387c72202496c87086af10061f0c438882d0b9244442e585c522720e8c7e4803f03d616bc2cc85970b2a164c1da927d081a1254931912f2246120c30e850307fa002c03c82cf207e0cf414047c790161f3c43388070f8e233c92b91370b9244441d185cb1f9200fc2e3913b0b8a44e42d7873b076a191c931861d2245496e92b91370b9244442e383a32276494c1748f4aa4af49dc7e4825324de497c89185af24ce173c89c861d0402201c3e388cf24b6495c320525ba4ee3f24129926f0b5e499c2e791390402201c3e387dd24be448c935913b0e7244d4940807524b54a5e0f5880304054a56391879aa4df00cc018926f22214a4e3d98764a4bf49ac89d85af24be44442eb85cf1f9244e41298411226a449439c868504021914948d271100d4a3e44b890d0fd5498e25684a7092a3d2c89a912f01f2498a946c7390c8d4a2e01680d5012d498e2cb8595092a498a944c76306f94a1e46688fb11814a163438642a5071ce425586d6a503107c77a41ff83d607fa92cc1eb24b149fe30e8642a4fb0e8c92983b51e96125407c912ea4f7187c32152798e76191293bc5d724cd49d6056817902fe0712939c86324e323bc467526f8bae3f22936c73b0dad49ae2e99267a222497e1f091248f971f2c47486d6897f1bdc099831e881b12fc891840d10c61f1c3ee80811dea49ac037925f012d12fe93585af097e219c3e7880b24ce49ac25f88610f8621c41d1859100de008c00d83d1223a0f2421883fb0c4640fc03f8ef510c61f1c3ee806f24b7496c04b526b807e3f242e5912524d30f8489b44bf874616bc2c8806f0046006c25f913b0b9a171c2ea9139226e3f2430e83d1223a0f2421883fb10e21f0c40188cd0402180432144bf874616bc1da9253094e12547a59135225e12fc88e83cf224912fe01185950042120c0ae84810b22006c0098dff1c020f2425f80c5038a060408e5267a26e172c7e4926583d60812206c3a30b5e1654011802101023bd401c83b5081a44741e891370b8e44ec2538495226a498e897850d090510362ca85910046008400d83c9081a449424183e1225e44dc24a85c72275498643888fb10c1497e040925d9dea496e89280d720ed496601b8204a4af1a1c83b525590e223ec40152538b7e00f425683b4a4a31a6c34c879aa49f12640778114a49b1704102524b8dee04cc2635249822a491e40487e591aa1f92922c87111f61f62921c167013949063f888bd11ed48fe33686a2a47b06bc0d682a70f260c8291dc66f054d48e61c181250dd20c5438692379072243447852358e42146a353c07f015919262ae857e8c8b19242c186448d431a843c286a6a4671874323523185ea0b9c79f40f381ea03cc0e252238b92173c804476f8cf2112a152c38d05491db63b687810edd20662b1844a8fa31f4440c481ba446206a917c90d11ad48b647d887090d71f0c435522b91f6206a914c61f2451001600280010c3e09c2822c73b0c8d232e30f861d2089223e3e5888e8f8b1f1446548338f9620ca417c87311de2232408c81111fa20ba914c8cd0c8d489e323922590e2488e47d88cca443172c2eb85d123410a861c682a090ef1f3c43b480f91f6203a1dbc3ab076d487e096813100514876097812b00510e7e1c3839ea4371a8c2e286a4a433017411752178abe1004225436b86d6077c1cf439786fe0e5a267c4e709ca133c59e52158d1a1a2c8a15213835a06d40ca5211835e06dc0ca520f894e123c899420183d60802906c7890f0205541ab520ba4161a2c3429088a417422c3469168a413015402c81c4a40f481c27284d3198d481e66b84cf19953b26017802d00623b22902c1db0729) (ReplayFast.packedGroup 6 0x18362e2860ca58306a446352bf8cda113295ec7a3256714cc2b6528d892a3cb2941c66f0545212e42588bea4fb023c06f52758e8a16e43a347d583ea1f52926c1f925e9490e020927485c30e2c170419d8dce067291ec4e52581133e97e84cea4730e3496d416f839e05ba918c4e525f13d667c08f58a40b1ea495f4ae9806a490a549c32f2471245e2dc9282922b16e49464913865e49f2488c5572605243e1c292e2921b2b8c574490385762a4a480c55d257923f61bf92b291f707ac96348f587464b22477c03d258520b6311882c91bf06c491e41998f72066245ec03b249922c62e09264840707ac10147c7807a1f1a452c2f324610b2e0f882ca83fb07ac0fe439986fe0e62149c385052509be0f7826e84e707bc139427183de09c21ffc3a707fd15be2aa856e862b0e0c18a421983da086210ac1ed0429085e0f68216852b0e1414a43fb874e0fea14bc385052d0b3e0f882ce90bf0dfc902439586fe0e521dac3a3076911be1d4846e877f0e941df446b875211aa239c3a908e511b61d4846c8a17155c285443b8ab610ea3fec85f0ff9217642f885c9097217c425483f90be20fa0d4c8bd03511fe645e87f890ff22f443f4851917a22923f8c8bd0fe120ae428882a901b214440647e190a21f8241bc851106d003e458800e915b22c44564885916222123efc8b10fbd237646f88dc90fb237c43e45e391ea178a44ac8f51129226e47a889a91d3240c48048a39206228a449c9031125211e48188469187243446147cd921a1f32450c90d1141225e486889690f7243443d4845921a211241cc90d1071235646a88e891572354455484f91aa213a421c8d5108522a647788a890e723bc439482991de20a23eec8ef0fb9220e47e8882908323f4420482791fa209a460c8fb11811f0647d87c0911323ec444477f92261dfa485c9170efd2326487877e918f24543bf48c592221dfa461c90b0efd178e46485e28b1f230c2c748c19182163a400c8c70b1d1ffe462858e83531ffc0d447fd900206a23e6c7fd0351003e3e6800e8f931f2400747c18f82003a1a3c381068d0d261c083488a13155c28444b38ab212ca25ac559096910fe2ad843e8873156c21c443d8ab610f21fcc3a707f10ff61d383fc87ef0e9c1fb4471875211c22b6c5550ad915a62aa85688ad715542b5531b83b64c6a988c25d26214c061c49300a46b157c91a43a183ce0e82979c78d25e52c7e0fb8b1e9e470e2479152f787624bda958c1d9256144be3d8912ea597188c96544858d8a1212929c3a324a54cde2de925890e30e04438523b871a48ea99ac5c9076d488e2eb922285470e3415142a9871a0aa2227c563089d09ee0fb827a84ff07dc13f427d83ee09f228bc55f0a2d103e1d7840e8893158c22444478ac6111a226c56308990c761c5831c86430e2c190432387160c8a23ec3b108f90d6e1c4835a86ab0e241aa435387120d4a117c1f5045d08ae0fa822a846307d4118428183ee0a0223fc3b108fd08a60fa822887970eb41e544cb8ac2132a264c5610991131e2b084c686370e2c18d431f87160c7a1b5c38906d50b960fc82e4850707dc14143cd875a0f321e4c3ad07910f161d683c4878f0eb41e344838762120a261c561098513162b084c4873b0e1c1ce439b870e0e6a28fc55f0a3d146e2af851a8a33157c28c451d8abe14722bdc55d0af515e62ae85788afb15742be5321875a4c82999c5d125394bc61d892f0a5bf07dc96f437983be0de2925c561249512fe1c584bea66319bc352532f81c60154116532d82864cae45b87ef91ea1fba41dc8f510754ca643388eaa64f077c1cf53258fce23aa991c64b0ca216b2990c05d0bea0f3298fc1f90e461c74172531d818e030c014531b8aaa1ec42b653199e6a421c0b28eeaa62f1ec42738531021a2b94940930e9f033e0424584a509423d827c0cf81093212547b14f819f0212b48c753158e42151c3b4448187621202989c38d017e48ea988c1f30bd64a84008822ea61f07341af930d829605c2985c499232106763d48559260611a445088a3121a240c4598899257e067425953098f5213942988ae5260f073c982c8bf02e21fee42f87faa607053c38d84690a114c0639183549e433c847ee8f1d09263f822b8c5550ae14bfe2f58610a5fb13b427284d316714bee33586690b594be60e78531258315543d492bf0e0a2c1e45b88f391ea23ca572c555039e14c42b64ae3960e4b04572832915c54b0619a832f173d2c1e19b832d06662c1a903c5eb0c1945862eb92c09eb33d9c8cd848d2325315e7c8919f092e47e2589c7830f161d92240c6c509012ba65898ae897573d648b0849722a12e8e84f8f3b092e4322240c0ff09011f563d987d525de16b258fc3af0c6a16b21abc38906ad2c4e5898331064e2e8a589cbab0656315a574cb1315d20c9458f44cf899e481c2348cd0a5ef03e424152f585ca00a413a815b06b14bce3c286250ed54bc62af856108f94bbe2f985ef0f350b360f882cca5db0ec407c84809e471c8c1ab4f21a5da3c842478f22a5db12a424b8ffa8fab1ecc3ea52eb876212023ebc8b10fad4ba62d686250ecd4b9e1d685e907914b968bb918108664632917c1f50bd608aa410d22f10414b8e059829486b30e241ac52e187121c8c1ac52df8c6a022c14042a7871a0a9a96ec38703be)) (q (ReplayFast.packedGroup 6 0xe44a528d82a9630e1c57854af9b020e1c09c8af0a95b0e241c6948aa957012ca54c5d7076d529e5fe8bd5065e2bc2a4fd49f294b0bcc68f94a39b0207040d88d8b01c635f406c94a18272292aa4fcd8319e236040e081b1070e35f406d839101a62a02a4ecbfd29370c9c5ef549987120e349cb5497867e2fbaa4ac6af01da524c166883501ca1f9c4728113066a1b52a49c329064e524a962c6af01da5254166883501ca1f9c47292c502255256195832d2927044c99286d4a50b16c4942549180e6026aa47c389071a185c30e82830116362296bc61f25ad1f763ee8806a91b01249ca548b80fe09eaa44c03b0226491c10052ed896e4bb2a43c4b7290b17a41e55483a4ca1b54a40c8d5101151fe02483b6a8fb1abc36a547b8d724bdaa28c4e128a151e61c08719118551de41c885292172174485547583ee07d415146c388f2132a35fc6c30d7d1d1e38c8746a8e700ec0fe54718f724d0aa37c66308c20ad434b546d83ca51ae3dc8648a8d306bc40c5467836a147aa32c7830f261a7aa09c1d9016a504c2b85463815207740ca4773816a227444b887d116610f43b994588f871f0c100546182be1cb428d52db8f464b6aa2fc0bb017a00a29b7c7b526dd51760a58719068d516e0f38900a8b3076422f8570a8af1bb4094831486d70a9c9c3878506d551561b18beaa8a714cc0b95451824e513e37384b2976b14cc5da544d849e3ee2484c3631211512ea258fcd049641eaa25c25904a63eaa41fc571288220fc45f5449a43a00a4169831ea88f0da49c347f791ba1fda467c07f03ee233aa22c60b04d1510e0e7814d0a4e4d3e9a7856ca8830cbc09286e9062950fe61684f515f150f657c8c2b17b617f4549523d8bfa073c29886cf247950eea1d8c290a4e2db2a1dc5250a662d92a1bc4f1286d50e609984caa86f13bc26b8b3c81fb1b9c38440fb81fa03ec0e2543583c650ce3dd925ea8630ddc95a542f87a642aaa16c377073950ae30486a0a85305541b7818ea84f0e240aa81c4996b15042be4ad782aa0d6255acab508aa118465a4ab595ae114c55a542582ae101c28e53d784fe19c49eb54238152037a9b0c679019611320a9c153018a4d82423c84710a9508603f941f8c5609faa0ec27f010601fc07053c586e64f129a9c1db26a54f1e2a7876a8c2b230c9e346138c26164430a541b809e0862a02c6792809506615081bd0645505e3198280909321240b8541582560c6aa09c43b282321f445c540b8a5e0754a05540f82661322a06c2bb1729502e27392db8ada4b6c3a253718f464dc2a04d31d054d501e1d883af0a31501606582a6a80705540c954018ede4b7c981415d8812057428e53fd88024ff2440c7fd11014ffe3fc8170a7fb1e043c2851d27f706dc40c53f9a4be4fde3c1878527d521263fc88489213052c38c890902e54fd602086a6a7e71fec3a253f1808202b29f7c381108a1f341a3811f058e0c7a9f6c1b70a394fa610d82a305421e4c9f453eb84360a9c9f4c1bd06414f9e2fa805d07954c0e0659302a7cb003c40f53e3841a17dc13353e1882e1a8a9efc5c7076d4f760f09398a7770e249dd53dba5b615b29ecc1b701c54f5e31a8818a7ab17c41e553698e424da29e9c15f06ad4f461cb81730ff2216a2a6c7b50a994f3e3369390a79b225c4598570a7971eec957529b814a4a6a3e4c12302420b3441987c88693052c1a453c982a2054c014434986c60d2295ac1e325694f1e46b8694a78b055497053c38f061e2c3b553c18fc2234a9dfc7b50e461daa9dec6ef0f354eee39383570d7f1afc3cd53b983be4ede3dd839ea76b1f1440253b38f0a0a9a9d8c85b275f22ec2b853ad8072026a9d5c72b06b14ea6390853f0ed54e9e4019264a74b052c1af8172a7470d943d28396a743072c9ce939f86c619929cec5330f4615ba9cdc78d06b10d2638c8348a7331ee42be53978c5609f29cac5d3076d4e4e3dc92c8a71f1e949c753918f761a929c7c3970e8e4e364748854a717055c9b452e38f5a4b8c95853598f5e4d629c4c7b50a924d0a9c3c2a1054e19cc1405385a43a0c829c1c0b908794e06396851ea6ff04340a1537d89ae0eec37681290969199638c814b070214cc3d181cf0aaa22cc45a88450fea23a41a4834702e205cc3a3874524ea01cc30f86af01da190c466922b01ca230413882cd0dd61994461534b88c60af49a5537b81ca230416686eb0cbe230a171c72705c54de605e80e285c70564171835aa6b34d644718694a6ef103c21449098e8e1fee3fd8908a6eb079406080e2a6e719b4060923f01c2106c40c5371a5c615ba2a6c1e10a9a15f29b7c5490af94b260f092c8a6db055c28e536b836e0372285c7170a154da6200851ca6cf16f499b9365a522191a9a8c1cf26a14d8e05481dd25454d86202808ca6bf057c396851ca6bb04340b8535b8f2613229acc1cd26af1ebc1cb5355817e0a929a9c7b1072d4d46958934fa50205ca9a6c655247d4ce605f9338a6971ec41cb92570add4d262e38610a68f237434b53458f5a05cc940856e91c72174471534383ca15f29a0c7f50fd94cfe3f8885aa67b053438b84690a114cee45d88e0a67319bc15253038cf20a9297ec5c90bd2184297cc88f10c94bd638b8508a5c71d1c96dc8e911690e861c383a0a593152c2be52c7918622ca961c1df24bd) (q (ReplayFast.packedGroup 6 0xcd46274e7790ce494a725ce4b19f9398e11a8dbe9cbb013c09c806c9cb3187c32383632595392e7258dbe9c9b1264356926c9c9709241c5838d070e52b46ce82871c7b2f045de8bcf065237c2716c06715d522c630294e30b460ba44588cfd1be2370c6ce8e131c4b09241c683871b7e368e1438d9f87222f0268fc235046e36da458c03f05e252bc12488b11a12346467c84951b4522c617494e30b2a168c2ce80f705e252bc1638d9f1b86389401f8d1f11612c0e1248391050e2c0a712c03f04923afca7d8e231b6608dc10088071052182c33e8ddb07220a1c1604dc387120e34a514da3846e360a6cfc0411b3e010424a84a729ba3a326cfce99091e53747594d839a3e08026a9c4951bf118160fd860507c217dc124820d04c2354a6bec6ff0da9354e1c58387121a37d268fd4c510151816124823b03fe200c4078cfd0492177c11d804f042e181472187c51b3a2b8e1438dbe8f8b0e241c6862b29451816124823b0bbe20143e28ae3299a1812571c5f703f60924106838b070e09945718df09a2301d428283fc9a0b00841724c43a522190a124cd111aa616dc72c8e7b1886011420a841f049235f4100880724e234141eb8e631cee48cc39c93951d0d34166a982491cf6310c2108e24849339ec6218415084239646888d530b6e092468f8e5d1c9a392c342861d0c86234c40682530401310e72c8d111aa616dc1248d1f188635f41008d05100e370c93892850c3e18746cf8d8f1c9535f66a982531a2134166a98c431cb234442db8201100e49c41eb8dcb250a187c30e8da31b1e398a621ce3d1cf6354c71682491a3e1e640e0878903620e341c38413089a03843528d831a0234146818d7d19ea1a342198c7f0562310a6c1ce591a22354c2db8389071a094c6c1820110161f7c6c880971d0601bca764e839aa6092468f83dd1b3d39ee6a982491a3e53e4a744e6baa0e200a72cc0311a2138f61248d531a3e3974712c3d71d05368609e81129aa738b41248d1f29fe3962688ce2d1aa63684712802d1a2138966a98da10492347c01695029b43354c0198e251b4238b40e081b101c639ac6ea4da19b4238941248d1f038206c41ee80e31cf6370a712cd531c4a38f475b8033005a33f275bc413250e38b41248d1f005a540271ec02d1a2d389671682491a3e38942108e831d6e0f5c72e4e25806638926a9ce2d049253e46a994a92a0a5434a758e3caa1b38b43cc81c10f1206c4210869d1d06038c75b868d2a17036454555059b7e10846eb54a99c5a092468f94a92a0a3752a54cd5329f207040d88da101c639eea548e6b9c5a38f473d84151cd552a60218249295253aa73dc7990492347c0e083f5089e1e2471686390d3e396473d868b086603645594d53a9f238b43cc81c10f1206c46a98da101b61a7ca858dd51d6e34440698a8b0d1639eaa85c249295653aaa82c3dd1b8536867168d710492347c6b183d71acd354ea7c95051c5a092468f879903821e240d894991b2a036c6ce8dad1b3e33cc0698413089a368c3528d531b415416a7c8e2d0492347ca828e3d1cb234442098d8300e639ec7358d910866188ca84c7d92a0f48b41fd55058492347c1ee83ef1c99540e1ee8d00aa0333d468280d91af953fe1ec8e7aa9ef1ae49754e2d8492347ca7b94ff1c4b092468f8e2d1c4953fe124838b071a17ac1188011266953f61938bbca9f738441788ddca9f3092468f94f787a60f8c7264e2d87b238b2a7ac0ef07120e2ca5782e50d763a62a79c2fb060253c62e38761296553be07680ef1ab252bc6b554ed8c560a0aa75cd1f29d30f7471254e7865e0cd45ea491587120e2c1c6827d122a09eaa72cb8105622e1a44ec87d1139538e1c4838b29c303dc17254df824e03f4920d2410285318e1928c62a9bb062408e54db892e12b42548d6b1aee35bca6cc6b90b9a535e3ae86dea9ab235436a54d18a1a11f29dad3b50c0953363438dbea94701fc1414d9180e6025a6c7c389071a362e31a808b0505362601882029b0b188c1fd483da75e20f26c1c0d301aa372a569c4e109e62b1a564cac914b2136c5694d7f8ab602e40d44a4d949a0ca45274d7d8f321e2435281c1089a34446808d0319ea354e219868d1565347e1c5838d19e317d402e8230922b166c00d8230849335fc6a980311b1653346c289151b2210842098cf11b1201d4124880b0fbe025c06b8d7c849309246be4915a99a36146bf8d53122a33c420a8d891a3e35ee2de9265252248ca68fd4d11b1e528c68f87391b0524566bd8d7f1aa616f4a688d8f2946347c99b880724e2191c48a8d838e7e360aa69c03f0b86364e1da8869101a49926c1cd8305ee364aa68cd8b1afe354ca668d85083a104420f8d911b1233c42de8d7b006e4cdc03a94cf9006202c403922d0fbe49c41fd809708b6190aa66c3e31b15532e03a94bca99301e431183fca98f06341be54c590ce0ed2a61c18d07120e1ca60c76106f952fe41e87f1028552f640594bb8fbe026aa5cc80911aa1b42581c38b071a0e1c61b832f160552de1bd8b5ca96b0d8c5f154b38d721b7aa57c3890716523e07f86c505c9360602493349af7187ca478d7a849335fc6a981fd04923602a52c1fd293f1f7404b4c9399260cbc62a4d7f87120e1ca4f94ad1af65294a578d1f05da0bcc6bf8d83067e2f8aa52cd7d1b02) (ReplayFast.packedGroup 6 0x34246878d0b1a321ae467c8249061208dc1008803101e039491682cd059616342c58215043209b402680531a0212dc1e3847d0862140c28683ff1a05345e1c4838729a6345c69384a9095a37a46b58dec9a2f534c2e1803f0492348468b8d310952129c2478d471a9e34ec2e386b90dbe1cc43af8d291a9a08dc30f9365040134c6a698d211a2e0d74124838907160e341c38d31092e12b469a8eb31d523a342e386b90dbe0dec701830917a62f545ac8bdf177a0d0c0e687ab050e4f4269ad4c3060134c61248d432986353c69882351a4534c62508d3f092a34ec2e1803f049208046b788030b12176c2f0922d1a6212dc1e283cb0862007423f85030a1a34d403c83fe9a2f357c68b4d6f8b8600fc1d1824903da1abc10088031182188c20c8d349a2f09242ef823b0b8600fc69483090402200c4078d170429357e124823b0b8600fc25484ad0402200c4078d6f031a09242ef8e030612357c10a4d6f849208ec2e1803f0402201c938835d07120e2c1c3837d0e6235bc3b0875f1c063abc184861f0c822f4c5ea8b590d0e1a0c1a181cd27a135be1c3838906fa1cc475987631d8a187c32086871bb53486a568389070e348425484ad1b5636cc6b5c18d2981359e124838b06122f626acc0f11ab135962e1803f24c9358e01f8d929abf0a1c6e84d598d6611c26aacd7f118d34ae2c382fa9a3b002c1674d17850e348a677c85d11f131861678837100130e63d5839896df0d945f742458b0e357c1228d5a8b6b04543f288650769091667782450b69239e02087c581f20472122c24500821f146ac82490612239c6bb8495094e35ac6b780f929b9239e6ba88e71ad61acc078848f059a35bc418818924e230e417b8d5d16de0cfc6aa8dc31893164c623c5a30dbd2dbe1c4838b070e311c625836516dd30e62dd8731295a3554580c61f0c8d239e6ba87910f1206e407c86b90906239c6b7851d1b1e355458082f70ed52c061c4838b05ee357439f833f1895239e35c80f9090635d41c487990f120e2c17b8d5d0a86359c36f85930b8e370c6b8869d1aaa1a1419f8c48848b347424b84ad095235ac6bb8d6f048a1d8417d42458d7235641248309041a0e2c1c686df29e6164c6b88dc3048a35546ab8261050e2e623e2c7c529b634723e2cd5907120e1c3e28d77094e35bc0c4928905f91f163e28d5504920c241c4838b070e0bdc6ae8d57067e0e4462345b58b6a33ba417c2150c0b162c16645b59aae359c6ac824906121e643c4838b0b6a35d4351868b18c116d66ac824906120e2c1c687c51aaa0a1c61c45878c0a16d467785871aee0bac6ad8d5d295a35544588d568b0f18142da8d5f0b0e33bc41794e31a3a00f41c4838b05ca039ca578d6b092a1ab46b186d524a621a43f481131cf6356a417d4af1ad6125435685a31b8635544738d75160220ba581c7c10fc520be211841b1ade359403c86230a0a11c441783fc9603168c6e18d55295e35ac24a86ad000653bc68e82e91ab63574581886511aa2c02581ceb71ad52c0636a8b031aad239e2d18dc31aaa187ca578d6b092a1ab45808d1d05d2357439d86d711ce49c48224b01a95e35ac24a86ad1cee23ac36b873107120e1c39d87391aba531c6b745b58b6a0bb42c394af05ce2c0468b8df11a5237e46d38dee9a2f2c0417385b505de0bb42c394af1a2e33f470994ad1c4a367268bcd1719da34aca568d211162348a68bc7890c721e443b38d171c1e369c67d4e0f870e52b47078d9b1b2a1cec1c88bfe9c1f03bc35684ad007a09241c683871b4e36ec1438db129262f026d8c38b071a2ef26d3ce4d1ac739dc4754d179a123864a568dcf1162369a580c2e705de34647118e11295a345c6d945b585de181458085b49a2f22c46ed4b019ac62c0468b8e0f05ce3884a568db11162375a580c587293252bc17682e7160234846d38d99007a12b4077926d0fca21949294b0184920e345808d29095a36dc1438bc4960338c46958e19007a12b435680ef1b7634ac124838b071a0a1c09c94b129262c02718c8b11a46373c01e84ad0d5a03bc691838b027252c4a498aec9ac7390ca4c8d9d05ce384c7128df0916309241c683871b45161e3028249071a0e1c2c385bf0b72357c72182e7293236fc7098df11b4636722c3c605295e0e241c588b10b7616d435d82e505de0bc40738d6b0b0e34722dac249071a0e1c6bb8ec505ce52647118e111bb6368c6d94587892e00f42da85bb0b5e16142c3824903da0e241c586bb05ca007417582ef1aba35c46778d750f8a355471887e3111211bc258841b1aca01e43e08053290a358a718c11502d2535c6b748b19abe0bbc7234605a95e092430285850b5e170c2e085bd1c62391c72182f10d7637c4696823700763a0ca398803101622243f388b10926535c71c48b188de044c258813d09fa38d2302d4af049218144588e4b007e3a1c6848ced01de125c9428cf89d0f3a1c74b94af1d22125c077803f04923824942c2370402202c3f3926d8272044a68fc03f1a3e080274bc03f295e09249368497095212b474c8e8d0b8e1aec36f8df90e621d7411b82011d2e201c93886470c2e187c6e18da6a4db347c6c1c03f1b05347e68f82489d7f0ed493986429d0f3a1c6944eb7892a0ed2743c1fb049208341c5838704be2432741c0e729e939ee1c58387065e)))) (q (q (ReplayFast.packedGroup 6 0x95c5ca5515817e544e0ee80e2aa232d5c1598b5c96072c0c08a550f972e543c5c281ab02aa0e7ca7d550f86c20d8c5c393271699543633c92f0a9df164c2c894eeaa0f17f45ca5503822a002c04d550183ba036aa7fc0ed1c9953ee5cb8b4d06ca2e1aa7cc2b717f553d64788708a8ab30cc5f5945506c24c9c5fd54f38e7630caa77c29b045a006c13f54ed810e09faa75c29b04f953a652f8a7f06c62a3a679c78d0f0a33caa71c4151d8951565b494551865070e24c81c2a9bf1384a6f42e18b520b826bec5b31af939761218e5c9abf13746af4d3f8f3e34fa475c5b911d5345e0168d168ee711543b9541388b2504aa29c1cf28a5502e3d1940a833b13640ce533b8bca4cea741c5271d05392e26c8e4aa9bb00dc10054db8076080269ac3891a69535e01c83b4a99f16ec91954b786ee52da6bfc3851afd4d2e0ec934aa67b14ac99e52058aaa4812489c7a912254a5609792948d871bbc361545d86c6517265ac1e1196950962a29424a74707349d1539d839e4e729b4c54326d14e2e2a2938aa59b0e8c966490183c62402416c1ef105906661c38198917b07ac45e485f8f62217a95fc0c1257d358e2e184a91ac553363438b92a98f01cc30f8270a98b4e1c13d540f8dee503aa61c5e50bce1e6aa60c80303f952c629992e29a7f139469f54a98dd20c4aa51c25f0b96099aa49c54127b9513603f807b054910f62b79411087950e635093d18842037a9e6c1570a354e960f0857aa37b0f648de536b8f261e3436392faa6cb167c2cb860a995f016c1e34ad187c60f648b84ab3836a06b40c84ab195662ac422a8461195d2ac65598ab108a62b429a3c62d081d4cee31285c50b592ace22f845d08a22aca978c5ed07914aa602b81c4a52b0884190528984aa096ca26528588aa31f2924d24924db035406c8ee8a49342e4913c0d31e0d3b16913917507ba3b12913d1751d8a45d41f7916c9fd73fd41ec8fea9d8b3b148c4517587c645d28d9d1b307a20f3c8f651b3a3920f848db517587d20f4c8d94ec587de0f648ba4ec38ac603040e24ebf83a6050a4a9c1f5075a17d493b495192a2254c2d64a4191522232519ca3309b62902668c5550ab2334275dc4e70a623e2275bc6710b593ab629e84011d534ff42be81ab035e14743c688189d4302d422d866108793a5e35d86de9d2b01fc1404e918f0a1e343b24e8d83ca0382743cc110d9e30b2741c14d1cff073c0b94e7b839a4e9273bc329064e2d22731c8bf10ba44ba726c6af0599392e3d481d5279a5142723c18727e9390e01d92490401225e44b88f09c831ea4a214abf9936331422c8abe9a5714146958d109c7300441db4e23a48e388a71ac18727e13686077848d1b4138c624c86d4975f2ee42288bae9c4b52041004e238076044a70cc2531b11384e03f827e9c1b00dc2db824d040137e637f8bfc9a9711a461242178bbe013c12382169a2b1acc18482cc966718ac1404ac983b61ec41cc925726352206440843a918b01243c7c5cf076d1e1e31586588407094410144cf8e0a23cc46241b38366384c72085d31a96133c09c8e0c8acf340c1ca455d8a9e064a0e1c6ad1bf2493a0d9cb330366384c7208ec30f1e1e1c2ae85610ace108420f81c28acf137c26741c39d5a39fc75d87650ace1ce466941b38abe3a8468a84cf038615742b081b31cfe037406a8ac89c270f9c5994e0f83aa1ea42b68d6b960e1c326a5d47f1a95359e0458635081d33f601e8cfd24a52ce600d80ac899f133c599cea10abf15742b084f8899f157c2678d6a8abf13347078d4b099e359c74a44cf967215742b0855f09f63a842678b329c1f3b0c59c855d1d421294599cb3509b22cca3a1d38d0e8537e699286d69b870c7c19082d51b4f088c2d64cfd99fa21a26c9c6550d3d35ae6b58e9496772cec1cc4d8f8f5a118c9588d77a6761a5a59dd34710b12ce63cb87870d4a158c2b08b230aba2ce459d84571cfd35d626e84ef09ea2ce26b8cea107de39d26b7c287042d359e2b0855f1acd35ae35c92f09acf03e423f4485876212126afc6e7024e1eac19a83991a9f215c44d88f3096a0f743864d4d8e5a057c1ac4d478c3a350e2dd8ebe8d631ac438c82ce9a7f155429786cf240a2c1c3844d3b86e23c8a69ac7b3252934c607686af02264aa41674ad383564daa564cad3159134b602982169a5716342384d29a66e01d430e94ce9a4f07ac40688bc9a4321e4916880d119a080432182330cfa183a68fc80d266d34661b882809a2f035404e4d0f8e621912685c075012d34262ef804f042d340603a861d07f523ae726816511d61f9c9274cfd8fd2044a67cc46f096213f2679c6dd0ecd33b637b9438961701d430e922707f52b8e11a8200905f00fc2e183b48b17170c68f45818f560b2e1ca8cef0e110856122858704920b2c6f08cfd1a5a52b401d80ed1b3a162c2c08ae3042920462e086af04020b3407288028b03398c1244215905e200c10085850b020b344088214905f203c072882e8b17161c6f08249061237c2165cd2b048a161c124838b007e170c68b8cf719da03b41658cf319f20c2411b82011006203c07282cd0b161aa435982191a1201340298d011a1e342c251813d1615343e1c4838d096e0f2c975859b00420a0a165c2cb1ace33e2681c7cd10a50b2e07685c3007e125c25484a3095a) (ReplayFast.packedGroup 6 0x55667f883e31fbd555e02e822caaab31fc2288c8c9f4308fc7d0553b818654ea804c7ab03a64022aa9c1d32aa355441ca5477a8ee3f6aaa8ccef0e19553e3748d3eaa53016c25e83caa8b31a1c8c545d99f261762720c4f31c814abe3c68785255d3e4e346868b1f2517667be86871ef503460ee80a92a51027604e80d10bb227044e2835d0f0a553c13485c918625544a778bfb074254bc1b4837706ea30ac5458beb18662da43d484ef0cca5162aa8cfc107c63f12aa7cb9300d62beaaa6c6e9024a4b029d8c1d309e211449d8554b81a63b5aaa4c7a903aa13cc2b84b3980222ce2aa3c0a700513f0e7e18fc0aa8b2bf461684db183d0abeaa282af057629ea716c2b51c59551653482b517013f8e033806b14d13f3e0ed93b08bb3034404e835d0f0a17641b4837706ea0e8492f952f038e3f3c13485c91fc5550e5259531856a2baaa4dcbbd056a29f27f1c65b1fc61a2c3448fc529362bbc57f8adb15f22bf41c087190aaa4e7429984ef25b622cc37d88c2a9371a2ca4d54b194be2a24a218a86a93705042808ff0a407292c5778aff15b6480c57c4fcf8686084c7e7868b1f8a09540338a68a81b29a40358a4a9f9f3f3c12a8b85169a2e4453492038e3252c22ecc09d01a250342ec92032936545e57882b315d5526e12f821b29362bf2a3bc3d31fcd17662ec920328ee1a2c12f8df9066a0cbc5ea821b1fa6545c27a8ff0aa2f43dc09c84ff1e3e0ba425f54778b923f8e7fb8fe2a28b54845fe5009a88251dc1ca4fc387a63f0a2ecc5d9228a4022a75cc15066a2fca804d517201137e65fe82b3064e2f3c10d8bde8bb353ac1308df915fa176410d949b95e2488e1948aec9bf3526c2ecc5d929d64514911900b1bf21bfca90c2b3179d526e2ec94eb04c2086c8a29223201637e437f949aa9d73f3c3438fcca81b0344aa095252a7e3f3c34386131f99480e7e7868b1f89451634586871fe9450e9538bdaa1ef07942c98591254e54c2871c7a72a4141060f286488bff0d3414045d580d62e1a068c0d10bfe175404e4e0b83a6450a2eac5cb0baa175c10482f3172630c49019145222a3d342568c1281a317fc87b809d2a861e1492f81ad038e54bc1d085cb0baa1e4c2eb835d04120bcc173836906ee503418f834301a2381c109ca4b05762b82068c63b0b2616bc32d9145222a3d3487180d10d960e8c01e925303e203b4a75828110c2408c03780e511821f0410982cc9c0f0cbc19b8b8281a3381c8a28e0b222a3d3487180d12081550e87b85ff0b960824a9295432a7e5502aa1c68b2251550657082b915e154fe19a8337170d54f65ea82b9170554ee03f82a0aa734cb42b8549595e20af4525540da81a2a32962d2c505660ae45c052c5970e0abc5e052af8a921d92910c1db09de4ec28a1c4f3276143de2e5809d0bfe450c87b8c31255e480e19b8afaa1ef172c2ea9203244216bc10491430f0a54e4a9782f305ce3e4c87b803d095a4b14a4a8b86aa731e143c98e4d24be06b48a182f305ce3e4c87b831f007a12b49628b83172a0cbc5705537950a0af45f945ff8bfe082461895358c062e4aa94d5292a6706f406d553181c6030433d552da636495c42f53b18f624ec442f45ff8f0a17fca9782092a5954be0f1925eaa5b17f4a92cbfd05722e522ffc2090bfd546e5fe9507857a2a32a79ca8d26f70ad45e7510581a63c327ebcbd1056a2a3a7eac02101593f4e7e982b505662a027e9cbc1057a29ea7dfcbff0dd70af454745ffaa0e0aec2ff8a8c813b1e147eb8fd5073a1e34375809d17f63efc1c88fcd0b8e1d9ca798fd09f7f1e141ce8bfb2a363efa04ec785073a1e343458fd3013a171c3b3910517fe0e447e24d6b89de35ac2b851058b8e1a2c9bd46eb8f0a0e743c685d50b961d9c3758bfb186630c488283910e764512882c5cb220a0ccc957c20917251bae3c292af0f0a17542e586eb073a1cec8a2839117fa0824a9252af84124aba375c5cb0dd554ae15d8a5eaa53164c2c8879915a6036c76180bf0cf53fe61f18ff8aa4f1ba4386409d8d163fd204cc09d000202629bdc73b1ff14abe5cb834305724abc5ff515988b2301a7e9c68b1fa539367268a81057229a2726c2bb057a2e1a3e3c15506ad1bae345915886872e5c15d8a8e81a303b4357861f03de1a2434584ad007a0e8c39c873324a6218443480e526f623043f48e4d059e22cc3f986eb0f8e044c1a1856f118e04940b981a901a22a227eacfd70f1a1e147ea90090ece0e74a938fcf0722402c5ff8bfd0d9e2fcaa93c5cb04121e141ce914307222ff4a92cb872a470cdc57850098b8e175480455218dd21a4438688f311b53fde1f18ff6aa3b02fc1505169951e0d8453f502583c61a9a45cc8b911ba1a427ead1690b963f527ebd0250d0e17dc7eb85d504d217543c2839d17f6546c2fb944b1725546e61894ef866a2bea813c2b117993f5e3438785073a2fec3c68767186630c47eb839128aa1cec1b28fd116d2082456b8b9329de09048134fd78d0e180c5c982091fae1bfc7df50258f0a0e748128fd51f9e0e445fd95178d1a3fda6fccfcf1bf2402a812c2090f0a17543c68767073a545ca8d951d204a547ea838b92a04b090412b9024aa3b17543c295170f1a1d9ca77835904b2543aa8dd4552a3217fc15c8bfcaa332e1c5cb83611709545e8b591070dfe)) (q (ReplayFast.packedGroup 6 0x1ccc461409d97f201361598bca801b166400280cd009a02740fd85930b5e16443c280df21ee1a24a9782690b9221f433d8e130182038c0e381dd03f609a48a287a704be08342e485c70bee08cc0f585af0cb600c41008803001a3a14740918b225647bc82a869107460f4c37d88db11ae178c46186210d562302006c5af046600c41008803245a48ac0fd8269228a1e9c21885c90b8e17dc12f85910cb61a3c1dc805d27ce110411884bf001a38bc8868e2b231a45e482388cb0df61c0403c92cb07e60ffc437871b1185003611980310402201c938914507ce00341448df997820cd457542898f4e0acc5fc8b5d15e215542b8828911650036890800d20790a2642282b3070a0b1c09a82d117c6052ca2e87cd299e0a24827468f83f6097c826861f0d1e0acc5fc84ef1bf20f4c28091849bf314048d7487d83f6097c3c2952f0d1203341428679043a3df4978868f0c3e551a347c23300620804401880b100e48ac3eb882904e20afc003806d239e0cd46fc468988a61174602867901822f2c07182b303c62fe2006c61d00f2003214fc5e1077d003601f8e6b0401001604e804d053e00340028a8b0cf22f341588bfb15f630c427a924908770e8428042c182660c82006c09d009a0a7c002843b1862172460385930b2219ec04e804d053e00145458455050a08cc0f585af0cb6441401882011006201c414927105821eac8e6861f001a190221dc04d2ae20272002c5af046655c42e480310402201c414868f0d121a2c3c28005071e07ec32d887d0cf253cc21d825f0742497c10681c71c5a292c15f8a8909ea15c445992990402202c3ef8e7b012e02dc14b443b9dfe0f4c21d8f0290fb1a2c1c782330b26164433d8285057e034c2e48eff04be08741e992f11e051dfe22e8a888d1f16bcab885c9006208cc1008807105217dc002838f0efe1a3ca298679275d1dfe2c98591220a462c15f83d3050a46d433d843b888210a21fac7a7152509be01f820080ef13a4367870e801b48ac2ad882d04e209bc006807707021c6421d887d0efe1b8c37288c0800b0fd42d782332ae21724018951b0b8e3f4c33c9453050a4734100880b10ce200c9158005298e3c3c77f86cf11e90fd6ab885f71fa619e4a29865b2a361e9c34888e110fe17241fa443997e20af454143f5aa8e441421483b915060fd421c429f809a02749a8829f23d72bec829c0671515001630f80050c8d0a7e8f5808f0b26164414f867b29e61a243458785073a0e8492f835d038e06ac0ef8e2d14962a2452f84f529624da4547956f021a2a1214fd1eb0d0e1a2c2d790530b920a7c8e6d4a31efb19e414d821d25e2413214fc68b294617242e3828504661e1410d829f24be06b40ef8f7ca0a719e4142823303f6098c14d821d0062414c9788201100648ac41694e3239947ae8f595710bee1724a7987a7275f1e1432d83a124be071c9d7845d08c22a229d7d18b0d2238b41f388e1275e2a22ab8c1fb04d147ae8f585c9294619e410e83a125e22ac4aa351eb8cf207ec131821d25e23b1420f945b156247ac1ee91b4aac313c4a1f4005919a234c915880d000a0802aa3d18b07a646d2696c5e11a594d46026809d03f64d445fd8a8b05622f34134825f0bee083410d8c3117ba1eaca138afaa6a33f4c026809d03f609a412f85f7041a4d42a29c46108a62a0a9a8c21b2a361e9c9a851cfa21a0f4c88d4f7d83f616542d787990f2e07fc401880b2456219c8e79243015a0c0400a82e5067a09bc30f91ef1efa494c8c551cf905a01bc04082710c3e473a826d04707a64132a13c4f515254d46a4a84f5152649565ea82bd14f93a0e0e6836511f90d0e9628b92809b0d0c02680de9cf700dc1de8d908fbb00dc04c83bd8fba08020d1c7852a5d066e9c48c32809b0274125804c82ef30c42728c12829349541fe404d868602745c987852a5e43dc962867917122e1c3d7808f1722076c0268149169a509cab888b50fea39ec5c2837119e5052696280bf0b2e16443cc879703ba027c052935119e605f41b981c52ac24e1a026d2c50cf22e245c88457170e076c3d7898b011e07ac2cb85af0f1a196c5cb80a9169a53ec299939d2ade22cc45a803b10f61fd41008e8328a6200c5c781a3028a051c0a4843d08761f041fa804d077a147c5c684770142551a0bac175033605daab8c4570ade509e2988b8aa6a31e643cb921d284e07149c38151044a00a21a1c09d06860abc33c8e4d03d61e145458c07073a0e8492f8c2b03be11645b4835d138a0da41bb8beb18664b8e332939ca5574ae46154343a5c60abc33c82851c9a1e1415d8a8326a253e41ce83a124be2a240e3845706ba0da41bb8a7f0686052c38c8533273a4dc445988b5108a1fd41a492ab28a555b60d08170a6a339343c292c2a5c70abc33c8e4d0f0a0e741d0925f03be0d7415782851c9a0da41bb8b9329f229a4ab68b91170a0d0c299939d02961c64459935125c621149558348aadf14cc9ce928102ed55b6534845b171154ae25694d2a9f354ac5a642af855e2e4c54582ad179939367268b9329f22a2aab5c5912a1a164c2c8867b2ad30f2406382a0aa1b555c02e950caacf0d2c180556585ce0c7aab1d21522561a1c894556180b208baaafc259047e408a597c4dd09d22cbaaaec7a91ad5556e2a18764aab355641f683e71fb5) (q (ReplayFast.packedGroup 6 0x564c2789494ab2b086cac45593850a50dc87b959303b6415445b88f30cde1eb41098677000a1e4c305951b0bfa477ca15925504360b0427f5593a86e2a040339494ab23086c133558f8ece2f82ac4c2d50639561e8da82bd1346269c2d64131898e130c09883c8ab0b0ec41d684c2a93b539ca4e4d098846037a41fc7ad057e2f5441f88252a4e203c684544783f20ec436285aca86f50dc57c806724de2a22a1bc66f0cee19e4002860b288e0f1427f943708ba55f68ef83dd235d511e33b82130f0a19e43c9839d24be06b40d794472a8b140426453f9a7f2237e10d88dea88f0f2400d821d288d550688293e32a4d54fe38785e315e954d64dd89bf0b5954764d689b10b59543e16a831ea8570ca4a934213842619bc57d866f00d62e4a109c679042650ac15c8bf108a6001433795410c0219dc30795252a7e44a2a15c2132a825494a9f866f1fc619e45c48453000a19dc3079128a7ff07542799579260e22da9d8c4e703aa04349968ae481fb139c0938e4b01fa1264a9c4d759aea5512109d26f0425480e2de82009fc717f4a9a42138cde3f8c109477183ee07d4a8e470f89da139457c470b8e1e1dc438551b5924224742d6502b86d20e72109c21315f539fe54682b1179d1756abe8a888ad70d8438c86cf0e8909362288a8281a339fc2b540058baa0014068824d15fe1944337943115e250ac81545d5800a480c328942b0ba9468e26491b509853e7e041827e8bab480c0689389276200143378f9f27fe558490186510f1a1e142e3876706ba1d9429091a32a7e1754155952d17214ec60028f9f01a2480c328866d0cde2e045e0833127122f0c5e595852761480e7cf824d000a19bca7d860924061a82a7dcbd1172e0aac5ff54e583aa0494a7247fb8e8a1fec0b853ffaaea00129edd3db0e8d382e19a8e0a849b0014ac38005049a19bc7cf91a2a36709fc04180daa3472e545fe82ab179d31fe8948c7f22353fd61b28b66849b56241264603a366468c1eb9176849b0344002866f24061a842fb8f9f0c0651c41268ff526a317545784ff580d640aa126cae12a7e148439893930a7a53ec12646039f3e0014336866f0c0640ac9a882ab17863fd45e553518cda19bc5c48b911feb11447fa424d8f3e2b845a68b8b171e07240868077029a4ffc47b424184820932815cae105562baa7fac1db0e621e343c2953f2af2382c45b835d06c220ecac582ab170a543c9a883568c070014336879f1f3e2e1c5788bf917e20cdc27981d50c0611442b888b711e601dc5f94f9f83460342126cff5046a40aa120c24d04823e7aac6c1d51a7e1b3c3bb940aab172f0419a8e0b06ba0d841b28bbf16ae05541ab82c705a24cfc5de40d181a2562600295878c1255d2ac2c35d19e5560e1588bc2ab032f441588bfeaaff2bac1588af0aafb2fe41588bcaaaf74904384557989e61ea42b855758ca61a82982cc1517da14c40a593050ad55396996856a81a3001433780d127734ee4a728a81055629eaa72ca692773539415b82ad1781262e16884be930f04cc19141e783ce4dba068c0050cde194c9dc89871fc603424c3ca69172e0e843368b8908aa0dac5a6898b130e19f43c28b91273a0e741ae83690cca2e129dcc37719e5480e329800486d70dd49dc40d194960ab45754005800a0dac57d400586d6034400286390f0a54bc1ce83a106ba0da41bb8375240504a609484b2aad71d8ca2d54f9aa764e1a983c8f304b2549a871cc2d065e2f6a750d3070add39fe9408e7e86d70dacaba905286d703441d0836a90fb17f4871436baaea21f4157867901a200142e785d10b8a16445588ec5258a0ee4ab5950d07920a7400d836b29f207245c88b8914d21eb4278857128223a82813c45d204d55de54482b5179555d63c2952f01a155ce280940eaadf14f42bc54e388d212ca636c335064e31b2a58c53306ca54b28dac12d090543de22e8bcb0cf238b62298c04991b46cc8c64c7f87a24432068ce2d1c9a43dc0684c7d89ea049c8da40d181a231f47168b9318fe39346468c309d030b4469d4c8d866619e46038c2b1d02001263fce2d1c9a43dc0688e2d175231f433c8c7f000a323422885c50ba24b129d7c2d1275e34ea962c259258903467168e4d21ee03429d7c1b506454d4616382d117064cfe09294a881a303447168c7d0cf20ae45c48b9108ae001431c865b0d565492068ce2d1c9a43dc06852c584963fd2355c5fd03b61aaa068ce2d1c9a31f433c80050c72196c0688b872a4a2fc45fc8b5d0c02114c27781cf0c4148863d49104a39b4cfc75f51b5877612d637384b4a243214c42f510583aa20f282ac7ad0ae1413e0928142a04f17f43554f7d86b62f8a787c53f0a393a06068845124422da41b28657186520fe5fc8af103aa20fa735cbdb17ae115c7e7483f95e22fe45ea8bf117fa1eb422b883e907b5104279883c9c5b00142e285cf18fa1744131821d0cf24bc476243f58bfa13d41fa4c7d90fa0d0a46dcfd31516232e8138bfa86870d0c9628bfb05562f3243ec00510df17442e282688f872bc457582b315f501b63e1806c8d5713bc310469188a631f2347c0a724391a26374832f0e1918863d688b90ae1178e27384f318290fce229845d1809003639f873b228100160068599000a30c487b8c2b09de1e14a978bfb15f60cd428082048513) (ReplayFast.packedGroup 6 0x34fa41ecbdb17b256345f045478426041c3c2854710f64514a4e949b106a0274355810710f645142a3949d293620d404e82132a2220f49c494f2907b041c374812503921e9c27a8fbf0d9e0434abd48358dd21e9c083878d0f0a0754279883529e620f4a88845d2af222dc479837b0e121b242a78768907b041c3d3812527623efa41ac4f303aa1554374812507061e9c083878d0cb61174abc9539107a22dc45981ed107623cca3c88c32952562c38487130e2a03b415982110d9a269463047d78fae20d2a4dcbbd05662f5299ec6250cb14ba638c940a97870acc5e1523182aa0dbc16883569c9707d40fc831c912707242b688b7116a1fbc3fa862daada050a2a3c54710f618b408382130f0a224c355809c9127041c5e38fbf228a13b43d3878d03aa11742b88e4b116e119c23488f301fa0cd45fb8545279918b6083854710f62f1c8a28fbf04260014a88862d0d921b7c3f89389013912be2769451095e224c44c47f18dce48c2316c10710f63efca88810d039245142a38bc70dce1e9c10980050c5a02743f894df066a2f041c2933d25d2269c4d187990f1a1e5c3c2865b0f261cc4464837d17ee0b440af831d06b64bbc31785aca67b4ba42ac878d0cb614d44648bf726762f8c16893d2a67751e438c836311fe1d12464c559267a1c5c45188c88fe3041ca8882130d9e1fc419a92e9a7122ffa3f8c10d0392049c37384ed0f4e050c3f888f7247b17f4386462d820e21ec7df9511021a45142a38bc7024e1b9c27687a727622b9419a88b711365144233846917ee48f431652318bfa48c2316c9a71346041c33e83430f1a1e143c98bff0c5a099c12f831d26760b9c3b3462d800a1e643c687970f0a4bbc97485ad06ba18b498481450a3d2f1e5e382b317e9151e083854710f60274a4d87850d56084aa79cbff05662f42a4dc10710f612fc16882c70f260b047df8547013a084c002949b27121b7aa4dc10729e654440e4810d2a4e526c97455278a6a2122a79cbe305662efa424d45d06c6052c424549b84264e241be52f390b61fe498748958bca182a43dc1a30425151e1098107000a1e643c687970f0a196c3c987ad0bc60754a9791451f7e2254a88845d0ae222cc43d82c1097e07d497782d105a6151c19a8bc1134e16b43388bf127060ee467694250905151e083951108ba0b1c3c287990f2e1e3497781f503aa1eb42b888b511d222cc42288b711e600142a3835d25e64ba43648fd6a5e71eb4367852f287e1c2c3bb86870e814ba63c287990f2e1e3497781f5020e001497982b3134e4ba45ff52f38f0a1e643cb878d25de07d44ca92e917a1151e7e7958d134e2f8c5ff85ad10e252dc979854717ed49561598b569faf17f43854895820e1e14109952f1f7e07542f187ad000a1e643c687970cb61e4c298810d15ca22dc45988b5112a211443d87f5058212fc0fa92ef058e0b447eb82b3134e2f8c2d6945d0ce218945ff8bf10296115c9c1817107720d74676876708ce1b242574fd7977e4c5c5e04fbf978a0acc5f94eb78cea3ada6b5c2b5177d20960a587fc8427041c7e983a104251ac6280924a8427041c3c28fd32a8655dc0ea821329e61ac427d8825020e084c3c28fd32a8653cc276879324be0e740d681df06ba0c7c1bb836905d60ba47eb86cf28163e2c38c810d16b51ac608394f304261e147e9957703aa1ac4412d49b065e1ba469f942d1fad1ac608394f304261e147e9879302660c7c1ce835d06ee0b447eb86cf28161c645df8341856a29fa109cbc5056a2a12083c66f06822bec33783411862084c11982851f7e03341618825101e001433b86790f0a35ac615860b2b222f74358810703921aac5b446b198621eac92a41078cde0d041098fbf286e304c1198285019a0b0c41280e50cf2301c2ad865b033613b409286e9070650fc47b88f10fe220e446181432952041c3584d6b9862301c14281d50f52182cac8845117ba20f419786e9042e35aaa8dc2d906ad544e5b48365186550fe3cf86cf0e1150de19a925587422fea7dfc3410cde2bec33790528e6f0c9c5f046ab8a964d0a271c7990f2e03cc08e434189c64a9c1a0443988722bf42758c14887313d421c4341a86e5254a1b951b09ea0d0221cc4e915e90d06a1b9495286e546c3d385fd0cf210e42ad80050cee19ccac394530426196c3c99595293a49541c181250dd221f4a93863911e223e441c88c310ba019ca548a81058e074c1ca953706821cdc3558a7f1f7e297ca1ec1551a7550de1d084e2a1ef215c3b4835d07291aae3748125066a074c3d7838f0f1a1e140868ebf0fde1fc442b88f7072a1c241ae83650d921d9c7df44e384260014a1b84e30d562fe2735c10305fd1aaea1f8c2d0cde19dc30595910f5e50f4106826689c71aac27884e315e920fe3c6878506ba0d943b38afe8d571eb414290f7042619bc33b8005107e076c82a88b711e61aac735958f15f939ae305959115d91aae142943721ee20fc0ed9055116e23ccac980bf0f5a19e4735949d0d560494ac7951316d64ec460a558f8bfa50aa735c0050cee19bc305959104251aae0ed9055116e23cc3c687850cb652745ef8e6b0bfa1aac1ae870b0c721b2439d958e907f50dc57880052b2650dc5fe86790cde19dc30580cd050a43dc109823303aa55e445b88f32b22527441f5593a86e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c57b8467289d0a5e36d8adb0caa20fa0bac7a915ca22d447488b3253214c4578878d0cb61e4ca58856b06522bbc16c8aed063a0c7c10681b5052e09ac1ad4147a2d2058c04e8107000a051c618817528462daa0bacbfd02ea30d44e489cd25f619a46168c15262e2fb41b882d912764c047098ad282eb27244e692fb0f2630b42998bfd06ca1ec40ea85e3182a15b4a58810d116a52743fa81752a1e023c332c1ad2a65051e8b48163013a041c00281470cca30ac5fc8bcb135e508c5b349af8cda301405c81d3066a0dfc4dd89bf25f61b6c3368c050ab6178c608810d135e2f6c09281430fd620e43e694a9028a052c1638d3b17d126be4dd89bf25f61e4c16a950f26d612fc08f84671836050c4d5d28f28a119960b181470cca21ee1bd80a910bf153c56994628d9b153c4dc4665828e45a400286cd293a21ec4d587a90f1a1e144d785ab0db6199442f4ad785b24f4a4d7c66b0cd254749828125276225ac4b392fa93571ea404e914516d121ee3d4887b16b91b3604e8107000a1e4c72586cd135e26aa4ded29d01bd26be3c6878510be0d74a5b8ad70cd619a4a8e92fb12d64c5c4d0485f866a13cc3d4885f2a5a216c29088bb135e1b6c4dcc6551d2126be33586692a3a4bec572896a93570cd43c987a9013a2da4609931727622fac08f89ae8d9b13cc3d4878d0f262fec4d38b5d25f61b6c16a86c708ce2fcc57288b7097e226ca288bf48ccb0d744d54147a2d2027408380050cb61e4c3328c2b17f226ec4df8c2f0cda1eac19a81d325f630142ad814718422fa41b0839510a651e437486e717b6306c108c1332a1d051e2ad86a917f2074c19a87ab06fe30bc5e589b9137a196c5b38365072a215c42d8853107623cc94c8dfd17b604943749009295235fca3c88c30422051c38a8c610d9a178c3844dfd81721e3432d879305aa543c18e811f036a08346bf8297029609ac1ad8be8978f0c7c18e812f045920f61aa94ed06ad199627987a922d2027408380050cb64c54334866d0cca52745e38c2104fa20f45f08bd1181614042289051050e441241ec1d5107a242c69f86e917aa0d845e9483d8f52155441e958d0dd22fcc5f39479224130860aa836f12752f1e27987a903aa2f1ca798d3f0dd22f54449d4b116b1199604e9169262a1ea40ea8555000a1e3432d87931efa48c433283351c96269c5ff8bf317c64bec29782d5240a12fc4598bc317e91996083809d22d24c54334878d1efa48c413e866b09e6001432d88930cca3a1c16a84bf09f640fca4b90e08ccb13cc3d481d50cca242e5f9836117cd224e27987a90aaa544416a84bf09f637f481f90e112162ffc5f78c2110be0d14449490b8f521554ac68bf317ce242c6064f7d813a45a498a866d09e61ea40ea8555020e00143c6865b0f264f1c19a8e4b1782269c5f98bf116ba0e1497d80b915ca0b54a8788b3063a047c0da9299041a1f3414b814b04d63df29e3c09d22d24c5427981d502c6041c00293c706ba52dca8b8bff16da2fbc98b8c16aa2f1ea4a7986658d9e14bc69f92050eee22dc45a88f311d21c2c3328740a78f19ac33484f30f1a1e4ca8882d52a1e12fc0da81ad09f644049e3837caa235474ac68e86a9e72fcca588b60a96f19a43c682d1293724ec1aa945582b609fa9e3d41d06b54c5627981d50f1a1e145fd8c3318260cd4a58958d1a7e2da41ae94550dd248c45ee5309837a038a5e3cbc716d94c164ce899925f545a63c2952f02c53a1e4e789d10b59199631c85f70d41058e04e8107000a19949dc85d51cfe4ba49828a8b150219b419a816314fa0934583c1d52af22c1c74341638cda09340b1490b8e32217c449c6e71215058e53d866d150602e419a891d12424bec1c284f30f0a1e4c7e7835d02c6297c44991692a1e0b5436d9315026604ac23f936a82c70cd40b1811f2a1d4c16083866500ce4ba6abf8a4a9cff39fc5fe416389e61ea40ea85552af23f3ca9c88b302c61f3256bc6db135521ee5f9887b17a9224e334878d02aa2b5c1ab81f704fe0b7c44952e396ba0ac45ab4e8789e61ea4aa049ab8caa1d9a49fc1ab073d24ee334878d06ae0d640fc82d904fe224e01192fa8ff719543b246658f0a4b0c2f1809d0f0a497c1ce81c706ba19946188a8d15fa30546168b6b0cda0434604845906d24c12332c785073a0d7492f81c70cca2be46088b67021a0da41bb8be9185e052c38c879f1d0e14d43fd46658f0a0e741ae85e3013a1ea4449893b127e2bd456d8ae506d20ddc577866515fd224e3c2839d06ba0e3c4498b61296e0da45b68b5b0d9e4ba2449c7a90f0a0e741ae925f035a02743c989ab0a6204345729309112622d40a5832f0fea05d40698a7d14fe26be168831e93570d746098a85135626bc336836906ee30045f38c1708b24b8a2f1c70f15fa178c616470f8e1e54fc6085145982621ec5ee4bc797c2305c43dc12527610276083809d10f6545a5e1c6e728f120d65e18bf08fe3169433d45478f1a1e149e34213836a0d6a04ec2130cfa041c2a3859d0b4619ec060809d03ca038a04ec10710f619f42a3859d0b4619ec109809d26c6041c43d8835228a539c2a382d5097e2f1ca8884f30f4e1e343c98fbf15ca1fc445b86c911361b1c2339450906b041c43d9511228a1e9c2a38793106a526c16a831f1f7e047c9d849a583aa) (ReplayFast.packedGroup 6 0xd269ce884b069131ae73b8c6a868f06841a3535d8d9e139429792da9de7034c77952b38a6a4d7261bc79f09e64aca548cc37152150762a0936c99231eac648512da2521bf48965419a24a477e8f186ff23bd50460ed857098770f242654c37986e0af461d4dfd81fe120a62ad18d07a646da61bcc3718a91cce46187330e092a761688dfd06ad2a6e1b28a978dd20ca458e429f80a60a7a548ca9715222a6a526ca9d149a0cd41978a96953b2aa452c8327153930de15a8c36a7b706ac2be4c3b856230ea548c2b315214f6634c9240a37b46f48ee5285a50a2a927f4c3d91fd14c3e9879124a44f49b491353d38d1a244a9e3c93b16f14dae4a48329128532463cf8c90964f11742298b26a68314cc9ed52a383ca4a8a98bc7af072946fe01f803b1ec546be3d583948fe30eb41d787f1192703042244b1d8f56554202fc0bd00bd2c465888329163931b66368c92997f1eacaa94b3d80b2448259ad57d165f0fbc1ec91be95bb076c0e781d515b9137e94a944889a3134426f84f509d632fa268cb2f166a134459e4ad195a246141e991aea62b46141f491dea61f04e47bb5309a81e35d2982c5c711294bce2f683c4a5c7017497852af8f265512170d29505c14a760d6930896e72c6c0e48b72a483171444a47f18b3e1fc2890c7990f1a1e5c3c29120a39b01f403d81c494e329cc2288a70a36b015c1e451698c5e09fa8a2c087038944869778230a20b1d9417a876aa1ef0b9c1ad50e18bca17bc1334f7d83564f62743c2d11a7637f60da831e9aff008408e49e7865e279a108c3350421353e19a84ed1275323632a92ae8647047c1914c618762518451d4c218c5e09f25e2c01b018e4e1a583d2410e19279e3cf81c909da04343678174937f010c35349b98db626be3c687850ece108c3b449ab86de1f1e16c87c6932b0cbc583494992920cbc4f3490b83ee07d40fc941890ff21fc42d460388a20eec301857091970ebc2124603a8224e0a109c45f0499066e3018c8c82c71084350414783ea07cc12f410788ea1b1a04ec19b013a2bec0a38107000a058c974821327262b6a109c43915fa2bc4a368af5128224f497d879304262bb437483290fd64e2457f47eb839a0d9447e8cef287d066e083819b179e0274618866d181202e400289cd13924bec1c281470f26058c73f947128da10e43f5939316d51fae5fe81d3182a156c0868213293a2f7c49d8125186a050c29f87eb184e05343e6419b828e066c9c9809d020e1e1441288cb0d562a2a44fc59d0b4619ea412c3752571084609386e709ea074c3d583651a9e23f20cdc163028e041c002878d0f26066c336821112160cd4a738e4b1782269c5ae8bf125f60e1405c81c90ab61b6c16a950f097e1b1c08f81b517ea119c69d945117c6209444f490b8422051c0b19389033619b40838005184213b44d5810d121626fc3d589950db626e4290862d06ba0d7c4d78a7f05622efa316c1c90c5a0e524cac66b0cd2041c00291b5132a0ac44c849bf83922f045f88bd5070a02e42ad812502861fac41c87cd295205140a582c71a762f8a4d5d2e314bd242e08387931c96308427680050f1a1e140e4810d12161eac4ca86db2a1e0b5408f813302561b1c75f847f0fde14fc87b49958cd619a40838005236a4bec158899492171e343c989a725f61b6ca8782d5023e04cc363814317ea119c4d544afa712297a14bc1ad0af908460a381630336041c002878d0cb61e4c108833529ce2f044d189a716ba2fcc5ff838525f6043429a86cf0f3e543c0da813317ea1b9c46484af17ee119c29e851a84231e34002810702c6051c0cd86690cda196c3c9821125c62d745ab8b5f12d6259c5b68b6114be0dfc3d581d30172156c97d84ed03ca51b4a0e821316b204943748d7f287d08463c68005020e058c0a3819b0cd219ac33681c90422242c0f284f528e21484a0e829706ba0df45e28bff182e2f843d58395021a26fa5e2c1c918c204345f98bc5180254745ec837f11fa02e42ad82d9024a216c1ad8145035131860e48c6117e62f6447e89bf824a4732485c9bf184213b40868c60842319ac3348147020e00143c98e4b1bfa079427a947128da1484a0e82111d0e084ea87813309f9084633586690f260844086951d2612543a108c1c90cd619a43c6879304225474485950f05aa084a108c79f03921e4c108490b97e6242c5f392f311f937f63c981071c96072400289bf18421e7c276810d04231b3c49d94df134e2fd410892fa9aff23dc47881a9107251e40a294a916b60b1c1ad42978cd619b43348297021a2fcca8e8c1706ca26bc6bf42978cd619a414b8bff1d0e2f844d7812517de3afc9a0930e852f07243368297135e31844858d7e98c31e7c0e48c609aff07245f98bc518022f645f3837f11fa02e42ad81250296340a630c6cf127605d45ea4c2197e62f141588a84937f560454749af8cd21e3416c949a833702740838bfb11962da4a1b8c13151613b40cd893b821a074c1b2853511fa18b642b885b0fde1fe4316483fa5e2132a14bc66b0cd25474367866b0cd23a1c982879f02eb0494374957a82c70e840a3c09d020e00140b19169028e2bec57e8aeb0bc6508c57a866d15e602e457c87a9127a250497d8af10f262b6c5728531116e226c0ba8aff0db60a5ca96832915da0b54a8784bf26d6)) (q (ReplayFast.packedGroup 6 0xf22a0bc6f309910d3e1a79416a47719bc91d95e3abc60a8aaf5c59b0b261842a41c5c1290557a615182a5018e08baaf3c6c10d7a1e6aaf2c6ef0f361b042654fdd89223f727fdc4951ff5578e0618280abc317ac11755df8d6e1ad43cd55dd8e2e14a43a04e018232046c98e4dff9c0237fc0e255db8b8a182a947c10d09aa050c94784b289c31b9c270870cabb307943de925eabaf06f422655d59a16491468055d3857a4daaae8c66d2b9f1ee435255cd824e1b9c3d5839910ae1fbc44d88f31d7e514424c8708896b049c27084b4ab931eb4ae455cb8ef61a5aae4c1d908c615c2897c335225d571e02d83caa70f2b4459a90cd808a4cd25d4c11b0156065a5ced387219a0fa484b4a6b94d62e7453a82b11751571686890d70936427a9c3c3f1270d570e314840eab8317c43cd55bfa986182aaded5ad0c2556ee2f5825eab7310ac3c78426973741e483e873920fd29ae5cd82bd056629aa5cdcb9b056a29ba979d3e7054e19e49794c6b83ea0aa21cbc1d7072d2086331829510421e9c63555b78a5211a48fc410f80760804923810e988f17346238658ab6b0ebc1d585a50b2e196421255b3ab42111aad8c6b908f956be84990bb09523cbaad6c25f0bd6182aacad49b0bd2182aaa0ca8517e60af4609553fab2a5504a9f55ab8b3a46d2ac5d58b2132435c2568f34ab5312a484a55a7860a0bec35d82e4ab4b16442cd8658ab4714a43678c56ab430f2c02b8818ab3f426486184971e690d1e31386588627215c429883b108a0d1c189559d8f1a1e0434f4e778f4e117473b559b8e422a1aaccc78d0f021a8a08bc6070c1249da088c5c3092e03bca444003822e000c08855978bd2183aaabc24b2a1943a607780ed21d13cae0b3816b1e5528ae1d68a2a98ff44341f2912896e731fc5b99115079e447a72ec02f1cb923ae01a88ea833b148c0ce48e78312239aa54c639295132463d48c909e1f1c8478747c78e4e1f1aa16c7b72859543e378950ea67f0cbc99f4ad78e5a2b5a9c1c667270554362de94dc93571c9c4d542c18dee0b02361c5f52aad04b609686c2a84b1ca4a124d218b7a3482440c55b11011f2609287c88bdf17bca864a33a0f60f848364a2b8bda16b24afc7a90ad92566a2a87010e06436a26cc4d91466257a26cc4d912b2138451544d989e613644a85595aa7e12842518f3aab0f28c451c8469144909061209586ab273d647c084a309123e1aac7d2df084d54de3c68793099606d428d528d8a6e22a4431409582ce04540058094974754dc9468ba2ab1b1744105558bab163cec2538f2cab1712ac254909eab0f3ecc85e823b20292e861948ba0845717bc1155581a0ee096612c9136a4cf499c89b557d85a24c0245cc7ad117215ba123d07b048e403a316c10d0c5955e65c38ae1066a2e52ab6d12507de44da957d2af17f11a5634a9356aaab41ec1f4906c9f9f2e1c7e78b909abf129c1da4baf975e114c22e8bac91c7074c6af469591c61a526c2c0791b09554e7c18bfaaaa32fcc5b0835f17cd1e5e3cb80de9e933d047a884951e91408e20f87649f47408c12d8243049e3e8a811d0231f36091c7e6502384a608e48115545a1ba12b479c5133aa8a12b424b9132aa8b446424c910eaa8343442568f32aa7f427c84b84a51e5954de5d18499095a4252a88c6ad0dad1e5e04e95110bca1e5ca9f8610a937526ca9b9092a93754dca4d553faa224e242e4951d0a02537aa9bc3d907c6423aa99d51d15a1549e80782391f55405e80b82391f6954761f683e72125544604e9510aa2f42941ee90ccaa2354443c68785220a011420f83b70dba1d92a88c6550f2e545ca8840d1839e0342a8bc5e50c19544621094f3813a441688294eda17a0fa4849510587de0f8c84d50e1a53a3df40718ec323692b7e36e8ade99e71e343c2876719e62b7e36d92fa919744341f491288fe3408412391368f2f1e5c06f47d586522c222d8c5b10b76465a3cbc7850f1a1fc487087650db61b7488280a70f321e5c3c98adf076e232c3ea544fa1720fbc866429b853645a2882c7f1220a438620f90e127120274a2754dfa9be42e2882d10504bd513ea2785e329bf0f8c84b54b79ec604e48884dfd8d8a37f2a52c073294952a62dd91a4a9370f4c8515497a0da0f4c837542fa85e4272a27c5e321714e1e1f3909a95bf1e343c28765220a2b7a971c4b709f12b7e982826895bb2b7c56e51058f1a1e14882522383e6081c0144c4d865e3132885d49d24462bf25b9cc7f07c20f5c8854add95ba2dca920c0fb08fd41560e983350dce2c727c1d44f16d139de82a85fd1aed31ae2fe8696961f39dc6358335161d26e67c184951ec91a46aaa845d0d211fc63f880bf0ee2195c32a80df0842028492089b9075a3b124dcc67925b226e41b8938725c63b12870d3890a011fc606f86550c4a438433d92410fe12cf61f1906c8fe31e4c31286550fe2195c94e8dc308364e240608449167a099a9b5c7af073125269b5833512911a563d78694a51b4a347984c6998d20c9c5a35455a0ee433437f90d08c4311743104ebb821a3aea957d2af16cd513e1af8beaa55f0d7c5f44b3d967a4abc9f354378f8a1b1a347cdc31c961994050868e9b87392c6e14da79c9604cc160950f1b4d3c8e98094551e454abe890805d255d2b7e56e81d3039a2b7a425c2e50605) (q (ReplayFast.packedGroup 6 0x322a271c557184d037644183bf07de13343478c6f0ff6155c3c292c919d637042ba853d19fe1dbc3368c4519b22d0c5be8461021a2b346a480c109c6010406e4c4587de220c2ab86cf168a311466d93e108c2322ca978ace99ff156c2ab8d2699d7156c2ab889527b219f4336809d1b8e37642dc8e6f0d9e1ce4655853d1ba51fee2a9854927124dbc6e081af0ff633ac919881899d7156c2ab8aaf00ce2c9263bc53f27b63c3a392c7250e5216b2637cc6f0a7a3b1a637c55b1d8e31bc7568c9c98df0fbc266945b0d1e3b1c9af877d0ab6067c7568c77164231bc19a8b1d00ce0d845559389193d328e336881898cf1704248873d2a211a3e67f83ef077e220c2ad85590d1e10046338ca31b823252651c55b0ab2319c347840107de33fc6758ca50aaa328ca2d8c79099a0efc441877d0aa6067c3fd8ca716460cd458e83e30e7638ec2098eb099d71a3c2008c6719fe0fbc1df88830ab2156c2aa8ca328b631e4266877d0aa6067c65287fb1646329c19a873d163932c619a8b0698cf1a3c2008cff077e220c2ad855318ce33ac65887fb193a32e46a284a7092212ac29a87391a662de472294931c935694aed4d4598ce156c3478401193a33ac67f84cd1106351472483d91cad32c6633868f0802156c2aa8cb09a8b125424c8e3b1b02351272dc3af0a2611d47534ceb98ce1a3c2008cff07de0efc441855b1b823272633ccff07de0efc4418e5b0a021a3c200840719fe0ebc26683ef077e220c3be855b0aa6067ca2d87fb176e327c63b8b21066a2c741ec80670e7a2aac6758e5703ca17a48704bb78aa60efc3fd945b07de220c2ad86cf176e320c19a8b0707b24dd23fdd36f0f6a1c840d887fb2b7d2ede2ad8553165a252c9b787b50e4235cc0d8879b191a56fa347ccff075e13341f783bf1106156c2ab819f158a1404a2d95f91d8e1a3c4aa8b2516862c642018bb70d9e35cc5a293891b4e29545868461152e2d041ae86550ed91a3ea2d83bf0ab6155c3478cab18ce57bc44a8cd9089a11840608acc98cf155c2ad8cab077e0f04305947100ce2b325dbc6130c2217a4af74ba786620c9c5db8da718cd1a3e1f7806b11060ebc1df855b0aae0f640339375160e0cbc19a8c7b174e314455184030dee1a3a583c77d033e069c3ba8b06a6eb12ac24c8e491cad3b1e2ab8ec71662019c9ba8abaabf333fc56283ef077e220c72dceab1b8257e474984b707b2396aaffce5b079e38faafcc3ef110629042358eb9111e104c20d88651c7e344c2df94d6a7c31df40cf8775066a0acc3868cef26d53ad6060844c9a67360469e83d9096e34ca6e0ceab094e12ac650ce3f28fe3522562c5570ab215546638ca1199251c45628067166d32862ac85570aaa331ca2d8c870ab6328426683ef0efa067c6658461166e2b1419a9389163a33341b2936316f533fe20883e319fe0fbc71f83bf0c1617a46b04cff87c6104420c8eb519fe4f8404e8dc0a7c315cc9f04cff8aae155467f8dc101ae037c56553a7912a182c2f4844ca52f1e4c22084caa46719b444a4ec78ab6155c64b4ec19d3635cc90f811d099603dc2f486c70b593ad6441855b0aaa14f42a18401193232cc3678cb09d4f530c2d64e9b802e009408e4d7f802635fa6b9c5e70dde16b2693ccab0d9e32b2456c04301590f5e1eb8e268b5f22ac29c43ff808a0eda03cc55b0aae01e431183fe877f220c69385c90b9e0efc1f78eb8877f17241f783bf0b130fb474f43bf8bae17241f78d730b2a16bc2ad85591d3610542088d131d5600dc52087391d264cdc401880b100e21ac3ef88ad24e2346c3238645095616242308d49012e4bb400383bf1cb53a6e736888b10f248b440688cd1d363aac39c92329d37107c99b8d129d1f05843ee4e6f8c3a222c912863e9cc3222caff8d1a9c933a3c25b8e9c9c53007408e4d87888646d2693cd2711050fe62ad855707f135e60c493f09a37155c2aa8d1a88d7155c2ac86ad08d5349e1f18d2707de38fa693c3e31a4e35861ec8e269483155c2ac86ad09223584520846a9ac3155c2aa8739092214da693c3e30b9635846bc8e331b0e34bc24c846d1a4e22426c3c3e31af238cc2e28e450b9635842d780311cc233fc724805d1b0e08e494b86ad0aae15649168889111611ac7148491083238ea730c0310d5a155c2ac80d5266e200c40588890fbe11cc00580969c9300c435685af00824e9c2cc85970aae15649168889111611cc71480e7010200a26bcc3e31af20fb471b4d798b2a164425b83cb1aa300749754d118aae156424a86ad1a2223d268dc7390a6d344697c846a80f701ec04088189117156c2ab861d07ed094612894da87f301d41fc488391060f8c7244883abf235442ad83ef07b20fb40178ec11cc23a9c2e485e9076e004402283cb1a3612dc06a8e9b110611b42498eb5083a104476395d51cdd220eafc8d510b920edc0258d79008a346c2ad85551122222c446880d110621cc232867d0c1e08cca868ec729b6107420985831d6a3444737560382ce14e2236c5570ab203bc236560187f257fe91688a6abfb1ee42bc55fb8d6611caafcc3ef07c63b046c08e48abef1acc16655f58f6e0e72af9c48f29a52b8e2e18ae2a69714cc1b2934a984330846c58818abdb0174af655f186f61db2af7c7b90cda15f40d7844ca413482411855ed8bea) (ReplayFast.packedGroup 6 0x1106015866d08824c141ebd5ff07c20f5a394c3e31c7d13161f780dd089a12ec26280fb0056155c2a983e319ce38fc3cd8631075e171c36f85ad2712566c0338954898b140406e40fb81ba03ec01585530e52131441b95de898b155c2aa8cd700561ae4336929719b206b4230857d098a2b32394c775034e067c2ab877d00561ae435d84cd0d92154c3948501106e577c3368441252e4c1467681ad0afa220cabd8b410bfa1044aff488391060cd41978c5118ca54bc2308a98906f1ae435d86a90aae15641248ce919c603c4239889119ca20dc68a47298aae00ac35d85010e52220c01586b91bf6125c2498df308223812441c4bf161a0ca458c952f033229542308b408e5304342ab8067259229949a184c588324a8a07dc76f103219b42ca889500561ae435d86a907de155c2ac8e6d1bd63a4c0788473111a21cc445807907f23ae46d794211a25037601585570ab2155406e80fb0f2619c433c87290d521aec35c84c5098e11040d68649167e13ac7338e8b1bce03c4239888d10e601e41fc8da91c263432394c7930ce200ac8d18c270ba60edc00b8a2a81f700ac2a98819089a03ec1e08c270b130ebc2e983b7002e306206ec0dd242d03eeaef86b90d6a06fc26340dd87aa00ac07d86b90f265614338867501ba16b21eac02b0ba6171c2bb43bf87c20f7c74f40fb8f262edc26240dd8aaa3ab44dd402b81ba03ec015956f01f600ac29e83bf01ba03ec0158ac70f721e04441855b0af606ac0f2851d0b12326c2308aaa877f037407d802b0e521e0c56383bf076e14f4008857b035a13241ea83c88e5300ac07d855b0ab21ca47568ca48e5300ac07d80dd1106156c2ac8ab516461b3c39485790c9214fc0d79217194d1ca64418b230d9e00ac07d855b0ab21ed43944b238ab6156464a8ac780563ab407d4ab5805603ec06e87852add16262c484a1093a122c71d850d1c65162671b8495094e3a2c2868e9c8057037401583ed07b2394a1fbc47507ed00ae1ea802a87ef1bbc09843d581ba0fbc2f48588805700ac1e4801101ba0efc1db8c2680572ad407d8ac708ea0ec406e83bf00560f541db8401002e3adc22343d587aa38dc1e78e5287ab0f541ef8e26805703ec2008ac707822ad407d8475076203741f783bf0ab6155c59183b7002e00ac0258eb70e4a16b440c8617036e147420e83ed1d3e399c6b68ea31a420fda591c3ed01ba2c8a563c0dd184e03ec2008ac701ba0fbc1df83ed1d3e17a46374ac78ab215545634c6f9c720f2a55ac0fb08022ad2613c3ed16470f8c71b4ab58ab2155459180fb11062ad465e86cf19a12c8e07d80dd098a2c8c3c98bb78f1a1104a3384c6964703ec59181bd242d2c8e06e84c501f6131c3c59217144306dc221851e898b131426181bd0f26113207dc883077e037407d8a210aae15546608b3f09d63a2c24a84991c6e51fc6a04a218aae15645108ccb0ab2155c63c8a21199a220c3678cba944331e407d80dd07de0efc4418a2118de0eb467f83c119162edc305946b0f7219b40d681e10af220642638403080a10443c58d731646005c7604a219442037407d84c7035a19243dc87850af606f42618c79077e220c63883c11032182c2088c26944303742ad85570f061e4c32481af1442206464b4a2181ba03ec3c18649035a13141d686f30dde31e41df8a2111052c1e19a84f5160d28862ab8c711442306263cc0dd18ef1ed42a4857898df15fc2ad855718de06b40d781e109921e4c2268c9718f632ac5928b75021a13b46584c6f8c921e0c3c287b50992575c6384c2781ba15de1f78c2681f7311464580dd07de0efc44185530aee4104a36938903ca1e143c4857b01f631c4241844b0b3a10443058c279d3e0f7c71f4577988a037444185570aee15e43dc87b518f115de62280dd0aee19240d8854919160efc44185570aa631c46378461184e19b463b4c278762579c226881908fa120c1e08403004a16b22bbcc450a92322c06e83ef077e220c2ab85530f0a1e242bb87b918e231bc07d844d1032118423f83c11986182c6134c8b81ba220c2ab81af0c921ee43da8c71018231e6637846118ef330c66c86cf19b531c62ad855719fe325a637cabb159a1b3c5674c458aaa155c6114c279b823a7c20884a11c7d306620185ac96472c8c71984ad1a792c8e24a8b22976f3a4c24a849919412dfe22384490f2606f42654b23893234ba55acab50ab215542a18cd2958f111c649866d158e11846674ac5888e11243c693ec956b145c28c878d27f52ab60af938081bb037428047fb8d1248dc99f47299d5a329a347c5570ab23062271c7b518ed037606e888309c614f42ab85591996152465d86cf1999138e06e8ac50d1e3aa4347935f28b6037426683ef0efa156c0cf8559194a31c463c8b23066a2c741b08067194e4e2455640dd8d1e13341f783bf1106156c63787fb01ba138ca2d8dc116fe33fc39493650c16184c2cd85e7176e2cac65c8ab519024d0c6d3878118be4db419393c68e53220c63783bf07de133434787fb01ba138c6e08b7f19fe156c9ee87b90afa06aca03851d0a321ca423384b7176e2cac5bc8cb9021a14d46998e3b079e395a5bfc819088e06bc1e0857d0f72182a271c883077e0fbc266868f18de1fec2ab85730a7a152c67f876f09c61b3c6228b4516fe043458383350332)))) (q (q (ReplayFast.packedGroup 6 0x5ca5bcc27b018a30825bbc287298d2dd61c5838714552dc625394d6969706fc0e081b103720e2c1c38a2b1bfd2d16286947a8ac315849de4b438b3a16543084b418d7e0b9259fc0bf1d1a2cde3dc947108461a8a34ac2bd08b61a5246ed02f20b60cfc835485998da2d2a386c7a710ae216447988dd2b961c32596c383024a1ff2592c1b506ad2c8e3dd839c96431c9ca8d4b19abda503a306d5a50c190a4e32d809d05252c561b4839a961b08ac91786a496130dd496e4b0784f6020c8a24acd849e403a563c4f10ae12ad615a86630f5a57242318d768a1f143c23e4a218b7a2882557d1331e912a8e6fe8cec953303c4afb4a61884e570c2174a518b4216643054a2b8ef2529a510c0371a51286e8c291e3092a47621ebc3d722e1282e2cd85930c1525d60fb8c6a92ab152c9d2494ba81e1b0c160491185a60c6a451c78d06ad220e0698096813700d40b2809a8f7b16f4621950c8efb220c3cc87890f7a1a8c6df8df10efa0e2c159889997ba0c9c57d477d84920e241c5838d070e2f045ea877d061209f413d8de10b463412441cdbf29321df43dec38b071a0e1c71e477d84920a1c6ce4779871e442a394c1d303ae295a383cf2b1d9605a476e468f808e4a822bdc1ef00e61f022b1c5610ac61d0a2a9c45d180d11de24a94d726525442220c5c11c4a54421ebd1c3092a46e21eac3d51e7e125479e43d5895a125c87941a78a66073c96d41a58a5224420cfc1ad24bd03ee451889881bb4bec352402b839e4d3a00bc557002e156c60183d50a7a516c00b855b17e20f542bd87bd0a7a00ac07d854d196a055c34787810a361b7c25b80dc81f70f543de853d28b6005c01586c90efa1de42ad81a5033e069c3ba83d7088232745bc80fb165511061ea853d002e156c5af83d50af6516c266801700561df42ad84771642327c19a8365088111de364877d0ef2156c0d2819f034e1dd407d8b2d06ca1adc29a8b091c3a111617584be81f703ec38343d78aa60f543da857b0f7a4dbc0d587eb0972111427183af2712005c015855b08ee1ca41eb897514c22b7c2308b768e53005c015855b14162aac56f8461193511de00b802b0ab6252c5288adf08c22ca21ebc3d50af61ef42a987b526de06ac3f584b9088a027401586dd08ee0434394857b07aa4dbc0d587eb096e06c427184070f6a005c2ad855307ae17dc72d8b0714351ca63948d248f7b13f42bd47438bd20f12383cc9f1972320c19a87bc8af70f540158c270e0e14f44aa85d30af606aca5988828e0f00ac1ea80170ef2156c2ab81a5033e1dd43838c970afe31ec36485490a9632b45ba80fb16491c1e2ad80170aae0f542bf8c7b00561b243bc819f0eea15ec9d2857903ca2c945ba87b90f6a2abc6558ca9195a0af419a836507321c1c3a149558f6a14fc2bc48838a361e042bc47eb8a7e48d23dec10d09da55ea394c04902390f5600b855b0aaa3012165c2f505de0d5a00bc72907aa005c3de82cb00564ff43aa86de8e531ca428047c783c60e6a3decc450e53005c3da82cb0e5200aa383c02b0d921df40cf87750d0a1a2c383457783ca15ea165c0170f0600ac36485570b4616542d486bb12aa28843dc87b50f7a15dc26682cb1d8e1f1c66e8cd9168632242308ba7159a24ec9b18b7c8f8f28842bb802b0d92005c35d89550f6a1ef426682cb0aae1f1c25f87eb066a0ca458647eb96320cbc62847c7802e28843da802b0aee1b244aa87bd099a3b1c3dc859d0b2a182c2b9877d0aae067c0d387750f8e2c64abd8067021a2a8c9b18b708f8f1ae42ab87c719b6220c5a247c78efa1dd4364870911f221740cf91af06ba1ae42ab87eb06c228ac3e38b649457155c58a8c75110717f45838e9309263aaa165c77d0aae067c3ba8559199a321c6658a9911060b2a2bbc01714421ee44aa857714552a662ab855906ba0d941b08b7b241a31ca52ac745271a46ba515c5590aae16542ce8b370ab2155c6648ccb0c1613d42fe8e9e8aef005c51087b900561ae42ca859d0f0a1e0c263860b035a06f42bd8819082215da510c95500561ae400b87850f06155c2ac8555198e140426381bd167e20642ab855500ce309c56584150cc9255601586b9002e1e143c08401088e288440c401792aa005c2aa8c1092ab005c7568ec69107155c2ac8c87066a2cda35bc3290fd51a3e35b86b927990efe0af872d06ad005e00b83bf0d1d1a761ff842a8d1f15642aa8c1a877f3ab41df44458e4214fc3cd81b10af903ee1b280fa877f1a3c00bc5570aaa0efc00b80c1088a2b2c015846119aa19b444185cd0b8e1a72441c1c10aa600ac2ab855501822b2c2308cd50cda577c9a686de888b005c0d7802b0afa111444185d308221524a598b7e910711141f18d60888b005c0d786490afa07040158553088a12ecaef879b0e961ca636f85d30b8e1ca2383c39919de1c1a1dfc883002e06dc9b48ead0382154c01595df0bc61b7c28085d30b8e0efc71b48838f26005c0de8445099600ac35c81b726d21b7c06ec5d31105005e06e80170a0113162cc85ab0dbd005e756801688830fbc65f40fb8a6a4fcc9594017898a00ac07d844110321124338866d075a25542e983b7002e16b24aac02b260a1ca61f787289107171c1eb4441805603ec2628589088120de2e386de898b19d41e0844c8883110422683c10989) (ReplayFast.packedGroup 6 0x15ae19789a4899714844e689d10f3e1c641c084e91be2132c50f8a2313d615542b5892d016a283466d89d6899714842a28d411be227344e8879f0e320e0427483ad07621b3c0d2855512c202d44d381df0e821b843748a290996274c0a7811f12860754a05856d06ba22cc9db87cd13e602cc3e389228e83258405a85450a421d0449589d90cce198c508895714711d064b089a70aaa1b3c3cf8719070213a41d583ad075e0ec446388c3099e22ec47f85690e8a1d041ae86390d0a2dfc99384290f7602a443f492b92c202d41d683af076224ac5bf89e119d22752495c14f12c2269c0ef85210e32255c495835d276d24ae3dd86cf0f3e13a49ae874503b2241c45d88510ad2142c21a952f1255258638c81db195515ae1b083292a5906964e889cd0d9e1c642d485971bb21b7c1d68ce5146e155c0a781a50a16258451f8957142a15ac21b8435236d15ae3cf87190702230c47f856b1a5d2586367879f1a65069667286cf0f3e1c641c088a110a223fc463856b0e8a25844d3835d164628fa094c12901f60692496c4e9199a324c4ab89d7125a2894ae48663258d37c61d683b119da350627484fb165903f60ed87a9066a03f24e8cdd913a134a63d484e91a8215a25d5cdd917562742682c55b1a092eae4d88363139a1c640b085a90b2e376436f833d09d2009c1d5801907621b3c0d3811d17560df41d08d289bd713a427e8b2c9bcf019c4964de1866a074cae9462d8f560cd43164a1f939a0eb41d88a1e9bb3374c6d4c3ab075e15246d4842699b7199c46188b308a215a2094c4690251287e37386e9143d248e38d8557070227341d683af076224b40ce8523125e24943748923118622cc66d845716fe24aa491c6610cc624ac666892293c3198433389e094530eb41d886e70dd228a26e9c4e90a022cb26dfc4331b7d371e7bf84951ebd3346a388cd09b8312541e78f7e9b7f0eac1d68f6f092a3d6a6d7c3ad075e0ec47b88f7508663daa6d4c023003215349c480ac9b3b1e5c6284d779cc650426b6c1d52a713586228845d14313556995895e9a1b0eb41d886e71a1935066a0845d148d35261d783b1118651e438b8a2692a3049c75f49438b52165c2d2859f075a0ec437386e912a233b44a14d45817e2df26a0c45112ae2872301c6670c0534f619994b09a67339467784e912c217f42674d2f86d6269a694c5a90b2e16942cf953499cb0eb41d886e70dd23392693c36f2805324e1d683af19253496a3895b4928f0ebc1d889469a431ee43514d1d858e0bfa68ac363261927a61d683b113d233b45074925875a0ec44924d13875a0ec4093812513193436374898c99b30d4c66c83549a0b199c6aa4a29945233b44f64d0389d2069c96d81d5127133fe2748b2c8d2b198434a4cef86fe0e1405a89da87770eec9c14a27946e2ab450049618cc2198c50a8ccd13b522e622b8661117113a64b084e9129d258651384e989d613a44b04a3194624f2c4974ceb8a9624e2674c663143105c60e6814d02e1211e423945c944f13d451341bb83761e6a137c5c304dd0f5e1d583ad07620f5c1e891f3092a47fa673d58708c224ba621c5c31b052cfe01885bd18860802596c3ab075a2b42117c25d045d2c96168831d06361e2c59249a984963e824d0c3ab07623e048cd899d9f16125c8fa498d93ea33b451a496b899a564a4abc3ad075e331a05ac0b524de269a4a0c66f167d24863cb9354816b269c05a8b0912d502d64d38ce71242072c66685a90b2e16942cf89a913a2156c05a895727f226741d0953508b24e7445f898d165a25024c6c3af076205340a589b7155a26824abc921131a01944a0494792ae2ab44a34ce7a85a269a672c9ef19da28b2671c1af24bd33761b48b22924b2494676892e99b71ea4277856899b306ac3c0839e99af50b432c4cd599aa14d42998a2299ab25ec297898099a70b4417e4cd1a726008c1d58019075e02b421345418a82330a667c4ef1ced1d1e1b18746999b19e4666477387764df426b8772999b0eb41d780cb089d332e0da81ad032533268f89195092a47f2663c66d088d330e0ab940699834e4cada4cbf8f0a15f223bc5bf08ed287e4f58ced143d05460a88119032532f636784ed02e932e6abc8c82996b559c1824cb1985a32b661a94b116d532ae1b0935c99531e6c2898ca4994f1d643a7879a994b579c2414ca1a30a478c2568f76993f3dfc24b91da993b14cc0e79370811302242074c9b9a064c5a64bc6250c4e1e6a52ed4b114b9325604e8c5094c315445304c8ba5b216b431582a4991314342a84c878c4a18ac9aa4c8395c22e445c38b4d172a2e5c27994b090ff2a2c8ac8c2a887f21fc21f4c7b835e1e141524c798d72120a63acc750d1a516263ad1890d164682620c40310312a9e5fe950718612a567b3849d1ec9240e13f827b0c660d5a002c0052679020e3158082855b240c54a82ad05562a9a54aca95056e3102639d021050e40fa638c6af059d31be3d986a498d71e0c3c986a498cb0cfc68e827281072ccc13e8083054d314605f82a6988b03046514c278caa1a8a46cc62b1d291a4e3a088d90d253086a06806900ce2b824c3c6f7130d306e2868dfc98331cac1ad4bb78b3a16543054ba78d7214342414b7d84360a9a26ec6e709ba48f243ec32f09ea21f240dc64710364b2a5bdc14b06c6)) (q (ReplayFast.packedGroup 6 0xec45008cef19ca2ab451b95dd236e23fc6a4843723a106961eb89b100460ebc1d880b50a52289c05a8521136214a439a8535139a1b3c3cf819b0ab616a42cb86df004613a4668936502ea28a451c86610bfa3af42674175875e0ec4556854112e502d64d889cd0d9e05d405a89b1079e16a42cb86df034a009c1d58019076247a48c691db0a96125c08e8dc0834b0eb48db40b593622734367879f07ae066c2ad802309d20ebc1d88a0119de33945568a370e2e1d1448288ff11e63524a1f866713b602d419a895a82eb26c44e686cf0f3e0f5c0cd855b079e16a42cb86df09d20eb41d78cff034a05d46778ce513de256c197943f11e247448db84371a9105d667f835d02ea4ae44d34175834a0d941c789cd129226c4367879f079e16a42cb86df09d20eac1d891e9231a476c675849703a605d42a5896e87af33fc2b28500833726c44e6819b07ae1b3c50e84b314850f5e21a819b136216a42cb86df09d20eac4ab850126ca0f5c8cd44b3999a273427489e31926255c49b8a470bfa2ad221ac19b13620f3c01189cd09d20ebc1d88a1d13f228543cf8aad0aaa14bc2b48a11116e22cc45a88bb0e2e226c47988a111d257743a2835d086a27a437384690966068497a44358f3e13a41c186e90e0a231ca1f867f0652286459189a683370eb41d783b103362dfc6f5419b93620f3c2d485970dbe008c4e683ab0b3e0eb41d783b1143a27e43678aad23b6066c50884690c16283c9c98918879f26c42d485970dbe141421a85070b4a0f3c24b802700320eb408e8f6e8b4b14141d685070b52165c36f87408a0f10d4282802700320eb41d88495095a0f3c08e8f6a886b141c6608507120e21fc66185a50b52165c36f89cd07560eb41d783b1124a33bc51b8427084a14a4ad195b7030e18e48fc8a2d086a2dfc49149258a0e241c43f8cc30b4a16a42cb86df139a0eb41d8852f238e47e4219892d124724bc2348a10920f0eac1d784270152248a43fc50700462734367892b1411141e28289cd0a42152c28386cf092a12b452189631a1a13a41d683b103aa344c90288b70fde226c0a184b3065e26323a0c3b10e81141e28283ad0b52165c36f83b10a0e1d061e791ba8a0f15142a585050b4a16a42cb86df139a125c283893108d2249a283c54b0a420eac1d683af0866397c7b78189031610a431c89b7086b10d400b850708d21d046868a430f524b1c6944741802e13a41d683b10f3e577448388ff1176230c3748ce508b2115c98d8925134e4f2c5188ced13e514163a085050a8a14143a085a5139a0eac1d683b112721b3c51d854b148621fc8b78433143a324c4ab893708c6291a43fc6cf0a421264234887f146924e62d485970dbe0eac1d891930e8214141d783ad25ca24c423489cd0a96249e4938957125f28744f48a150ad62532493c9271ac22852493c3ad075e0ec46498b7f125e249c5164931875a0ebc1d88a110a96324c4ab8b7f146e24c4493c4632b0d14163a085a50b52165c36f83ab075a0ebc1d88cc3124e24ac8cf92e523261414508892d92ae56d2495c155139a1b3c1b794631247330449b845f14851d062d285a90b2e1b7c4e683ab075a0ebc1d887411246249c49586cf130a3184295919122e611a42198a3516fe2872495c3ab0762467c8c9850512fe14d463049278b52165c36f8023139a0eac50489ff0d9e14a48cf49238b52165c36f8023139a0eac1d683af07622ab45628a0913f21b3c97247418b4a16a42cb86df139a0eac1d683b10e82464c8b786cf086628746498957126e118452347418b52165c36f802307560eb41d783b10e824b944918551155a27e45008c9312ae249c2318a0492470eac2d485970dbe1d041d783ad25ca273429e8919125611a45088c9312ae248c498492b87560ebc1d692e5141e324c4ab8ce692471184ac34919875a0ebc1d884b116fe27a450e897713ce25323a0c5a50b52165c36f8023139a009c00c83ad075e0ec4367849914122ab451d8469146a2dfc50e811d1b7d16962d485970dbe008c4e68027075600641d783b10e8245ec8c086cf0922126450485a51eba2ab451d8469146a047443fc3ad076233b44fa84e90a96290c4b18d2903aa344c197932c8ad71ba42b54741875a0ebc1d88741092a0f3c8d347418b52165c36f83ad075e0f3c8d545a587560ebc1d8917f23a612548eb45698f5215a2265c6e906521c221eac78b0ed10a0e3cb86a280470a0c0118dd90a9634941ea8de7129d0f566ec80230506152c69283ad076237ac6768541139a27441ea945b134d0f5638c838f06c225241ea81d703a624621eac6cf0f3e13a41ca8a5510ae14a44798a29287d0a0e0138019023a2eac4bd85a90b2e376436f89cd07560ec449c828312de0cbc5574283975616a42cb8dd90dbe25ec27489a1034b0eb41d88ced09f9008e0d28bab139a27444c0897b12c202d4011833d0b4a0a0c36785a90b2e376436f8027075600641d883d520ae412c24b811d1e4d0f565d589cd13a226044bd86cf19aa1c642d485971bb21b7c19e84e9004e0eac00c83ad07622cb408e84fb1a0633b419f82e507aa43aa0d2c9d10996330c3a08a23146e14a40d24741899626c44e689d10b52165c6ec86df067a009c01185a507560ebc1d886cf0a5e258462b8df1016a0b9414190f520b20cfc8b38187084d) (q (ReplayFast.packedGroup 6 0x137a493c0191d6d249600c945e92470064a2448cf8032233a48cc01925b1244600c93229217006497d490780324932482c019247123fe00c92769193006490e48c78032487a014c019005116b600c85ac91431ce432248978d5e520a43fc53d12010a3e147842890fb1e3435241bb837206ea262c1cf09890e563d483948517075c14543b1893a0ec2438c1d5158d13763d384dc87ef16741fb45ab807e2b8a170c5ab05c1217e3d894108a1f1b0428748418b7e2dc2128c5b704a11ca60ed8728825704ac488483f86e255f21a7c07f069d201600b8d388f93005c6e64741802e38ba39ac0171cf91c1e00b8e788e0b005c6c646ed802e378a34ac0171bed183e00b8da48c07005c6b445a9802e341a2d3c0171d09169600b8e648b3f005c7384569802e3a2229fc0171c9d141600b8e7289c30064142801f263913661c1954c812b00d404a432b86564c1a26bc1cf1d4113163d19340872b0cbc9ff434583e21f22194c03729490b8637882e08647135c30140778f3e01da189c1c9186d0c3e193900885231eaca15428f885e15142074129834a3e641218faa823f047c09480a90252047c42f84c48353030440c41298b4e247426c81290aae053c0eb801f01660e140fc81f5127a27243d583350516216c0d48125024e26644c389b2825304a426287b3023e195492d89b485170ac41cc412994a207cc0fa826314a226240f981f51f45047e4b3811f123a0a2c9c484c4823f0a2c95c811f13460a3c0a68557039604a40fc81f5052226644c389b3024e24f2148c1251279047e08f828b098a26d432a82ba8253007c15880b3070a1f3442983970f56272208fc01f13460ac414781cb0166131414581f903ee4c041c281f50252261c189811f140628bc0a5855905221f34429830e852307e40fa8987145e049c4ae411f83f207d44c3801f0562072c05984c503ee4c041c285ab004a4d5c4298291023e1f340a2814b13fa14fc9759234823f07e40fa811e862707e40fa8129003e268c158828f039602cc1c28557029a270c9ab885b023e06a2187c3970f562912094c01f13460ac414781cb016607e40fb84c526020e140fa83230aae05340948a0313e2291438d87ab06521ba41cb885b062606a41879010825305342ab801f0562072c05981f903ee1314980838526ae216c0d4812913ca04944a24129803e0ac4331935710a64a6448792b7108a1ebc2ab80b3070a21c409489988647268c2d289b5051e007c1588663098a0a2c15d863908c24d6215dc7b527510a4600f82b11b790a3e147829106be268a148c1f903ee1314980828f0a0a27da147d2b905170a2c0fc81f7098a4c0400f81f5072a267c4b389bb0296073c270859f20220d14148828f05762664191856913450aee00f828f052215541c281290f620aea270c1f903ee1314980850509b3268c26281f903e6138417d43238aaa007c1c281f903ea1ec49a9885b10a606a419188c2872b007c262809d072a247495a89a30566270c3d98c26872b131400f82b1057750b44d1428b898a50b44dd85a70aaa07e40fb84c52602007c1c281f51346259c28281db0f62052c806903920620a2c15d81a910b60e541848999130e136427f90428b4f07e40fb84c52602267a2d2c06712b905c62958170898b07e40f984c505f9167e00f81f903ea07dc81c905d050e406a2cbc0171c2d0c8e37083228adb00e4a48456983f207d418e831b0f0615060d6839e80d301a44c4411f823e0c6a26cc1f903ea261c2d585990b4e168426c45078bee099200fc01f0623051c4c442bb83f207d408f830f06362662120d061067e40d2094c345061e0c44960401f932207d40fb9283132204a43b8801f0482141c49a8459142d09062cc85a1046607cc0fa860f0481007e4c88771003e07cc0fa8a3d12660aec9318507803e264409485410a0e24ca2a0c01f132204a4231845b1425141e22b89288a0b259c1af899e89d3075c34a4129819619e44ba401f932207d40fb94750542007c2a581af197d007e4c894750f0a07dc0fa82a1035e15f44c8947503ea50140fb9283054206bc3c9890b03f206dc3c6835b037a1e1432d85ab004a007c32484cd26de14f424184e9136614144b6897112fa25e409489828a0b14144fe89e513f6280c50383830dda1e844644505936a273c4cc89ad02531bb409444e98f2620fa0cfc31d06361e0c0cf44e186f23a6a25ac78b0f060da449f8356896712dc9f3448786ae0d4c3198e12886f138444b84b4886b136c4a843d79f023d644b5899c879f2b441ed83ed07ce45b21d8c4a1091646421d7c49d0936121c8c943ad8e0e4c621d5cef922ae059c7a942ad855a29aa14ac7af167508e63d88d76816b198c05a41a584722b320cdc841100905d63c68768816b083414a40278f9a1fcc0b640238f4615b200ccdd31b52008c05a8985033626c41e785a90b2e1b7c01383ab0032258c08e810d1b8e36ba05ac3d70046290c2a589631a4a019c49b40239362008c1d780b50a6a05d421a83af016a148466881a503360f3c01189cd075a0ec451c8deb0cc233b44a3887d13d910d64e685a90b2e1b7c1e789b10d9e14a48f489cd0b52165c36f83cf13621b3c1d78027075600641d8854b231a476c24b811d1efd0ebe0d289b1139a1b3c3cf83d70336156c1e785a90b2e1b7c01183ad075e) (ReplayFast.packedGroup 6 0x4344831953f12f134ce01e8f189a5f0c7c68687830f26486a141c7b3050534ae4d38e349a5335fc71a4d2588420f3a690c6291031344e09881bd10313436572831e9a0f0494a5f94409a0743dc1be45ff9292109a043c0870bfd33fe29e937699fb11d49a34cf38a7a359a677c4ad19f933ae00892e699a3334412f4ce98f521e7c66f4ce78b7e170ca54900a99cb171c3a689ac99b70f5c57a4cd596823e42668c5eb133d33362e295db2b4a1d6c3a889ac998b04e40884cc385a20df2660c3d31ed932fe37b84de995717a4a0b41bf8f2a06fc2644ca992b62eb42b04945928a0f9c1f6918a86b71c9c1ad4ca7a2220f8c8924ca58f72140264cd25325f2275a64bcc8b06f9324e4e786589273027c49c4c8f8f661a7a645c2e706b6056c0ac89289913195c3278ae4990312fc9f34c6d934a4baa631c40510310b4e21082d31d8921f63c0887c98c306cc1e54c5f80aa08a262eccf11d891ade37486b6821f16dc0874c5995ca1e6a002d5a5000a57a2629c4cd261128be2e18a2e986f30dc7f084ab1fc930de25484ad200d30a625489b8980b26e42568c56975b189c39385ac8de7158437985ac955f314c5578c8e975711e427d495d92ba148c2928ac29557075452741e99556115c55e41078e4a041a0c2c1850aea07a25bfd3611acd2dc6644842896a712b425591949683128c252849f233d2cee2f683c8965b44a41ee911a96230dc4583c8d901bd2b9637a86f10b592b8e276943e947728ec06f408381060a8a56fc62b0b592b461a6808716652b369e99220958f1d443ad879a947328e41ec83e322912b1608b876a955f0cbc58d4aada22e0f8c89546738ce624644d5828089831e5c99e405b80b6130254fc1b10382038a338c0e303824382169c20919e24f9caf6805d097e1bdc495867100f60b4c4944a3b8842106c0d48a3a953b4b7c538c819147529ae1cd839d035e4eca395c3590e5625fa528c0d31df101f603e80ac948f047c0db81af126a063a522c5d10f0d24be08f87b3125e1a7a521c27712ff047c104897e947f028426f4a3da50a114454f4193836e06bc0c94a3babda3b124c6c1af02a1016603f805927e1250e03f863525be250c207430393421afc181405980fe26340bf8059119d28e68a983d3229528de3a989a0946b078c07049918d322642518cb230c1528be2548d829323047c30385c50d3626442d64a2d81ee00a2514d29d0641289e4de85cb2ae9289639c873f2119288e47f8764849b388ca3942138426093250fca150641287685f8fb321763b94a8681671427284c4054a19811a00a250bc60712b5282622e8a08942b1e0c3c986a2942700d43f387df2a052846a5e81fc90b331b45888858941f32041938c5e941b0c842f3860a9413114462e4a078e7e1cf48f7421384261154602424d849a2a22502c09d0d45280e04e82a71a42236a500c5c129b527fe2de87dc93f30ef42c189f893fb17041de49fba52222824bec5bd0b823e5a1dec0d7006e0ef44be49f981ae01d4a84897d806e342a0a4c61d029118c6334897c8a2b18c420741bb8a2a06ea40dc61f103525ee1c88c588a3b1c9428e47e381de059c01a897b0fc604522afc0750abd27dea588c2c93eb056c4f9c159005127c6538845508be2eb2441c02d1105130626093d493df4384a4d49eda47e106c62249eb88ba217a4f4d54924ae44ba4f2cd4d1bf912d616883690969278e58f862b0851278613a815b27360a924edc5cf0031276627082a880ab016402a81c493af1ab418849d5858212024e9c4ad1eae1254253915f11ce45924dcc9b913a63e1c2538f6093a7123c2488f66937326e47c8436d8e460db43b449d189da4dfa0d3c71906c6069a4a6c5bd03fd06ce0d9894c8bdb06cc2f649cf8366325a4e6c1b3195127260d98ca4937706cc65349b783662c1a4dac1b3168126ce0d99240936306ccaf249ad836656fa4d3c1b3239926960d995e6934306ccaef499f836648224cec1b3298526660d98d348d7f06cc35f48cf8366233a4c8c1b3277526360d99242931306cc977498583664942079c1b301e51e6e0d9879a838b06cc0e24983836625341e449818d1625ca4b8c1b303ea1d243a9864f25de16b22b1d29124fd157e99b8037293d06ce2af81b31ae2158c4b841b387e20f6c1f681b30ac639424bfcb210b5925f632686a292f748b44448d2a92f3494c43080e501da1abca7f85bf24a633f4432832f29a925de1848a98845f17ac117497192e239523bcc7790d2125d605488da92e7092c59f497187b60f6473a496f8bfa18045a9496d8666318a4b5c0111c51247648e8c9892c714bc2918c2892bb2aec2978ace89cb1394572450783a60c3c54b820d0a0d15061b0952c896b12d454e831f0f0215024adc64d0ca616b248ec45908b633122f2c5e50b9238e41e4431181de125c237406986222474119806892af1c84aad4951a99248b4914494f8b8a19624a6c05b25512526045863504fd03260648028928f07649ae45a18d861dbcaf645998b4216643084945a3320f8c8f04943a8c2106455645ed8bda570200cc019191524fe00c94088e4b0064392493d803235ca06ec01901b924e600c929a926f00649e441178032045a49ac0191c0124ce00c93849263006456f492f803233ca496c0191b8524ae00c8da69253006491144df8032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a24a0c20d13111a4e3d0869292670e146824923865e32f2269c4d32b99244e093928e8c5b13b43164911aa3a537a47cce4b12450ade0768fa884730adc11c4337866e2aa2449cde72af11ade24d86b68e4b1c945a08a948e4b46548cd84ab1ec50cb64b68c4f065a321235bc4a119a9199e2d189e28b33310c8c24561863e392c46445079a1a07d418d4479892630a48c9443d84963f121e1c79f14a90ee67258932872756242d64325934a131a191cb0f155d0b865d98ba117490b761218248847f092411f8db685a7342c9e0927e846f092411b823d1aad089611282488557047c4924247aabe091a148c2d706a5096616c8354845b231c263422b98ae301498589b883b719443d9891111fe1582052c259286a02940ed894126265454115821b197108ae0ed9515262608344a09435014a28ac641822b0bee4c446fb859905ba224c48985068457076c989866f14761a820edd435045637dc0ed946d03ca1ee49c984fd26e6287c3928a2b1be608b45788bff16ba2fcc4f38bd4845b076c3dc8df7286a4e4c115946d09fa07949b98a1f0e4a28ac6f985f71bfe08b40e982ab052223e406f885d166e02741cc42ab97c22d646a78bd8845b2bfc5768adb0d6e2bd20edcdf7045650d41168a2b13520b4c06f80a915ba0b840ed8bfd17822fc45fa8c910645076e6ff82ab03b50b86170957283b713fc0ed90b885c357b42f482c107890aae22882ab066a3022169d2bf1b5e378c2f4929d01be029c4f687831c960c84361860905c216b2116cdf7286a02941e1942319062b742cc822d17f22ff45ff8bc117e22d741928c910172199c2999125072610f41dc8d8c845b50d46fb822b0786508c56e85f708f20b4c6588325185e08b45b38a9711fa2f6c429898b097e21145f48a29858e517223cc4ff0e8644941ec911c878737dc62283c309fe28a489243c3a57e0f0c11580a5286a4d8c64186090bd2378c6d7929d01be051c05385ad127a00a423c8501098d28a627f80df07c61054888472587161ee40f282c10dee12fc67681f50bd64cbc6fe86c50c121c94485879a943f4de497349a995f230b419a8bf887272fe45ea899517f908ae51481f50d4208ac1c9822312b64a74a8743939bee28a4a1a80a5170e2b845cb8b9513520cd45c88a1f05a71404892422b8d4228a4115826905a6037a115c6a1045628ea0edc1db07260cd45e78c2d18120c8c60f4a2984ce31aca1a80a5170e2b845cb8b9503a60cd4605809d2b9e2e445148b832a9e2e2a605d435014a2e1c19a8b0da0e62a6e1f7907a944f0b544854a1fa86a02945c3845129622e249b18b4c93df1ecc106824903ea34e2379c6f30f3526f610682491efa01524d4d47103ca25043dc932f0bd63872449ccad17f916662cc8af88cd730d41b08bec8bdf383c57844c586c613122cccaf115fe52c456d450797aa224c5f0432588a22fc460594b116bd0b765fc8c2d17b608b428342ab95e6114457c41a5834a3eac11f8f9a846b1ecc3b5422d9c0a2fe20d2c24b034908966db82351ab5083e02a822c814b083c1c580a50cd6027411281e501be36944f742259bee029404e82331b7e0c9411285ef29350896107929d014a1e4c19040a5841e08cc1558a2701be4a7405080a7166e37dcaf58599014a28544d493392626089474a802905ba0c7a4d4c2ab0466037c59b8df7064a26a43618501079d26a6155823301be2cdc1078a27253a37dc50f80a5846617140524325846645842e480a5a5fe1404192409f813e029401443259352405a155c6a101be10847628233137a037c350841b0b410a0e6fd8af0841f50d41199351041e096632a8282841f08cc1c79423041e51b44a087b9099a2c344de85f704b20aaca7d8bcf16ae2ef40e68a9a84b308cc107832512821ee458689bd0466037c94f9526841f508c192820f0bc6389469e93130a02096269ec2ab071e08cc69e4e258bc60c94711c50120ed34f6a7d8bcf1a7a2d5a107d4231c0a083a70ec6a10d4a027420e9104937b08cc4de86a084b308cc10292ff04b126f67d185d113790c96198832515d9083e57c8c2d17b60c3c106820f26262f2a5b7c35f16dd385e11c8c2c83b7076c57c4df39be630524e8c1c913a1383e57f836115dd38167fa8c2e9c03046408d80289bff1eac3d28c349bf72bfc1b28ada83b7076c3d88af715d60c8c5794df7899a51b42f14df397fa2bf45b5893b186937c61ec8fd89bd73f2412991369bcf379c5fe833115f9379e19995229bc7100c6224989849226226ecc5ed18c12ed62948c228fc7124c3f14b4f976a2d3a046c1b5011a2322396c2d1090d1b7e2e686de8a3f1cb428f4dd3a27a094c7e54dbd9b7a434a079c0f302392d56298852f16a93736944944a9b8f0f347624dc38dee04cc725950f0b5937064d086de9b7f50e48824dbd87ba429a6d7c405188936a64d894170b59369e1ef92688a3f4bac28f406d806201b2465c8cb07de0f8c88a4da5883e51c26c6d57309fd360e2c8859d0dbd35a66b48fe707b63fc26bbc4f31c1d35ce71c92e69ae30f641f691c09ad30fb47f446338c661e6a58cc3e72101261e58c898698a735d462995ed130d1be612d90008bcf179c37c4d39844634e26b0c3e31f593536af6949a9a9342fc1ec90aa9a83420c84483e1210134e6325865111fe316269acf33212e) (ReplayFast.packedGroup 6 0x3326acf84932b51330e37984fc997b06044b5416f8f5a05ba64ac4b709012ec698195ed04b256ac1504b51a58a3ecc12990bc969f13841524a75992a0fc41f683e72311278e22f845d14e919ee4f187a30f5a3382064c67b0f35031606280c88a3f52042c241758f0a05d21eac78307a9144655d84c68a1f143c28f8dd90a2226ca0c0c18102f6071233dc9410cf5298e5508ac306ca298a587d1dd23c6129c8c24aaf91fe1da253bc1651e2d293e3868b0e913f1e049ed43b1949e227c53b43af875e0ec253bcfdd1fc9293e8038ffb1fc10ebe1d78a4f094e29da527c3af155e466a36ccb4f176112263c18a4e876333241d8919f091247e211bc11f046e0d4c48c86d8949f1e2c3c986f2913f129c2478ffc88fb11f444f8a4e95771e2c3c987950de529de248918e93cb2794a47432d849e096c80242e1865a0b8228fc1b7038237620afc15f077e0b5c28f4a518a6a2d42524c0d914a1289e3d98a768af31914948894c877300547ea439387c637c214bc39304ce15e452483b9014a01a43298cdf121a32f451382969297252c4864a7994c62aec2968ac294930e4c46545798d420e4e2bc83931986181c1dc83a10b8a0294034864d12b628ac16a8c908af30ee41c983a1014a4e4c32a857919622a345408a4b151e297c6a78a848af3330c303839312b60ee49c9825f0d321ee4052842314f215f42bc81ad036226c427e4297921a0e2c3dc80a500d219543268cbd180a2b9435f82d10e5e0c8429e829686670ccc5244ac583ae2a5a53bc0a500d22b121c9cd050c0e182453b8cdf07721ee41c98a2a9a0b29dc66f8601121a0b0427e4393814a01a43188a15072529de1dc87b90d46027453b4cff822e4a4a4e6c4b91399337e1d083b88e6f2bfc39b8bfe801b00348a3873d227d2e36846908b0e72421a537c61d12e50ee61dc826719850ee666f8a6f077213fc1608a2a877329bc66186072946337c2f180a5195628ac5c68699079e0ee49244b8d971a28aa537ca6f0d32330c12f8b2306d6181c66f85e3014a0b9c0cf8cff0a020f3c53c924899ff2a34525832f14f929e64568b3900f60f22537c5011986097c59182f30f76337c2f182e705ea281469a4a5d94de29cc52e8a7899fb02940348cfd121533a65258a8d1512265453e4633a95a18cc74a4cdf8bc614046534a77a0da0f8c83947438c3e350a1dcc2c100d229dc1e5807b00221d0c1dc4cd5949a117c1914cbd814a01a4486864d192102360de808c99572a04546833514953106a758af4927b072c52b4325995616b449e8324949f269423e4337934220da199c33306620cda199ca4f066629625e1c2fd29c20c125c6c2c1142a0f3c19085e92b8d27ee2de89fb04011d0e1e5874300ae310237cc61d167d1b4ead087428c031be41d08cc30c2618048b08dcd172a2e4c2fe86d29703011cac646d3972a224c57084f5226d180637c83a11126499c3008ae109ea2e52300c6f90742224c369433b8c0230c209dc13b1e8d066e19d819b04012a5696881411979252eaf68a768fe33a045c246f98bc6335437c88932b022a5237cc5e31986335437c8b9115c22e4c5ca85550f5a32dc2fe8871226e22cc7038c21096a50c49378b85172e2e044a5866317862e3237cc5e319aa1be43f89161184249bc66f49e1a73e278266fc6c325a933563098cc3814a308265ed07702723cca65bcb91196711745c941a59f66093c8394129825209540d24cb1a5a63bcc8394caf933a16b2656cae5064129de16083c5195e17c419047f194ee1fc264ad31507de0f8c8cb4a7784b6090c81646f99bd6093c37c4a49949229dc19a8a6e99232b9418e4c8586d249bca454ab780260eda369c6d31b991b660db82a88da707ec55b45858db216143694b0f83a64daa55bc3f107ce3f348b09114952b30845ca80a51fc6184c89b49f3817e3e7a493c927088d26e61aa835704ea27ca35bc6b70e49116e2d18a94851f0a3c587423b847607fa22bc9b908ae2b5422d8cb288af115c2318ab6922b06d448a4c8398561144603447988f241ea62cc41f0af92b660528c95068505f60c1817d038926e656c8cdf08b232da23cc68520f908ae11589b9095611e262bc7231339313e41482be988b3cb42478f30968f030451a4b29813a4d541a14b27964e2ca42288b4688ff143423f4c299912307e04e89ba966f2cdc5424c0ba6b636a2602c38b18b1286649b8a189767455c78481651ef12e966918db512f312b44bc46678b36164c3334ba18822432a1efd06d07be41ca5b8d07d20e61a1483d4b53860a330c1804b419e5e12ac8604b379822118c6094b0f96e210ba56eccff085d2b1e0db82a4955f123c8fa4aa9ab8a2aa484b84a721952aa6250849d21312a562ca865894ab2564a2a907b0dfa41fa51dc9270899287e48c82a692df25bc5b44a17a0ea3b6c83890790fc63ca21dccae507710ca682883291e0d27b664489db8f2e2b1a48ac1ad031d016648a805892e31dc44ed496d8cae25c2491c79f124500663b8801889a7074c26949138392244a49fc4a516a5130605284c0925725b450b49058b7a2c02265c7ab09951c9ea3a893e85bb1bdc49542598ee2241211fc2dd047d08de3938258844b08dc11249e38f4e33a24f0c1cf2579262606189e086db1edc1b644e58f5213924adc95b12db029403447718ee2)) (q (ReplayFast.packedGroup 6 0xa545b48461095d0a563da8145184d01de149829516ba1eac0e983350732215c47984f5028a1b3c03b8fd70bee573c5b4429594122d7c0a2945b03322da42308a5f0182112c20c8a3485270a4c0d184f5014a2da42fe866316ae0a549378b5c852b0cd4527429380ce297c0528b690bfa57641494145828a2da40528aaf14bd051656d81450347019c52f414596d617f40a2809d0cb62b6c0d1829396ba074c19a8294828b2dac04e87990f0a196c4b48965002e23945048b6716be19b433c8b6916ae11843d385fd070a297c0f2904126864e2427e853d099a2d842908b6d16ca1b3c38b84cf0d261b9437486e30c7618f45ac87ff026621dc76181450e1623dc47888512532142c6c283fb016e0a4a385cb6b11ca2d9c3c28a0916be19b45b4846114be2d849c48b6d0d9e410426685fd15b61c2c19a8a50941311542298a0894a354bc5ae48e59cda117c4724a0996d223960528a5e913313cc0ea8d550285211e30f82729063211c9d146918d220acca7e48138b82170c88c46d1814a2fec348c0a51131154e0528b270d220c9c50480a5164e0c9c5558c6888a311442a945f986122042194c3291fe117868718af880a7178402988128b1f16e4418883301ca49c42c788e50c7e17e436846d994a21b62650c09d169e4ee262bc25d052d016614c805893cb16b462b8e9493ab27544f245999942166273ac4f525d12abe0338ada936f1ed42a48657155d036e33280db017e26da739d545213935be3d48d6e9ce31174957419587d242720c0c1dd032a046408d81809adf1eb4618404d97f2013461549a393460acc4e14c4f88a62fc2409cd6f050e313c409477b8ef65572736c45d16d1399e210841f0ed9399621090229cc701fc9eb4da9ab4a1e1c6d44daf8eb61d446d74e5f87de0f648e44e5ba3da0f748db4e5787ba3c0a72ac3dd2145394e01082d71665385e70b8bfc961f0fc45874e51aa262fea727c4cd282e134271cce3916b9392e0528b26944b1cf451290dc9c8b435439d90d69c7f52d45ff47c3814a1f0a71ec2b316ae0d7c5df42198bbe0862155c54f032906060c582ab030138ee3c19040879717b41e54ba59b6e2e946ed4b29814a2ca2551caa3097d3346668826886770cec83d4e39a4aa2da26e9cdd30a6214bc5b64e379f7e304a719d4ab291a0bf2673cce7234926be20d89af103138be87f9109092a43f2714c1f500ba00a26e9cc2f0a6a2d9a6d4c11f1b51354e6a98e10865b0cb46e94be597e22d7c1af8be49c4f0f4c7b44e2594ea52141e74b199632421270ece1f1162382262dc31b063e17cc997433baa3e3f8c19d4b1ba27a3d340b38ef6961f0f6c8544aab88a6316a386c5fd0e1919fea1d8b0e851319fc14447298e522aaa552c729163607445524e0f972e14cc5c8493d839224f26bbca7d151a1ba46bb8a4a96371ca45558b1a9aef2a246bb8a8c97932d9c617836317d10ac65fb82b117912df604e8b7d11b5381e10d9404983f307c5464daf8c9e1bca61bc09d11b60e343cd4c1fa6f630c25ddcc371e392aae0ec8aaa96ab0a9c0638b54974729f45468a4b24422a22115cba3183e08aa5aac9b90105258653f8a8915022a3c4b08a8c962f2f445ab8bbf098a2f2a16ac2d512b5279e5428a5f14fa2a3c54689e7149527f62e68dc0887b449421e90768fab1f5458b47e39dca42b479787e3217510f677a8fc9224627f489d40c9939e03220d2c1a504aa10f2528cb5514a22eea6adc941046129962948a6499cb523c111944697330ac45cc4cdf99be313606c8d5a9433065c90881191431308e8d883dd23c919ce0fb8672941f31345074a2d9b5e477a1c9c39328ed1ade26686b6847716dc11d4a1f8ee2287a269c33509a5054e05181528cf7159433d429d8c5e0a720fcc1f914592b7e0fb8ade938701a405289c28e671e7c3994a438eae3392339c67322d11cae521872a8cbf0b644dc465d8cba197c4604b0f985e308c2968b66957f1dbc558491d961e16620f4cabf123a07a2375cbff0dd630ca626c335189931ee1ce8c7b073538168418ee502d642ea6ffc39d07361e14a344ae597a22a3c15a8c32811b2b94046491d88c624726fdcaf5065e2f62508c037142137dead2845b00312ece49b819488ef11dc85b43ab87562eca6f9d20f22310236046831e9be3027404188da97e718ac791939689d32a146008bf3182655442744deb813a0a8c46d4de7951230ac15e8bf8853b0a747cf4de384360b025e3c59d0de22f1a120c24121052aee3c18aba9bb34c942c24dbfa83244b46d7c7010e0647b26d4cbad06b1212e572892c8ceb0054024884a88932064224867507952d065a090ba8fc71f8c85b4da5a1821cf485d4d8d87de42d2685cd0b006a00ec76b4d0b9e3e00dc76743ab9a160eaa6adc0d51dd52b2e8618f350932435a4aec95d15950d6e86090bb092242da150c259054206dc1ad4c63a126310c7d945998b323fc2062c029018a318a6a7c7b5268534f62c88cf09a730f9c1ed908e9a6b129c62144d98f3e13622c8d3030b212ec697980c701960f1a171c25905c62b522c8cbb12bda1644ab44d0d835e15f2685c16902d63b3a682c7490ea626b2463c11b118e0602670c16702d63d525aacb550db12b5627082a095972b2c55e4571839e15c2565cad50a522b2a66fd0bb01a63c22384c7a90e11) (q (ReplayFast.packedGroup 6 0x566450292930f76325a267d0eb18ae133a26cc04322c24a8426790ea86a70abc17f804321e2028c1ba80e121ca41a450a80d90ac22932157c04303e637b4157817902fe0464051802900aa52ac14b42af85e62c8c17993f5207601dc9f8806f008601f41a983b9055e328483442af81c243ec17990e709b2107c73390f50e7e0abc1af8bfe89b3038487d90e70c3e19f48758c570b76190c466922b108e0d8c1af892f17fd133e1f490f888f7439c87290690f8e368a070c0e11de211ec21090ea88f70f8c87840e1a0d249f407090e508f6439c1c880d3095f2a0466c942d161253a223dd27d21ca11de45280d329410386872847701c201bc23d9069014a19f411990e5005a034c04b87db104e0b141c890e72942229223dc5d10f0e11ec452837b0ec601dc0b390f488f703842e8878721ca11dc010820705fe11ec2a7811c88f7439c2e8878721ca11dc315808f03e643d40b5807724260de44258a2a81c3023c2e8941f166611ec3c3943d1a760dc403b81ab036e439c0b590f5082e152487880e1157d11ee599941f21ca11dc103862b0ba207cc052906902a2087c10d821d0b5a2eb4069865f06d2293223bd58d1702004c17f8b3306d2224a225c3e321d51036143903a8797491c00142af8c721cfc3b68bee841f2b649dc40838de60f2a002c09d041e0abc7268083054a00140d781bd0c1a10341cd8dcd24be1e0cab2440d841e393431c840d170a2c241d0847700ed020e315894f148a083c72682af013a112c0418fa30819112e22d95a515be173c315894f148a083c72682af013a0a646e6840d1539083e04e80df08361084107862b2842253c05f8a7118a1083e06f9333153e3df4ad28b29041e04a4225420f813a2ca49aa81e3041d11de5cb8b910f460eb470781cf1212023c06b8a69014a2d1c5d7440d99ba103423b82af096a001223bc0df08972b8404e8b930c7202a420d8421084601dc0d4945b1c1e07245c48b91175e22e41f49186881b10340f1926f0c5650848d9440d972618e453482af081a50145c4866106d24ae45c881d9204e2e52206c369041a29a45c992b91722118c5708b950c02488427f898b17050eb638c836319390cc62e38331106d0e6603a94cf27824eb21bfc5010bc63f247a59111145e44d21a8c6850df10cc63aa874b134232ba043ce95010e0642171c03729965372150c5c12972080214ad49127822c02149c3ad00ed09d65e182fd05ae0d44483425984d218020e1c03d0b7e070a11bc75d13f908ae3d985c70e92192c34c8a37195d045e2e3879b022e37020d1c4f113d505460a880830cde17440d1877112321b6c3c68785046e1da42a7841d0cee26dc04e8793280a05141c6822b008e0bb4a1b422b8e621b6c17f86c5045607a411cd093218211dc77242378ba2054404181a3013a051411b823922c108de17985d10ee20b9c3b1837712321b6c11b85d10ee21894648890d04734f641334237a0f23ca476d906d20b623bc83f41518ba20544025823705ce0dc414b8a45054108de0a8820700960a5c5358e4d028a011c2e88601046e0eb40cb8b25121a184c4b7907a846f1dc41c6823705b2246412c862b0f0e26ec2a4848909f508de11b82ff0eba1e1a0a8c5d10ee20e3417181510f0a1e3448c81a3053a1b6c16c83710ed234ec4dc81b5197a0bfa0a8c5d105c609d4ac69405028a0e3439382a702b2394c0de8d3b148a0544179836f020208e44ad847b134a1ee4a558a6084731c9c2e882e31ca60564ac68d3b148a181c13341518ba20b8c315872702b234ec522899104cd05162e887712666010c0a8814511b218ac03f872306e20a2c6ce88ad084619cc11c428b843a087c32f85ac82a3010c99985d10ee2068ca268151014a1084456842327ba08e412e821d043e24dc014895b02320b6c4d588d9054a06f40808bab14e908e60418727054e0dbc4c641518ba2068ca26804326661dc432c83472b4a37dc22d8787084218a4643876f084602bc0db81af09c2031c12c88ad0a3a0544645825d04362c241ae8239220a053e1bf828b18662a2c57d8c0717d62f7461287a503ae04942ad8327029e159a145c37f057a292c5418a7d150e293453f812503a6156c0a78c9a847344145788bff17c62fc45fd8a8117ee2f540e887190cc2053c5538a2b0d2a13620d1c66f26790516490842108464ccc2e88771028a027448c86db02ea0dec456953b04ba44120a2c043289a0a945a788ad035e0dec0a840fd841a501203bcadb034601dc5b380fd16da075411c87c716d60d741b48b5b0e32051211cc07716ce03f45b687a305262da422e8871117e21742788398828b4d745b040fd80ee2d9c5b084e70896297c257942d16ba217c45f885d028a2d3407e8b691bc22daa0a2c331047103f65b5844b095e01dc5b38b6109ce50b45ae885f117e217445b88f30f62297c0a28967066a03f41458b6316ae0e34206864b0ca2076c244821f052910363d9840c895f01dc4728b6688972d8403b8b6711ca50c403b8b67014a2da43d68871117e2174273839996d62d745b4807716ce17f41cc912e877722741dd407780ee2daa1cccb690f4e05141cc407780ee13d40a2829316d21e9c2fe83a107332d7471c82bd0572297c5a68c51041a086c5498b58852b266491d4293814a068a03bc293052a2db403b8b60852b) (ReplayFast.packedGroup 6 0x21c2c58e490a9a14022c5d5f10b15021e08c817f02f2002c0208935010e233c56a458b98ae4b7424388db0b1616d65c68a251c89162e2c59081211a421c2538c168b1717bc0338a8e88af2c24176804100d204640518029001605e40bf8055025e0bcc11f848703120be41339333041e2434af8845720d504be097831a88af099c1239518848b09146f99140848b09148988495222509169078491221d08fe034817f001605e408c82ed05e60104043811d814600a2043c055178a228c393400b8c4a023c22b8087048a2a7c005841905e652b42c3877d0b6a0e341c3842311b636ec6ed8db51b2a375c6e285bf067e1cec40d4087810e07ec11f408783f6089404784570b0e1df42c5880b10ce200c07281870b6a010441782490f8a04746a980e70bf2021c4bb8e988bf300fc12484950bf23792138cddb092a373a11fc457011e1992005c08f08ae1df42da823f0cbe09140058ddb1a6a3742005c08f08ae197c122877d0b6a01043398187001609c4253848f0f8a3a62138c08f08ae197c122823f18861df2005d4ad0492115c3be85ab100648ac01f823f011e161c2da8eb31bd236ac143882d1cd2106c757861f1c0609c4184800b102119ce22b808f0cbe19962da858705f9197e32f94ad011e115c2c385b504921e441c48789071a0bcc3b486651b6e38446f78d991bba1cf4143833f187d1996a56824907120e2c3328ddb1b6a36546dd8309067e1cf46254665a95a09241c583870cca0c246d882871b66366c39e897a8ccb377c4588d968cbf52b46d58dd105e6380c4588e1a88af2a7c3328625071a0e1c32f82ad0b6a10546ed83b30f221e640e087891cca107ca828dcb1032374439c84568ccb1e240d88c588cbf09241068d8104cd18963cc87890d4a1836124820d1b020a5a2dac2f90ace0e2c1c3890d0ace0924106838d070e083c6db45678492083412f400d801a44248818739220d142e4b18bb5185d13c6275893a89b305a4254803d807a16d2267c5cd0456341224fd3050b8e1ae448544898f724cc223dd4ab04d1112e71e9552887b10447ff4437839207345784037806e527ca8643298d5a38c2192c47b0c0208cc225869b0d320ca4afe857f0c92108c0d68427064a105c49589a113621344515843c864b0ca434d8649035a57f4300860708961a642e280a500d2193420b83250da5109e20e8c568653180419483afa956315a194c49f0c02112c34d86990b8a0294034892b0c9a26941948489086e130a194c6990d36112c300892b1342269424f847b0c0e1b4c6638329083a029426882131436133a194c49f0c02181c34c86d3198e1a6c225892b1342269423d8233014a109c6ba8329075e133e5428bd9182230343b98c008653108492482130651109e300849f0b8a029403486070c9a109c5d682811d2a12be00995b8884f127c213801300fe56e2213c49f0c021a6434d844b1256268435f80a500d2507c213830100b238d40208b54884f180434c869b089624ac4d086bf084e2314180449f8b8a180422586990d36029403486070c5216b44d289a1082608cc20b83af0bc62a14608845f123911ee300823308961a6c34c85c5014a01a4495864d134a1afc4d0924b1a5e32440d681bd04ba4f9c324925f089a314c692847b08260f3a23dc43d249232aa23bc69b0b8a2674308444b8d3606c432485e3169510de2f486d31a260c920a7c14f13ad10366e685eb02510dd62e983fe86a7097490342af849e331212bc5e9033f171c3054181893e05a4001414f8d5a03bc3f288d52a22044c36a879f027210da070c61325fe0a5a06dc5c10062093c1004087810e43e41f790f0810f43c42258d810602021c06d916121d5036e06d83d321d9036e04380db22c243ac14b83e921f2172cacb40db810e320490c408781b602940438ef101c2439487880d50d4209748348a15140a0c743dd8a4c81b741a40438ded013a053c12e901d033e19945698c5101b60bfc23d8181207635fc48140db810e43946f688a502721f0c57581e306d20a1c06d903a833f021c778814f01a6097407090fb21ca2a2c345847721ca439c1c88a812572067c674414f810e3bc407090fb21f21a1c0a780d31515060e5ee899515f5053e07090fb0d0e060c872408781c243ec8728087014a053c26c825d20d243e4343818395f604e445290e70f8e0e445fd414f829e229480e808721ca41a404e8c5102721f0c5758c850819053e80e8087014a038487d90e521ce053c10490690f8e02741c88c5117f611ec343903b21f2384c2cd860a829f0294021825721c9021e07090fb21ca0abc25784cf1e7e021c12e906921f21a1c09c8afa810f0abc1a984cf05fe0dd40c18087029d060e46d9068829f41a404e82a2810f133c79f90e502720d4c17f818306ea0dec1b7818d06ba12bc10482af0086522c03f80870ce6509483494c5280a1c9c0579415029e2bc2267c353055e038487d82f30312439c87a876d0e7e2c246198a8f17fe0af483444af855e439407090fb0086095e95090f920d2095ca664353937e43941a988a521ce41a41c884af01b243c21a9c10305fe038487d82af137e010c056808121de0e9c81d81ef20d2027403b944d11b60da41bb83a115ca0d4c34590f086a72a2c5f58c2b01b24e82157c0e1055e0bfc1a989bf16721364267841f20d2)))) (q (q (ReplayFast.packedGroup 6 0xa1c5e08bbf17a20d842b641cb84e21fdc00581030efa09241c4838d044a24741438bbf0396161c67d833f19ed072e1c4838d04920a1c5df8387178216ec01c81cb0b5635741b08294923b1df46ab81cb19e91fde138877d036206e43fb8215011e063c03b85ab11d7247469145ab84920e241c68387050e2ddc5e08bbf24560d7c40185ab1ab91fde13887f71a4636ec6db896f1b6a52bc2c382ef1b9e23ac6ed496f9b7609241c4838b067e219e1848bd28fef09c412482870fee3874124828707120e2c1c6838710ce02945e087c312ea1a442258dee8fef09c41c481b103720e341c3818f17822efc03b835f0adb25cc70f42718ada09c43fb896e92e74a1c433496f842a023c9438249041a1e643c4838d070e083c34a88da90cf0924106838d070e083c62b88da847b09241c5838d070e08f41848a9118ae2e7c5cc8a6c8fef1fdc1388665849208343c887890f2a0e341c3820f18ae2a7c61b42718ada348c3fb86650efa0e241c394af05d6373c1388ddb01de16fc929886511aa00f4a8881610e620df2332cd230efa219c6ab952b29a6358c6ed866529e23742433c77d05ea2e922b6c77d07c625bc6e541cb8b8600e4100880b10ce4b3440392710fbe200c9158e7b039615b24b7c00b12d34a1c3c887890f2a0e1c61b8249041a0a5a3fbc38b070e28ac70441cb839649eca6392d70ada2c0429a87a11a2a1fdca374967896e53da4b2c421032d258e77780d5217d24fe06980d91e1924f68a7841f22c9026e30e8075208a4f0404d4939927205a40b38efc927329dc8b14937a0c240d485f88cd218119ee33d8efa925f2b045318ab915424154529467b9e2a1cec789456f8cf615ba495c1cd18712486392893f0d6e12a48fe491d82ca36ea484ced11f1a338403b490787c6389a47bd2df12920efc5bf48cd8e7616e430f8b01119a48ac07286af18c923be53c8a670a562b3a1ddc3bb18f923962d688ff139e1daa467c35f00ed22e6127948880135224004806c916312e427b48a5a4d64cba451c5bb24fd22760838a26804714bc01142918f7248fa0acc15905211ca655285650e5121de0e7893c800b0294002428f95ba0a3a33ac04b0ce921c64e68c6c90a3077449c41bf837e302a423c11f1765209e1978d069037002c695470b8cda33f2369c5e90da5057e56b815e8a130e2c61440fb8a1203eca2846958d4a139e08386a2804707542738022895f2c3ca8b41f78d2a1c2ca4c862b0cae07dc55d87b50e921e6c2a486db123212ba34ac4fd0d291ffe72f8e5a8fb73fac1f783dd1fcd1dce1f783d9223d1c2e3da85490ee61c2c3b444af8c56508413f8949095d1dce2a487230ddd1cbe4868a168e170dc4377c8d925be12bc599469598ee18ac4a787870b9e29d2002c0050d2a18ac377860113e6038c0d5870b0f0e367410f8adf16422c1a385c00516221e1a002c6ef0c56173c2e88657000a2442377c501254e1a52002c94f04d2001235fc4bb17611a6e46c958e8d3356b41344695a842037a349c2670c0119e63db8ce28ce755ac95c432390b2117419146258cae23fc37943f387e6320a228c4511c5a1892228c0a508a118960528c2a8acf035485e442780ee374c60b853318210d4e1808cb5291d035e06b8f7e8417172c1a940d781ae0f8c7b340d79efe109c2e480d70c1617a41ec8f6e81af189479d820b1da6034c01680d71f2e19f4a558f25049625f4aab880b100e1f7c41482c3050a25cc73d80970c2e3c9c037827e8417082c2b394ab1e49082e2b38f250ce6172c0218c57041519ce06b86a08acf3cec12580d712fa00c4100880724e23e5c33e856724fe3dca2b3c567082a3d9a06bcf3b01ae09547a840d781ae3b4c21086258ace3d9a06bc0d7084f109c7ca40d7814a041c79d8f7f01ae29a22b3c3e31efd109e1f78f7e8527395c78542378f121e6435241db832e0a4a083c1db084e159c34c869b0c4a24ac08386990d36076c11b842705f9041e0528069064a1a6c34c860703b60c0c2d182370b8a062c3b1867309ee041c2a8467383b61d8c181832503161a6434d86070b8a02940348678820f1bbc08346659a46125c6e743038caa076c213841d0cca4e4c339869912561a6c9c981db0caa193421383250c0e17140528069060619e60cc837d175a330a339c38707121df410a837d00ee0f8c69b81651c290eae1d5807683b7076c332c5010649197e0db81af0321076e30385c50d321a6c19280a500d215f40d884fd03b627f4332865f0c5216b435f841318ae0bf232fd3dd0d3615f40d681af03620c9427e86070d32029440c865f167224ac1e489b08cbf1a6434d857d035e206405280690b8a06ac303851d035a06c419284fd03b6197c2e28627175a1cbc4d88ceb2b71199634d857d0362181ca2d93dd0d321a6c0528069064a13f40ed85c519520df232fc64d0de5189635f892a8bf30dac51545ef93164f9c18e458ba33a0f4c8e24457a6420c7211fd2e7079d021e043811d9afe4fc2043c2f3047e021c0c482f908ae57c408e94ab0b162aa42da8c168b174b7414b88da88af051422b411d808205e408c817f00d2002c08e445788ae0104999811902fe05e4034800b04ce047602a811c88af0bcc96e817905da121c9998421010e09741928df11221021e0bc818905da0bcc17c806908ae1a3c12e8d8118ae) (ReplayFast.packedGroup 6 0x19de33b82a48c4b019c57845d78bae17249c486248f132b2c24984ab219118961348c20826b14ac8434027826a04e4013400b801618923bfc00b11c903ce00580f2899f002c26740838016020a198c00b066108ae005822a88ef002c23b41178016045a3bec00b1b5d1dee00589e48193002c064447d801611f23b9c00b19a11d9e00589ec8de7002c463450f8016143a368c00b19791b060058870866f002c19b46bd801631b234fc00b19251a46005885082fb002c0be46658016276a311c00b0de518360058a428bdb002c63045dd801633322d5c00b1675161e0058c5e80ab002c02a45838016260a0d9c00b036515b600585ec8abb002c4e444a3801626d2250c00b1365121e00589ac88a3002c4d3444b801626821fec00b133d0fee005899c87c3002c3cd41c5801607121c6c77316590e2e00587b30e4226721c4ca3d08be4a121c3c15505950d2e5a18836867f0b1c3648e6a860714cc0e7939d25022dea0b6c4a902d90ab657e85fd15f50aae033953115f509ce4f18a7308c22ee2138d5e3143d096e005896c849301dc1248b1884ab01dc124cb6f1c7d091e0a0930e84870724827423f999e17f422e877a847b4cfc26582c70d920bfa11bc335235d0896af6820b1d89085625084a301ad05be0b78255048d05be123825b04864062000c84d109e48ac40481ff03fa160c000827282db129c06b40d18efe2a2a05ec103108a28a418040bb8cda1b4c66340af9dca3cbc85d85c1017621a4a6b9093015e018485f40af8e7202ba030d4ab1f663cbc36484210f1e107477284130022004c00a90bb168242b43f1816700ea02ec43c80610b1a1aa41fe85030905018647683a70b821b2401d81eb0dae369484180bd0c2e188c81a8281067a0d2c83080ed1a62390c0308b02817b002c43c83a710020fec1fe85db0862140c1e48483042a1b0435e8985176d02ee0b387e90fc2203404a800300ca2802057c5c10d924cdc9b388090b1a187446a86d7215a10445a040538d5a12640778cf8802f52ac0f98043124a005c0db81bd05ce04041ae80bd0182023c057929f04ba0c6c05d838f286254bc58483a1190a0da43ce807700a6034459e8e4b028217840b6814b084e00aa068c0d120e5014e119825d019a1144068910d203e40f41f38053224a521c88d40d180ee02942f081cf02da052c0688afb15fe14cc9a240d180ee050421380d082db2bbc5e9832f17d902ee05780bd018208fc0de82e7015e4a7c12e831b03e6010c4928017036e04041ae80bd018202fca4380bb025728ac8e740bba9361f0c05d86d10d22313a05dd49b0f8613342fb80a5155a1a2c5fd8bdd03a62a5c61840af815e02ec133860108762b644869554817702bc05f8c5c815f0b9c0f98043124a02f406080bf037a06bc0958c5b044612fc6e3401785e607cc0218925023206bc1cd82f901f203dc08180bf017606dc052808f1206121c00b80af126e0294aa9807708962f8c71f814b0eda4e24290816f009902be841915522ba38dc24a84912296107c8ab4017835e0e6c0f98043124a046403b8437017e06dc07b848705f203e408180c1015e02940478017044a05b43e18e37046e08f43458bcd17d60e140a58026847b45ac8af89d3092224f211bc125024e08dc3458135220d08de60e84bf17b905b60d780c1073607cc0218925023202fc0db80f7090e089400b8077086e040c05780a5011e41ac6dc8237029605b43f987f50f9a215409a8afb26ae2bc211bc1af01820e6c0f98043124a046405f81b701ee121c11281bd014a2fac5778be324160c9c94f825d06362f4a112c0a517ca114caa94215a17a1774851420f84ba4a7a0e0d47f0b2a4bb20dcc0910f8106c650787d51655063e1d287ce8017063c0e081b1071a0e1c107800b01c60ab2005c249041a06e40058260841f08dc0dcc20f014a063c3c481b91409083e005818f049208340e081b1071a0e1c071825f0559002ea55820f0efa002c1f08dca841f002c2fb87910f121e541c3820f046e30da107c0a512d252b40058249071a2dd46cc82871bea1a345e641cb8dd21c220dcc249041a0e341c3820f020e236a005c79107121e643c48795071a0e1c00581b9039636b4a5693970d3e4a1c61b41cb953e0e34124820d070e083c3cc878909ce236a0dcc00b04e21df4124838907160e346dd8d951b1637149cb94ad04fa09ec6eb8cf50b4600841728db503720c246db41b987120e2c1c38bd317aa0d7c1b083988017002c0c7cb751b6d002e005827104920e240d881b9071a0e1c143818f177e2f041af836100ee15745e8418f831e09c43328e1e831f002c0e58271049208341c481b103720e341c38215011e063c03b88eb050e083c5df8bc106be387c71092870606236a005c2710efa0e241c3800b047a08941558dd51b76355c67a860d0b8609bc73d807310161f7c9d681612aa611846e542ab801609241c481b103720e341c38287177e2f0419f835f06c201dc1558bd0867f002c1c683871c3e4a1c30688da847b002c13882ed067e15b470f8ddf250e08f46f7456d849209c419f828700161e441c48789071a0e1c17c8bbf0ada2f043b4854f119d0cfe176824907120e2c6dd8db5067e219c6db41cb84e21e443c486390fee002c0e582f905da1d9c2b68dbb1bb623346da456d84e209241c4838d070e)) (q (ReplayFast.packedGroup 6 0x94e14f82950e6a0e6429f807904a6167c04c86b9076612dca68842887330f4404c429580f2094c2cf85a901320a7c2d385bb0d7200e42e394b30e621d2c3aa876107f6047c2cb85ad02ca0a541cc860f0c6a169214fc29f0e6a01e42e682530b3e04d4a59429f87d20262129c5a90132125c236888d111e21cc4548865259a169c2ab855507f2169420b96030e0d02662d480790e8252342e98099100a1cd4a5583b7053e180c00a83dd0a0a094c29f89670b3e11ac383841d0822138c2d3446b8926059c2ab855508d614e42d288af08262034a8685a6853f0fc439a409980f21d0426784130ba652342d48411100a1f2438385a702ce143423f860b0c2617a42f582330a7e1c1414f886d0fa21f8469682b5013114362d384110e0e19f423fc0790ba6155c2aa847f0a7214ec249850c8a2752cc2cf447f80f2174c45388ab1112234423f86450a1b167c39894b2899f16a426785a489c7169428a860288ff124c23642f785ee165a23bc0850a0101e623b85690b5211fc03c84e30b3e14343a084ad11ce2012286c4770b52107c23f44e3892a138a03cc47f08ee16a403c84e3883e1d0203cc47f08ee16a403c85a70ad200cc2dc83b510c248b444584878832169223fc56900f2169c2dc870708fe121c3a08d1b1156219401983b4890f11dc2d4870708fe01e42d38569082a39842d2447f80f2169c2b487390b7211dc2d484a709561d044028d810e6a10542d28e6f0d0e1f2223bc0790ad2169c23b87070e72138c3a085ab08fe20142558167142622f223fc4870a0a1ce427187410b12167c23f81c10a7d121e24e848688ff1ce427187411b020f7439a44778ad201e42d385890b3e144c282850d0c0614dc3a08477100a03e428a85a508fe12dc2adc3d30a7d14de20885150b4914362b480790b4e156c23b94ab0e8111de2c4859f0a2614142dc808f0aae15641d99253095a11dc43088650a1a306c43580e511aa32ec37684b729fe51f429f85371661156e2b480790b4e16242cf85130a0a16e42ad880501f20bcc2cb873b1616169460d847f0dda12dc46688f70c1d144e28983e70e81144e20885130b4916262c487410b5e169452084110e0d16be2c487410a27156c28985aba956180a2c4c0391a2114de3ba829f07ba509a243c4871a3514562ad85139a02347c43c429f8ab6156414f4487890e4cda235c0750ab6155cb00851280f311ac03c84cf899e1f2203cc0790b5111ae23585a48a27155c2aa9602894721940b385ae88ef16a42d287410b7e12b4251446b80f215a42d4846b08261d02235c46b0e6a14542ab85551082129c271886910ca1cf440688ab0b2e14e40b3880505e6180c70687c888d718a42ab8537129e105c083870708ee21042538861111211ac2cf8513181d14de39884e30a2b105c38344e38aae155442084a72519133e03a83f9248a220a251c3f924c2535a243c80d115d01e62b484870aae155420d84230842183c2d287410e0e01e42538875245a22ac430853724a620bc39e88050c060bcc2cb4487a842156c2ab841b0ede300c46c842326bd1116445922511451036125820084071bfc9da8202869f027434a42718d2254020edc5010c0104d63af811f099d02163da8135010a19549c4806912621a8a09ac08503b64e54008813504e21d7c3a694ab0bae4e2403481e70f6a1b6c27e8487088a30841328941069e162451585ab07190d3e4a08d5b0b5a246431b41db83b604d2138c085026a1d34a5585d7271215240f387b503b609c41a783e105ee0dc496f83ff09fa121c25c82c104ca3934397434f826a0214317939500263462138c08504e20a6c009939484e31ed4042874d12821d7c2eb854908962c7c34e41db810a52ac2eb87b50e9a18042438268826b175c2a487b5026a07dc3b5871f0e462adc1404135a956175c9c480690a9a15240f387b503b604d43b5864f084215f40d681af00ee097c0948cad03de3814534890d25a504d60ed94ab0bae4e24034854d0a92079c3c687230e4223fc15188db00ee097c2068b8b170a2e1c5c7835f0269076e04285490f6a076c3b586db04b5076ea5585d7271201a42a481e711fe17ac1388049008a09a472681da84e34e54042422995961e24798849101ad07be04e82a511b5063e10f8270810b52ac0c787b50a9215f40d780850f22079c9c481ef013a236c0fb82a483df079c2a48795010a063c209842109c607bc1808dfd142e09a448641ef8bae51fa0c7c7b50a9215f40d780850f2a175c9c480690a9a1db43b28a2306e21c7c0f78677031e2ce41a782690451063e9c481e7010a1e442a487b50bae01a4511857d035e1db43b283710e3e07bc33b88db0e3a3a444ab87950e6210ac515818f0a2a28ec678834e831f176c01084a3069e17d40c7434f84c630820f7c281069e022c215408583de15249c485d700d21ed43058bb70bd202146868a3a810b175c1ff85d70c1617a42f585db0f6a121c3908723112a1e549c481e70e6219d420992df0a2a008404284a314061e6233ac7b50bae121c3918bb70f2a1e6c2ee86750f1d1e6e2a4842a8f3328ac0c747958bae15249c487b50afa06b43ca876516261c7c4968c208f2b1ed42a4857d035a175c9c480690c9e212c6104791991a31ba0f7c7b5191a309a0c7d07f20fa40bc837905b0b721abc0f7861f031d) (q (ReplayFast.packedGroup 6 0x19bc62482f704c2448400893de85ef0b7427e42618cda02746a6829684573eac2de9079085e3b6ca6e8d8110163ca465887df15d1064e6528336831f4c145058bb7066103762df8d5e81030c6412f406f814a01a4485401f850a007c48c4039a8022de2000c2f700de21ec1bc80810eba1d243af800105f2065c6658145070e508421082ef05f21d7c3a9875d007228ac1bf834f11b500e62e682608003063c000803900de02042e6875310f60de42a686db0bc603740f7850101a242e206ec069020e03720c7c18f00de02042e6887b00d206dc0d781bd0c9e212c3b9418f80de02043af875d10f601a40c780c3018e38040c9418f800200e403780810b9a21ec03483d50549000643d806900de02043ae875f0b9a065c9099211031e0bc41bc816102360004283831b0c52088450c40018ebe08cc0348731145609a411581ef11ba40bc8358fab00020d9a0c7c06f01021d7c3ae819705e2020403785cd0ebe1d243a9887b00d250f45f9818f07c20f5636d8918831f18ac2e687930d6a063c56f426180d2193c644892c807301bc04085cd0ea621ec034942111b218aca1e86bb15be1dec10f8260804f00e4013428980720a221e8c0390c290dee01c873286e700e499d429580724fba120c0390f9907a601c87fc838700e446140ab8eae1d341f040818a9e070c0408c8f06f62272040c54f10f601a41bd93c303d2090494a82950a9e0dec9e18e8703864faca45887b00de1b740348ccb125a1c7c31b80810156137a171cf3909524352120c06f06f228ac171854d0bc609040f4854f06f621ec1b982f900860bbc0c980a307a24c441ea80e70a0244047a59111227244d42d884d887ab38a45b943d1a9f2531446d837f91ba3ca4836907909522f9a1b9ca2b00d20dcc0bf81790146380402a825e86e708cc1bf42e3848201bc2a782330a9a1c8ca1e838705e20dfa120c1e900de1b741ff41e98a9e0dec9e1806f10f60de42a6819724264844178943d063e28aca4685e3085a4b7c0f78e2283870dec2a3417582ea34cc7d64175807e00ec796406f8a9e01ba0a9c2dd09f501be037815306f60c120a9d5f100de054c1bd896482a70dec03781530482562c1e8817510f615343988161032e064c17f948f0caa26bc0f48f2f2182424c0e190b684830f4443d83790caa236a0bad3c506e650840cb4153abe2174403782f706f60f54665864f125901be03795f0823307e42b0406f86f605d41e88241272e01bc17b82e307320b8c0a9811885c71134223841b242104661348047023238a4133424180de0f4417b943d278a0dcc1769421129205d4908844f073209a2037c87b07a20de41f288db05ee08cc2a68161048250f49e282ed2842507c0378ab11f662844772424190f60f441bc83e511b60bdc2a68161272e193c32b837b02361e3c55882e305da424c86090bb0482129c5f342e384660bf417183f915620d6a1fccce513a90b8e0f48c630826108417143e585ee21ec03487b307ca1b346c943e5820e33fa00cc5d100310f462a7837b2be205d41e881452422065c15282ed287a1bba1e8c2f70a9e0dec0ba83d527d621ec034830505fa24d408c811b263e0a9c1528769043e087413a87b30b2a5112068c0d108be118461542e3a1823ecc77290ad0b820b8a1ccc6550bd2576a17bc54d03b50a560518e00847b3324622959e846f268c00f423589f242e20b6c6b70e4a24840b68f88828713fc30040fd8f52292c0ea8125065e03f40a18a8f06f201dc9d88a8482871ba414a40fd865e04943d484f303aa2a041cc8a8f05ee03f43f788f3047a050c344807702d20fbc70540fd95020e6454783d1150e1c8417b8521060e13cc0ea806910ae22dc897823710be02741ae80fd046a1ecc325865107c21da435286230d6a179a1e8ca8105ee0e6454784f303aa149c03b823d10ae22dc897885f01fa1ecc32a8a04847b0cbc09287ef107623cc0a1810306f608f217bc32f024a13cca96931b11320d7445b810305ed0e66374832f03aa0a5217bc83b11e608f214fca7d0dd2292c19781d5013a159467482f701fa1a543d9829e85ef1ba4525832f03aa50b414fca8f052b34fc54240fd8aca2a2c46d8ab101fa2b320becb9118560ae45fc40f1813a4e441928a04813305f41be40798b8e112c2d640398072026403c90cd0e8101e614a809901e201e42e385e90c164d24083867d0072169c3838445090d0a5614a809901e217a403c93490466171c30587c9069e310c3d9848f0a250a561d9809901e201e42e385e90c164d2462b860281331cd404c83e90e81094e6408d3c82d7058400140f18a7e02641e98740813301e42e983ff007301e401c880501320bc437640998b52094c2d3816b00f200e4402809901ce03c42cf8ba705f2138a04cc5a904a6169c0b580790072201404c85bb052a180c92c880309c6222414f8b450b3d0a7e2ab85592bf50a5603c803905f22012129c29504a6167a14ac16b29b201e2129c03900f2201417886ed0132155c2ac80f10d6611cc448880d05f23594301416b8072201403c82f704a61c1c04c8039100a16a403c85570aaa05ac29c88ab10ca20bc17c860284a71c1c04c848f0b3e126c2828039100a01e435c92ed0ab500e62d480990072155c2aa829f0b4e094c38384a9094623d2129c099052a1cd412983e50a09) (ReplayFast.packedGroup 6 0x214a03cc4c3098e06d40d681bd1946160a036ca8d14fa03f4544403d807a01b462b8107047a3fdc11e819902ea027406e808900da315c18580791e4222c408b407982ea00f4019809d01ba181c05280690cfa350c30b80790f66064a11ec175013a037401e86070466170c137880724e208f415b819900da0a5c01e8107059a0b8c7c284b319810b8eaf9803c859b0adc6b1803c856f066401e806d052e022408382b71f1e44fc15791f70966162a15bc233007a09bc40392710b8605d404e80dd0c0e08f60c980a500d219f4166417580da066406e803d0112315c30481070c0e08cc05280690cfa05d411e85c304de201c93882b721aa3cd483c82af218652cc24f82cd8e621ecc03c86170c810ade0cc80dd007a022408382330cfa310caf982e302221cc42bc423d9f6e3eec78c8fab0b7612a409c83b51a8e1d0c4348fb11f4a1fa458f81130d760ada06ec10700da315c01e823d1fee19f4083806d18ae00f411e82cd06320c44673808900660374431927111423fe206ec3b501ba0ec49718fec86330f4c01e43118cfa041c0368c57007a08f4166830b1f763ef401988a124e60372166c23d007a01b462b808907c63fca11ec03d0466310c0cc806d01120dfcac5403d807a041c036837f213906660368198807b01b401e8199859a0a5a01ec311020e01b462b823d19ce00f41858089099a18243038233014a19f42fb8425069e2c7c3dd86a9065207fc404880711aa20a4938819906ba252414282c306ce0c64703821286cf3d7c8c68917230d06663228199233e49e48a6432980da041c04480a500d208f467f803d18ae3f845dd8fe51fb61ce406c8ac28623041c0368c57047a339c01e8089046619f419488d3101a20ac0ff8fa71fb6036418882c3050e3e72188c06d18ae02241198107047a339c33e832911a620340ff8fe11fca1ce45dd88d111aa10943048607014a01a418885ad0d521b5a194d27b0c8a412c39c90488623185c20186432bda234c40681ff072508f601e809d03261ecc1a7403d811201b462b86090c0e08cc33e90991f5a16f4018831106522cfc100861f100e40cc93886450e7e42040528e471e5a3eb42de909900d219f4401880701ca222493883670c7e1cc4a5982eb047a425482f90e91ab214b401e43679e5a163430b85ad1d2a1aec35c833d20be43a416743299f5a19f44fd909e862301b40448107085d0b4e404858d0f95066639c873f22a1053e01f814e815746341ec9176807b390c01e8fac811301b40838607014a14043dc82910aea0d3c34a86690a7a4e4c04480ab16724b9a055c06d06221402044c4290112160ca4d406d86ce02ac03686091ae60dfc85d83d9214d01b60368d810c1208cc33e841f082252ac1db801125ce066416980d901a6552c5378f0485a70b4c06a90ad0df23eca169cee30df23b520cccec9046619f41bf81991f5e3b8485085bd05a506660cc83d92159066630e83d91dca1ef47d941178c12029403481170f6652ca036cd81020e0dcc03683870652066428084fd061612dc6a4438786fe3ce2036cd810766041c1d78501010a0c2c86e806d1f7506660cc8107046602941bf90c7295600bc24c8a53154208447dd437f861614021b9c0ab020e029420f91e721aa0d3c3dc8212865324fc4b141bb8ac6536a055cca50a4202ac8668609076e004400984e7020e19b4978842b268e54dc27e40ab8a4218240838607014a01a405590cd076e33fc009801506520dcc0dd842b0e1613f21b9c5210c12041c30380a500d21ee421584f70cfe101c23a85ac83771b0435e855d0a3a12e40dd40ab8c120edc00a8607014a01a4a7b849f29661ae425c87b301561dfa194d3930a010846500880911aa202c3f388031112170407786ad088211bc927821106510d9e08382910a010cde07f830086330c6419b8ac508aa117c5f8829117f10cde22a845f18120a44616431988aa117c5eb829117b506660cc85008623526c185c7b9069d0b3611585010f720d3c083822b0a020a44af682619b02526a116cd7123c108ae6c08911013a041c0528069142a0f3c9f395ed00ba08ac03d8041045a03e4014422b9b02244404e822b0f721a52115cd81020e029448883cf08520d3caf684050f661004221842f00d21bcc2a841118b8e52cc41b86a90d6a02940348261022e1ee4088822b046b0ecc036422b87c64252036c5c7296620dc35486b5014a01a413081170f7204440838233045600ec03690c7212a480c866880b1dce1f7c06a8a2115d242bc20890c284570fb42808f3280db08cc01d94c10076029403488370d6a098408b87b9020e08cc036909d2406202c3f3906d1b42140484b406d807608cc0fe85c7296620dc35486b5014a01a413081170f7204443ce8107075e19f403683ed0a02433a036c5bd100e49c4866888901ca03bc41b86a90b8e3a5c11986450c8649fc30c806d1c8611c40b085030a5a1544115406da19a03bc24684930456104428090b0800f001c036422b8b7a08cc3648c4d20ca3bac3ee822b059a0b3c18583728223041c1d782330cfa42dc79790bf007616f49018803100e222493881112126433493f90ad082242ec2498a1c822304441889561096208d217bcd611f65098613083af04bd0986336809d106e1ad42e394b32bda098426184d1214a0f6485c42618b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x7411795e104660abc0a7802d10260844621911884230074af08233005e17ac118828501ce0934a6d8807105208342fb806705860afc3d782111886443c07f90df112e509c408414f805a007407380150bee3eac83f8a010b82200c404948911122a5499a906d292e0f4c0a7948720e90abe13c801d045e005499a802d066e44ca148c5eb03d90a3e5db82e484f317ac0b4423d9f920f9c7e0423b8b36164c0f640ab8156315211ac3fb03d906e6add8612821337e45e74035806a04240dc4181894a060439e8dd8832338040c8422d8a32227c28b422b8f0215f2113c01701c5080653c88ef0a6a29920f6c61103bb006c305404b83ba012c00d8c208097184c00d85c90c1617ac99a804b04bd077686680de83b7456c39c9156833306a41f940d781ae1f4a0bec68b2a15035e40780e50c0a506a038c781279900b67a383e31e8206642e4802d07fe3b32016c02d1e360f8ca558f40805b05f47a68f2907c63d04125802d0b8216f406b8f4f08263d144fc8433036a3d0a016cf290496035401683e31e8210341ec83bd1016201c7a287df110a20a493884131e9e1a2c9458d170c86191416283ed00e218640e68365296223f421f846483a3291400d806a836b17a40b441999e9a05f61f78f4682d3067c00d934880d7076c1d08c21014a06d40be806b08ba308405283432a2a01dc0da817d03a2075430084cd15b208345fd8b9318621eac0cc8bdd06560c3c41388b702d24c6a0cccc21014a06d40be88930c0213341a1951500ee2feca588c331862074406f808f1efa2b64594829901c608dc11381bb033254b472085930c6a148428e8c24837702940d581dd1ca23a04aa9406b83a206ec0da88930c0213340358fcf170e308405281b5068654547be807719720d7c3f8406b80d6074661080a515e22b8415c8afa8377308405281b502fa2b6410681bb2a4a4884a9e41bb97262f741ca8c30836b308405292a70685066606f8f7d1d023a520baca870a4a1502094c233052e458409440ab87c602aa0a9c25502b62c842d682792755049e09381750bf21a840a982c1097e088c16a415382a6049c1a787b909fe0dac0a98127069e1ee44d481750bf206d4ac880a51cfe32ac22f8a2c82a706d40ba81bb12b206642fc81272726193432981528377066431c80a506d632ac00081bb15fa30d45fe8bed0cd607443d283970e32216c9c788bb0a424f744d48023188106fe25f83cd0be2115a0ddc5f902ea06ecace9230837705542fc81b5024e0dbc9188b2519a6189c111897e836b17e40938175036a0be413441b582ea049c13481b502ea519437a86f112b506d609382ef040e0bd418f8561014624520ccc1750d41064e8f3873b23d105d600d812786d6224a08bc12729c50446110812e820f50a41b7872c81fb18741d385b30bbe07b44608803047502ee8398f2f21260abc85b40798d42006e1d7801a807b03f453e401b807a006c115825e80370ebc00d830b0bc602743048607007a041c33e8233142a04440ba83ff032602ec03c811719ce1664aac8945237e0804403927124fe0f8c8be419380360c2c1a787b3022205d40cc81b5014a1064200895d032506d60528a84833306640338af4833306d40ba811100360d3c3dd87b30616109c0cc41b582ea044400d834f0f761ecc083959906164e2c2858199832610643b780672afd064e304817507fe041c00d8a150616178c04e803d1f1246540b68497022e47c20bac01b0616178c01e9227014a2a14088801b069e1eec3d983af0616027401e8107014a064c0ba881883271ca411984010bc625740c991e11fe23c1c8ee85bd1d1e15420c9c95d0bc60f8c0c9819923f63c447c485bd13021f7430d810d02ca06d452b935d14b506662088551128a3c040b089fe832710f47ef4175807a006c04e8107142a04440ba8199075e3b24218834f0f761ecc18585e30c12181c052867d046606f46c384c7085606ec30b8193037e3b6480195d51fdd06fe59f8f1313f247520ddc0690b5a11d42a889ab12c1066622681bd099105d6088801b069e1ecc1d7830b0bc600f405280bb0802257409883cf082246f2098d3e704bd044600d8111020e285404e8131022e12041d783008263066400d8233007a0c2c2f1809d0c0e04441e283af1ad2041c11685bd0cfa04c47648201100e49c493f8175082218241db80130c86185c2079227069e1eec3d995990bee02949e6946112c224ba0ccc60702220f1401e83ce8263006c18585e3007a4e1a088c01b069e1eec3d98107142a0ebc18585e3013a1824303803d014a08cc098811702220ffc10985988223285409885e302220fdc36289870bc617dc052922712ba29346bb4111814a01a433e85ad0c2e084c0c9401b822206642f184d1007a1ee432481ad18ee182408380a500d20a4431886950a2206fc97885e500360a3a0dacb4908be29620ccc60902220ffca8e4193a3c23fc43de8f0682230444a558111007a3ccc08390cf0cfa08cc7da803b03263ba43de861d2162066486889fb1741066633e8107007a433c119811103263ed4774950d100e49c432287310469064e8678fb50b7a3ccc33e8415037642c2088c03d1e66041c8678c57212e3ed42e1803d0cfa08cca6d8c43100e54fc24b92711a1e04420bad1cb0da60f648d440dd814a01a406240898482) (ReplayFast.packedGroup 6 0x9c403b81d107ea30d44fb8bfc813749bc06f808f01122bf437480a515f602740358c51043a083405f8d450ee228ac04d869115ee515c41c88f109b9026e5788aff00ee0a0c21b8e8310ae216c41d87f9062a06840b9853515e90226035809d1a8a2f7c937809d00d635145768bd503a6539c0528bdd011246bc42d88bb0346450a044c06b013a35145ef809d00d635145768391254e13d403ac50102f9013e3d587a717f500eea20883911e213d41fa84cb17f500d65ea82bd17b900960359104803b01ac0014009832e0eaa001c003217a00741f890b88007002400d8003218200942e980e52b79002600e86008007007448880351e5e007485c9073027a1c040278fb30b8200ec2528dc9034a0fc400480db1172066c85e880b101203ac07481d7219a1f9c46a8ee50006161406780892745013e00e8911006a3cbc00e9073009e420c173819f0c01013e01a8f2f003a42e4839813d0e02060485d841d013642fa01ac03505e600d41768e33004900d602b88c5006a2d440278fb3217a16dc00e90b9059a430437e807520c251f4476880d1b1101d600e90b9006a42f416690c10dfa42fc5a8804f1f660ba4841873b0a3e253202bc03529d9013e00e804f006a2e72027c01d2172015c85d849d009d015e02b90b7006a2d447d9841d082251fc2ca92f70a06107c85690bf1dca543403a814880af007485c848b009f523486040359b020096488801d804a007413080ba804b013c00e802503824414976859d2a52521c02b86d0803b043ca55804f1e5e0074839819f006a1202087c04f1e5e0074839819f090212dca4d801d04d2006c057c5c92b79009605794ab004902be012801d057242f412e82472029009600e802521820186134801b01f900960308fb3021e059485d80251e5e12ac057410f80c242ec0128f2f09563ecc00e804f0966098c057d0cd015d009601280bb853a0074027826309660592012c01d0036009405d90c101fb171cade40bb804a3604030d0932176129c0874035896e526a012cd81055d007602780bb01fa00748518051074a009409690c10406360486694ab1e5e2d040308ee51a1610447d990bf117a42b40f5855f1006202c03a80352975080e02780fd003a526a096c169069631e41c58612804b013c27e80bb01fa007400a802501f204b4797823b266a424cad784ad2182127c198401d896e521c00e8b4325d503f605d804f217a080c7978165096e1204830829d1f6608648608b41095a1abc84984b3083a104480a90bf01fa42b210cc04f12ce00549ca94ec840742f402782c52126070472a41659caa42f205dc0bb29da52ac0b28f2f017653b402490bd1f6641cc10193952181080e2db804f01b61bfc40488d528fa0f741019060817705947978d810176043a0b2c165027241ca101cc95214505960b281a515cd0596a5580bb809e0ae485e949b0b9612cc14b9596809f42dc05d90c1009e3cbc0b288031112014a0b2c0e51f6602ec86080db20e5013e85b80bb01ca05940279015217a43047d986ad20e60b1413480db2126202446a8d7d07ba0d6c85184110b41013e5a890bd21823ecc2e0803103d61ab41d48dc90bbe013c83980db0dfe080c40182a10cba1e8440788c104321c5431d830d07a1059685b80bb21823604849849501ca043e0d28c6281cb52ac15c82af217902ee85b82e301760be415b8f2e817741cc85b8fb3034a02ec797810f1b02424c178906104de200c0728a99061209e480a410f858a523484940bb9f66069483982e3216e040c0778139092602ec85d82d5083e42f41348ee504a2043c401816501ca420c1ee82eb2146418454c84110612168480a42e385c63cbc166d48d05990b8e85b80ef005e41cc09c81130fca20240da90bd07d2386484994ab1f6506d60da82d582d211dc6c142cda9da06d60da949a858b0ecca76415f896e1214a23948f078a0b9c205815e857f17a4a9442b98bee441204dc411083e42b404d8ee4856f125ca559092855f526c0eec5cb0bd207b20cfc247202a4184076823302720abc1348fb3003617ac0ee90930b865224256819f218107761239015055e09a42f585c903b90abe123901504ba0a76a559104848f083413394a304be006ca55959482774c3c123813a84730c9453a42118b8a07b20a1c211082e15242a182390286093655185a1058108e632b864f04220b74398875d0ec6342432a85430a92105c211841d0422047c28486570c9e1d3c3ac8c05049a322494a8239089206f44254239956211f411c424d9c0e378c9f488df15620a742508238847b39c4aa942118ec657d451582058eb21d3c10285c5046908162a48501083a05f463f8da707d644520e8cc2b17f652c4619417d994e08f489b90cd02f906e60dc95da82fb07440be913883a3497483b823d226e180400d823303a23f2477a82050826449406f91231516114c4fc4205847a44dc300801b24ba08cc0e88fc91dea081488885c307a639ec88e83990f0e40fa0e8cef5224a035411e913702fa44e4192821104ba41dc06f8a8b02a229ec7e98c73285a07420bed077047a44dc300801b224a037c0be423d8bee55b2117c6e30e261b2c3cf81c329e90846653956d224a0f6497e911c829f09e40a780152669053e00e822f005a053c7e8823d1f8608bc7e093e7290e12c464c8fc6829f)) (q (ReplayFast.packedGroup 6 0x2fea032c0c918561ed461880d900ee03d40f38bfb026614ac0328c2482673e0c31640f58e463a049d7883f07c2056c14d4065826630c403b80c918561ed406c80290e420f8432d8797151601945c98de306422f34106890f2532214c0f38bfb066a24aa064cc3101b201dc014856509e6304c08684e5116e22fc3f7885d225e2fec3db8377020e2f741609431073e2a2c0d58065172603d49fc8c250e42150c9b480c92575041e197824281eb140c25f8dfd0d61036603b80290dee2f746188125065e03645fd892b10ae1fbc4e88c1281b31bdc5ee807706ee4aac01dcc31065e04946b793b1182500a660980d9185600ec03583a117f630c44e18afb066a13b40ab807712760434619802d1afe25ac07287c5023200a465f86e101ea041c60e4157986213b406c8c2b007601ac1d08bfb066a074c04e89c30002078461986cf02c648c45f581730e3216041e186e10a4214a49f59295184a25d40ab815d0321058e06c8c2b007601ac1d0809d0f161e049f586ab11b500ee01d8afa824f01dc619853517f61e9472881cd17d60df438c8d1528ba0cfc3a2403b807601dc06c8c2b07422fec5ee89c3064e304c08684eb005a090c49d8d7f12d603943e281f90fda30cc01487f501ea1fac69d8c252aa605c2083c9130fd6352a01dcbdd23d630c43748075179a03646158afb07422fec19381d3000230cc3d281e1070601ac27a817d1826248c3678ae30206160401d88f102e608341468d272946099c0e185730e2208d206ccc3102c6041c5fd8c1315f6075406c8a8b0f8e50c41ae8c330ad64d745ee8719096a2faa06ccc3115f601ac09380d917b9049e6098c31024e2bec0ea920502c6041c5fd89c513822c2425a942d00ee2fac9cf8c32820f0e3c08388db066a056206cc0d91329058e6188075151601ac22f816317f64fe40c14163986253bc083c1071826049e298852f024e01da083c177071e270c564931b2a5a01ac45b835d02e61fbc0b18bdd13160b445928c1d0222086c46d8159037610d408182fb040e27d474081071ca1058e57d8ac900d6058c6184173871e554c5f5800106c230ca0b1d31b116e23cc3d8868907de2652093c001186503760528cb281af076c8ae40bf9cba03b418480d6815b00a410e872680fb058c0ba817300860294047867d0d424e4443e86a5028a1e743dc87b32842049c1dc8b39015a01f4681842301ba0d640ae82551a8239fc2ea80770cfe458c8ab9103032e1c0ca2180be824f05cc0b181810006049c519418182e61a8499980a500d231ac0218175028a028c26f842308361a943dc9391014a175473f887d26da1ecc0938117053e0ac40c08197198e33c413341978baa1164ac183888303449c4ca852517c1058e0b9816282eb05cc0b194f302e7006c94f4089983e1f1c044409b82b2026a08bc15925d103c626a811681bb19b406e40218f7603c2009c01300410596018840c82b301d43e14153846601aa0a4c1f50515002e327800a827b1a0c144412d85a217ba05dc6570ef90236168831a808f11840014021804201fc4ec403d808e0234522803c811b011c22d86df008e116c46d806b013a039417e80f7169e13843938b7d043a09d2023c0470cae1a64035404780d6236c0a8821b041a00f40fb8aa701a202ea01ec09d05f2011c31c8087025a00f446d81ef26062d3c52380f902b213a4046820529560912046c0770dd6095429a8e2f083a440a01ecb81013a1a542e8811f1702006c32682ed008e04f4043808d013a573c32a812d0f020d540438cb1151a258401e8abc827b04b4043809d170217441768047023e04f400d86552b9e1a54635887d06aa052415293f7148e32c44f34149810e39fc2ea8e75029210246588a8f14fe05d45404149a5d20bb4023856100ce00f209ec629013a236c0f78deb0cb24c0c5a781b70186087c10288ff081e03e428d412d810e2e041768047025a04f4314809d0ba2047c0938a2b1956324428389ef044623240a98a48825b021c5c085d105da011c08f813d0c9a04b209ec8db27d228aa096c08d145502d60598ab52b9217dc4599299016a0992087cab1000503ae00d826881d309cc9e789f081cb010406f806b008e09a400d80e504be236c10d8035041a17dc553804f284e026a072c0e500d6011c12f821b04d2006c1d08013020603a496e87c707360e74afa807715ca071c0d581ad0f061e0418f82c7047609fc1ac842710920aac53f40e987421404072804900220ba425f8e2481cb011c035825f04d217ac00d95db01d61edc3c08011008e01ac12f82690bd608c41d080e925ba0e6c63d81ab0022011c035825f04d217ac11880750082004c4f385e3021e0d5c17880e50a02034c33d410f8502168c6248bc281d303ac3db879d0022011c035825f04d217ac1188075041a006c1d0804102060d741b48b0900ee03a44f3842710ee4c0c5588cb10bc215bc26b88b7029620ec5778bd328822fb2075c011008e01ac12f82690bd608c404e925f035e0a9481580e9802608ec14040e5951e019c57f40cf845e230205fcc25014a2a1a044cc31154e2ff40449520806b00d453e40bb8136379c5d192210069026ea4a8afa80eb02249c4806b011250c404e8d450bc628ac03a4089a4de026c04e806b1a8a52740448c51043a083405f8771254e02942f1817d09fe) (q (ReplayFast.packedGroup 6 0x1ce4299918d002646142bb814115f10166001807f0bd601ac00d95da80af0144001806b0036015c2e287870286047a02bc051129210a411d8e1280a3000c035807f04ba3f6c88680e70036083403a821b00ae4d848b6805107b64614009918d01f2031c08180591ebe05b447d83532305040e77f842901a633cc5d140c7800601fc035801b221a086c12e8fdb01ce014402b916d00620f6c8c2801301f2462c8c6936100ea461c21787391af601640b680c681f317143c3814314560db434d40e782ca036c2de918d024e462a028c003013a0a9406181bd035e411c03f806b00ae45b402883a526c201d4142825d1fb600c4886801b1006202491588d5105a0f6c8c28013231a031c0b680e5169e039c07c857b23063bfc6bc881b2296319c8c340c78046026c5258af30742041c57c40578006027406381af054a01fc035821b043a01d4886801b020605b40a08059230a3bfc00992e701a65004526836900ad040e001809d035e0a94135807500fe01ac12e85eb0036026c52583a103be034c57c80771dfe0164a168aff06922bbc0b48cb4818f000c035910d0036031c15f91850282040c0019401162a026a063c003013a031c152807f00d60874886801b03ea0714081940113ea0d34072839b02ed040eaf6807e818f01fc001806b043a032c973407f800601ac063807f04bd031e001826700d501fe00d85cb020601fc063866701be462c32c814302a2047a081d10d2052000c04e904705460a1c575816d05f20bcc8a5805f1b3d031e078825d0c72000c03f8eff018e452c08182f31ebd01fe12e801b008601fc0c0827b03062c248128b148307443400188db253a02345154181a21a000c04e8c51137e021c584817782da026a078c6390006462435080f0818f10a44a492df011602741ae9405054e359c06383bf05ae24a2081c1030006034c04780df221a05b45254175aac62dc20b9cb0900ed05c670b823f17f24dac3868e16823f50842ff40a1860a0c041b4948e80af017c182861300be4ae41ce839b0f8e1e140d780a114d617ac9fc821d176e07b406882750b92039402b40a1823e05c466980a082e325249178cf10202113c087411f84be184a02fd2b90416172c1ce839b0f8e29ac3c181ad0642017c34781ed009617a408085012a6504060119577183e0a7c23182b515d626545de40a1847609f202fc39b03560e743c0820b14d61f1c96e95f50b96017c1ac8da9137e2524025842880bf082c1ce8783073606b419082ff051e08ec17f82db04160e743c1839b035a0c84a4792b90b96047c2d6804b0bd2140472783d702fa37ec60a401382020b54050801b04ae049c02f80690b8e05a411d8895031e17ac280817126c210bc2128013081e05cc4a182a882e706dc0d7822b0a3505c60da843b00be028400d88da805f00bc78e41018b8e52cc05081270036017c080817118f2183415d850082e300041dc41018b8e52cc05081270036017c034810118f200549ef818f085d040605081270036017c2a1842b085e1004a4680850c1a2ac400440a18b8e0b54070405f814a184c05282570b8e05a42f580df014256f417c82ef253a3df402f89290a0204049c494b282db04e47af41638d1600a20aed29124c9056e256890682af1ba4197870880cb12dc032414d89fa134459a413592aa4b24a0e8ab30cbe13f43c18483103230ea099cf6907ba3dea086cca313e10086300802102661eec3db95a5042229d2044c1871a51008621080df083a104c437857f004204341cd8dff2bea06bc0878ab10cb2569422d8971001208ec044948d1b7d0436010857f021a04d2010c4130afe0c9401094330d26000c2f181af194657b4597413590de335a086c42101be051c326862b0476096434982f505e60b9c129810d156236fc09d8afc826704d4a97839d10de15fc11c85dd0cb209643b1875f05e605b40994135847629d2099cb371b7e3052093c01b026a3922074c0e9000504362c985a30c52249a083c6610f5a504a07dd453004503d601188db285a2c241b483a115ca01dc58b9577075a0d02078c687005103261a98d3c80e317441a38d0280cb0f141e3859d1aa100ee2f4821080472bec0328c1d0052032461584db18621b9c01d8c331826008c26986cf0ad622dc5fd8bdd113612d4a2880f117d6119c61281a700ee4b0c2a2807081b313fc0be403b982603640648c2b18622bec0328c1d0052270c26984fb17f61edc1bb80f506f21c8403b803b0ed21dac75d8bdd0db6096c64482f1063903d657d80291862019460e84d317f6032427d80d91856136c612819d08d2148c5f591f12b620db206cc065183a30c43738afb019230ac26d81d50a42150c4af8c13184a22dc44d80f081932bec06c80c92712414a06ccafb00ca30740148c3111c620945fd40c998662bec0328c1d005201dc0648bfb11c630c2064c0d9184a032460940d995f621fc82940c98a6a2bec0328c1d08d2053438b80fb1861019657d9053284601dc0328c3301922fec06c8bdd064e13c460940d980ca30cc03b802901922fec9d1885511d2214c422885b0ff2304c4c5812681930e846158c1300ee019461985330392008c08688b50fea34545f58077021a019461981c9096a2f744918c3080cb304c0648c2b186201dc014810d09da01945ee832f020e1fbc42b892b03ce) (ReplayFast.packedGroup 6 0x404c05f905e8183010c05280c081330264a0085528133010c0528cf11d6a1de2038c00b000a037c94e82f505ce1e5cab284bf06362c4c107841903524c840a6400b81be001400b82f500e2002c02180a5253a026419e82f305ce031406780291f2604e40ac40cf800a002c03882f5002e4a7404c833d05e60b9c06280e303ca3df40f980cf041228ac46f81111096306473181bf0a0212ba067d1612209031610790cd001e031404f80cd20be404c79680ed18e21f5c72e40c5813e427a038c0050086029403880df219a030604f911702c641b204fc3e3008501c600580050086029446580df05ea005c02d82f305ce00b494e907d20fe416c83d809903e203b4357833d082a0b3c83883a70c3a107c5cd858e80b74854014400b800a078c11380de800b001400580c0800b3424a1180a5001600144808f7d00e1002ea1885d103e603146848d4f28621d6c3a885d103e60b9c26086651d6a06a402d856d083618a40058507013e0362062cd091a9e1d6c3a88043014a193c26087670c461de406c40c1808602942e8933d0cb218a40cc409f814a2164021809f08a64a8c0d840b9814a00142e892e11b5102ae31d80ce813f0294191407980860294011845d1351004600a801080eb327c24a84ad1ee901be06980d680a34ae4280404da9563bfa021c00f000500fea02810e803b0054350401b80f2005600d80151d8a007400a8413198e194ca3f841d0842006c0528051013a01bc23d9161007e010c1d093990d8a06b450b950f0099014600d801d002a104c66380a52b9e084a01fd1611b9a27c200dc04b0036194c070401d803a006c00a8ec5083a005400e801b00ca3b142108293071a08cc611803f0ffe04e40328ec500a252ac3ed403fa95600fa032d175018e04ca028c16709560f2c500404d836211545264015809a0054af682970b9e51fc210841d08260194052812900a201ac0018a1713e20e844a540518036099a00ac0510036099c02880750ba24f9c02e85f5003619b40528069013e21f4103864d12b6031416e82db19e20054a00409f80ea01442e8804d27ce12ec25985f5003619344ad887d1b8633c469e82e728022b4416586c680eb03ac028c03b0cda195402684cd014a574402886c3052e05bc2e78421083a51fc209806b18d64e446518003037a197c1908cd519622972028c04d0d7e2ec4a0284bd0782486418f940105be256a026c601064a09a4a558a74802b052441e401180220214068401181a22314a558043083a0054209945b188e0044116935f16a6523a008c41d0b9e4cf462395a528b60edc00888c52956010c00a8421082637f4026876f2b66236c34c8229142e0934170404d809a56941e48e4904d201ac6de404d840211840114015883a569422d85cf068e4cf42108413118a0edc32f8011002a206409a8ab080870c0402180a5009a0e84010801300c2373403580e8809b010c026832504b1013617d875f0086029420e84210b9e004c0308dcd082601ac001804d0dbe52cc50b833319be1b642448bc71219013605293930cbe0432021c2fb0ebe311a01fc12704d1003e03a80df014a02740118103022e013475a883508a6003c1e780510275003e02180130182083c0528023020602740268eb5106a1984229806b046e045c0a990cd239e009c0558393074600fc2e081eb03fe202c083859310de384c027949d0212551c8268221070a0acc05c8bfd0df60eec5fa8ced097e262c07f8be3013e09b403b84370296003c49988810e321c6c4a8400f8242048c00741078086030410780a52b7903060528023020602740268eb5106a114c0358043253a528c50690cd0255013603580430bd20134a5181ec809b02940118103008617a433881e5009a11740358117013a57b4678822127ce01ec37b8107018204ea083c0e50231030602185e90ce207942804043813a01ac08382672bda030440c841b020e01ac13395ed0182027403d8e6319e208840818117014a008cab1826904a604e402181f90bb1041e0818117014a008c04e8eb51d8a45d441a842108a6031c2ec81392ac5040e03581e3253a11440a380e31efa54bc3c183a10f8e029c26f8773002e03e6280802081e3056c05540e7a35a12548db40d99aea0362027c7af009e2ff2069ca070325031e0138051a9563604028407f8b920a4203ec269172901ce669873680b301cc9f294c680af3df49358772804f01640018057004e443404e80a5272201f477f80d31955016602c80272312008c15685fd00ce2a3202cc00300fe015c01380f12316027406f841b0352089202bc02700a3000c134806a804f01fc001806b04ba3f6c02c918b0b7a015c8238051221a039c40392710036008c580802711b60e84abb80c7230e14cc0b940c780060144035801b004e236c02b904700fe09747ed910d01ce202c3ef8031018e058496e9491031a3bfa063c521000601ac00d8023004e014403f88db074255dc12e8fdb00b2462c2de910d01ce201c9388057208e2c04401922b00ee073c9ce88b50fea01dcaa1816d0272345496b811d1dfd009e03f800300d609747ed8059231616f488680e7100e49c402b904716021cc440587df100648b491580311c56033406f80a91b2201dc063841922f236144168e59259602e48a5833d02960c0c1be83a115f204fc01340c7a30e)))) (q (q (ReplayFast.packedGroup 6 0x11840674025803601ac0728041007a3604009842f085200940c582e904be1f1402482530a020e8406e80d3260603ec07380268093252496f829906d20172012c01b1b0210a404e806b01ca014406e804901ee2d3c04580248093004c17e4041807a360404382f305da006c009805f04160774a4d801b085223dc090403d803606e417980090742360401e803b2935005e02081fb023a028c0bf817900aa000c08e817902fe022417e8013009211e400b405583f206cca4d4049a5ba044417e8055025e004c131890c807f00fc0248073015e427a039cd810162436a024d48d0026441201fc00307de01cc0658411000602442dc803124ca202c3ef8d8100921b248698eed0016345c01f816109221f1486240cb800601cc6c081fb0122005c3428eed019642d2070c0731b0207ec048800301c20cb48698351216503860488739000601cc6c080311af63632039c091015e00c407090990e7201cc6bd909080e7024405780e121321ce401881fb0b721b240079033085e047c3b6811d25be41b4584807281c3024405780e11dbe4cdc40587df0196424400180d5255a345c81981612936006c96f894901a21afc2ba936f025a041a070c1890239032e510800281230244057909d1b02032a057c3e30005024604890cf07da000a048c091295602bc065d0d901630fbc00140af803602bc048d07d213a065486c80131ce602447dd824f1885024600d8f3920fa065486c801321ba50bc15f85e9213a04e42e5820b19de25e450680ef20ce057c863401b8036036203cc0a700b60d8403c405d831603a407940598d0a005e1348dcd002d00ce29992b1116a23a43fa88b3108a22fc23187a307021d1ca2e814b16f61c641a480910e8a1abc1a28033048202c402c4015802a0172027c67d009d031e00a8e48817719cc00440ad802a116a041c01514890196312807880bb07dc004403d802a00f2026c10900d500fe2de933705a64d9a010cd6b00b5006600a8c468013002400a8e49007e002400a95a5003206dc0d791b5088617b4065806504ce0ff437b8021099a017434f87bf1bfe013400a863901a203d202ec03f0032005400495a5236a032c43780648043006400a80092b4a00fc8da80cb004203740414019807e006413395ed001221bc00a8659267a348200cc009002a116cad2806b00ca00646e6805c810704045ce406580d6005401f86c302de017665b8002807f00fc004801500ba034476283b30842173c20e80c70f0e197c07c811880bb000c0088ec4807f0054068802300ee002431c803f00ba01ac133821b025203fc09580dd0bfa0eb427781cf0c4212d43318bbe80bb0054026c0d1000500fe00a80d10006005406880092b4a3b1420985cf083a00fc6fb81b701c619fc611403f80d600540564009802a01342ee93d900760024087844d036e08442f5803f0c9e3e7c97095f500020174008823d147101760018009809a08442f580150bba57d40a18001007a0484068800901be06e2026c1430c9e195c09a8001002a099c099809d004601dc0688269009a03849f3805d12a6020c05d87b7007a035c06e85fd028a24e4484404dabda3b148ba8065184610840b3804c81c3027400a9361089a19e406e407b80f603841344135802a01ac30981338006004488240f181e2009a073c3d301cd04961f980c707660f3a080c011000501b6aa488b711e620ec27987a9065e049499f81cb067e35b2019c385016607a2017c033006200ba002c00500d900fe002803e815b00140804089800a0222012c025015903d600280f481f7001407d403d800a00f2095c0052aed043e002810e8253001460f4035800a00d2091c0050dd504860028dea823b001408e411f800a391a08cc00503dd034600280d0822300947004087800a021a041c025010502ee01280ba821b00143944109800a2df2083c00513cd040e00294e881ff001457240eb800a32aa074c0050309038e012851c81c3001445640df800a26fa06ec00511b503660028c2081af001455340d3800a5502067c0051499033601284de818b00147e940c1800a1a9a05fc00514a502e6002891e8153001448d40a7800a2a3a052c0051511027e0028a4a80f300145404069800a2a3202dc00514fd015e01285ac8087001453d4025800a01a2007c15d120900160078025000a016c0f1952f01be051c02b8783014e28fa012c7c7001f003c0128078801f003ca55800f01be016c8668268801f003c06080a50372232a007c0c1000a1f1c00780250086029406f8f7d015241ac05c823c80b7016c052861281333a54317863280e341b41278fac80b7016c0128b910086037402dc16f00b6224c93786c325124584762405b9b9a4584465402580b652ac012405b801e0094157800f22090096012805b0bea0794338405b80b60094134807f001e526a02dc02503ca22942f98f7d24d6161c4de81e501be4a7422880a711f10096012929d05820c8427e8e3a804b003c05283a104be2434309833a803b52ac7624017803a2e4a008d3d10021002e86c90db0e72434a002c0050086029417982e7013e002c02d8a9a8017001417982e7013e002c8b080248017001403880df001650c400b8f7d253a07140f282f305ce1e5c04f837100860264133409f81be4a7c10790cd0466030400780bf013e3cb205fc0cd013e) (ReplayFast.packedGroup 6 0x7ec182801d0002097c10d821d004226240fc80e5087202440be9097210a434451583e30e760e84afa8054804300040fd825f0436005c5e1805d0021007ea4e8088803b0034009830480370b6402b801f04ee2b1c9d5400181b2006c00b81fb00024b7401082f100a2009c01281e1003a1dcc0aa817b178602b42da401d8036009c0f080170042046c0fd825f01024a54066831708a20072013c01b002e4b740108051001a07ec12f802719e254ca013c01b002e4b74010805100460bc400681fb0002003c66985e3210a05f403c80b5135100860fd825f041a09a42fb801b002e4b74000800f060a004c01180510cc62a5404f8af115fe243c3d2929911ae51ba00dc0d9002e07ec134825f0bd600842e38a31004207ec134801304be006c678803e803708cc0fd802105e200bc0fe880724e209a412f85eb0d76171c02b86170026049c16382d100ee014400d8a950b7a2bc457788310c8d008600b81fb060a097c01e802119e20e743c2839b035e00341d0807c804307ec00b8305001a00f4afa83a1001e12d40fd825f04d200842f18027210900f601e81fb04be33c400b8305001a00fe0289532807b005c0fd8305001a003c669802300a200f400a8248807b013c02085e301d600c44d44027804607ec08180b51791005e17482eb002e009c300823303f6310c10a83e30b31009e00b81fb005e011402180d903fa027c4048843007a008c04482b519b6003c9fc80a0802f005c0048015007d005e00b823301b1005e02f8017000e018c1d0806f004d018e035820d00a2086c01d4027988601d425980f0802f03640118027000e01bc34583a1002e006a02fc1fb00c501160fd824b00e100f60fd80d904be2a548368f2d007a427c84b88fb067234e484a8307019100460fd801080874a94a5b4041821a008c2f1806f02e100c623195c91176017a007c031001e2f02018c031013e008c1c78117008d00c60338042801f003ca168bd0801f0e840078bca803b07842a58ba9108d003e0218bcf001e019c022400f801e2f04231801d13d22baa007cb09001d00760078b0900a1003e03b800f00464d2c5e0400f803a2f3c0078aeb1326263c5df802986c600ca007c00f0052011401884f313c100761b484b5179e159400e804115d501fe340868706f501f6226809480f707640ea809e80e7027c0118af915d6020c03b406384be036202acbe115fe30bc0368c34808301b45de400d800e01ac00682690a02001c1d08041041a01ac028825d2b2200ea020c00700d60104133401b80a2024200bc0070036005ca02807f08f500ee011803500920fd404440178046006c2308e0726c210c411982850aca018c345801700762ab41d080ce802f005c1f1805480c70b0c232882b110d00ce0a587a108c614cc019810509ad017e15a86631046238448793e30d2d016695888b511d21fd4459884503b21eb438c8b7b0e8e34541a4945d06c649d4967809301da531c164881f103a1f9c46a81130daa00de01b922080674ac445a87f503b200cc0858d14806f1ba41c192b1116a23a445b88f3107622cc3d684f3065e4cfca7281570d121abc07680630bf6085c40b88150fce235441981150dae0b3c09e8746802b016405d936f035e00dc001801500e500de9b781af00b231dc2a4854d003601dc01186570176017c003806b013a1a3401b807d00f62c6a02cc0850a92109421780870f6a4b7c1b88058810f079c9b781af00e6001a041c663056a14cc6c7407d94565644028405598ea426c346805480b34f0c9df809880a70774a4b403f818e005a01ed0970e02427a01bc03d002d00862f5816904ba086c011805101161e9ca1683a1096a2c2402c812b00de1c3c01080770ae20d8c0a58533116602f426b4025800e0e840008086803b008c02184631795005e0088007003a174400480170f6a01ac13393e712a612ec04e83e0802f00241d080830b220142008c26901b1001e012910500a6028c001801101220fbc77680d52956005c2de803f20f6373479b80370272001a029c003004a0fb4a274025804a24442e4807d004a52ac48840258096526c0ee804b004a004c006800300a6562c0118461017d014e025949b0136004c00682f7000615cc2ba83e300e23cb484f8a01100622240299095096e143a012c003001a012c1f180251e59028e1ba800a813701bc001401b803603ea04ac01b0249023e00d80fc8047006c011408b803604a2044c01b013500d600d8034810f006c091407d803656f2039c01b023101be00d80d080bf006c9d3405d80362eda026c01b0099016600d80fe80a3006c06e40498036035a022c01b160900c600d8c3c8053006c4ef400f80362772005c04903f6014402c907b00160404048400ba1b6036c40587e70062170431c80291dda011420a841f0016434c00780e1206e3cdc06084ab027205aa014d0db000618e406d880b0fbe1f9c0478567144200fc01490b50822434a02cc01b009207ec6e6826917260164001405194aa014202cc01100ab1a140484049a956000c024801100b20242028cdcd00f90126a558fb88053436c79b84ab0129009609c906c802f0fbc7dc400d807a0104012800d1b02005c17b4025807a00346c08041007e0bda006c01b008200f4009806b00520094044811d04be00040c492dd02460374037800d0436)) (q (ReplayFast.packedGroup 4 0x2f4a000c0d900060034000800f001605f2007ca2b0476005a000c00d000600040be804b07bd000600680031456004c00084d1001e0144160401380960774a99400d8006005400c80890092008c027800d005a004c26685f70476005c01a80650dd21fec09b801f1639005e01c804d002e00940de8021011a0a0200cc04b00a6006a00ac0eb002a019c044401581d6011c011400b809213d40444003800601540058015004600640ba400b80aa009c01e8267041a00ec005955480ab009c01e8a2a8007008c004800302e9007e1ae8d1c8007009c01e806f003e000a013c023004e2c341338051841a008c01380eb08c202cc410806715f901161428072801f378c007404398f6003a020ca6b001d00fe395800e807b56440074039850a0142017d3f9001d009e14280c4804b4fa400740218186003a00ec21f001d00060008fb4803700047d540178436003a003cff10003036400081fb002e55c412f8131041a007412995ed097e0bf4003803906d200ea00bc01b002e0f3a00dc00d003500760fd808e803707ec00080610601000606c8001002f012cab84011816602dc04b400181b20044000801703f6097c10f821b003a0bc42e3801b2b4e053c5188a2a803b00040fd825f0436087c00b801d00120054056886f00362f0a00ec011002e) (q (ReplayFast.packedGroup 3 0x4a168003185e2bfc61a87ad08c60032001c0010a02001c5848009073606ac007802f0086010413580df003a00fc2f18001161201dc005817d24da17841a48002801f178c0074009800214040038b0900ee0d741b482f305ea002c00a802f0bc600040118b0900ee002c004817d0bc2118c9ce8013116e22cc367894711e6434475292010eee01fa00ac023056a295454a85f70089002e005836317d9004e011853300262bb402c8aee8027008c299803717a6266c4cb8028801f008c3d0803100ce2be2006c4f3132a00c40178be0800f140403785e3000d002e01189c713962fb4616803315f9000e5f48aef00da) (ReplayFast.packedGroup 2 0x183a10001000e06c80010046000c002802f0cc60e1404f80a500d213cc03d87ad015202e4584942d096a01dc053805b02060c4c2998719029613140d388b3116a070c015863d0fea1b8437286fb1a2a0a54055810b0fb20042001c0d90046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34561 : (runProg 6 (evenMask 217) (s34561,get4 s34561 0) p34561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h22 h36 h68 h76 h86 h88 h90 h92 h100 h102 h104 h106 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34561 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z7284,(R u1 Z4 1)⟩,⟨(R Z887 u22 22),Z4500,Z7848,(R Z887 u22 22)⟩,⟨(R u102 Z1899 102),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2666 36),(R Z6476 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R Z7512 u88 88),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),(R (R Z4788 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2133 u106 106),(R Z5730 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2863,(R Z6645 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z455,Z3874,(R Z7638 u92 92),Z455⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z4953 u76 76),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),Z6066,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3087,Z6996,Z3087,Z3087⟩⟩,⟨⟨Z710,Z4176,Z7747,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5193 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6246 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z7158,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7338 u92 92),(R u65 Z28 65)⟩,⟨Z951,(R Z4654 u106 106),Z951,Z951⟩,⟨(R u102 Z1969 102),(R (R Z5407 u22 22) u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2718 49),Z6526,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3733,(R Z7531 u88 88),(R u102 Z277 102)⟩,⟨(R Z1176 u88 88),(R Z4852 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2150,Z5823,Z2150,Z2150⟩,⟨(R (R Z2908 u88 88) u104 104),Z6680,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z3988 u22 22) u86 86),(R (R Z7660 u92 92) u104 104),(R u15 Z513 15)⟩,⟨(R Z1392 u92 92),(R (R Z5029 u76 76) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,Z6110,Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z7047,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4268 u22 22) u86 86),Z7766,(R u15 Z731 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5240 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2533 113),Z6318,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),Z7183,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,(R Z7431 u92 92),(R u65 Z66 65)⟩,⟨Z977,(R Z4714 u124 124),Z977,Z977⟩,⟨Z2015,Z5461,Z2015,Z2015⟩,⟨(R Z2775 u22 22),Z6560,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R (R Z7551 u88 88) u104 104),(R u79 Z335 79)⟩,⟨(R Z1204 u22 22),(R (R Z4887 u106 106) u124 124),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2235,(R Z5843 u106 106),Z2235,Z2235⟩,⟨(R u113 Z2955 113),Z6707,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u4 Z585 4),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7684 u92 92),(R u4 Z585 4)⟩,⟨Z1454,(R Z5048 u76 76),Z1454,Z1454⟩,⟨Z2378,Z6151,Z2378,Z2378⟩,⟨Z3198,(R Z7108 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4301 u22 22) u86 86),Z7789,(R u79 Z754 79)⟩,⟨Z1808,(R (R Z5316 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2550 49),(R Z6363 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R Z7228 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3632,(R (R Z7494 u88 88) u104 104),(R u4 Z149 4)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4760,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u36 Z2049 36),(R Z5635 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2814 63),Z6599,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3831,(R Z7573 u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨Z1277,(R (R (R Z4921 u22 22) u76 76) u86 86),Z1277,Z1277⟩,⟨Z2252,(R Z5872 u124 124),Z2252,Z2252⟩,⟨Z3018,(R Z6950 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z671,(R (R Z4116 u76 76) u124 124),Z7722,Z671⟩,⟨Z1504,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6195,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,Z7131,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z788 79),Z4360,(R Z7825 u104 104),(R u79 Z788 79)⟩,⟨(R u36 Z1830 36),(R (R Z5351 u22 22) u86 86),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2610 49),Z6410,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z7253,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7290,(R u1 Z9 1)⟩,⟨(R u90 Z905 90),Z4512,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1906 102),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2686,(R Z6482 u92 92),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R Z7519 u88 88),(R u65 Z238 65)⟩,⟨Z1132,(R (R Z4795 u22 22) u86 86),Z1132,Z1132⟩,⟨Z2138,(R Z5745 u124 124),Z2138,Z2138⟩,⟨Z2874,(R Z6651 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z466,Z3879,(R Z7642 u92 92),Z466⟩,⟨Z1343,(R Z4983 u76 76),Z1343,Z1343⟩,⟨Z2318,Z6078,Z2318,Z2318⟩,⟨Z3094,(R Z7018 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z715,(R (R Z4190 u22 22) u86 86),(R Z7751 u104 104),Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5200 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6262,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z7163,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R Z7355 u104 104),(R u65 Z34 65)⟩,⟨Z964,Z4676,Z964,Z964⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5411 u22 22) u86 86),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2732 113),Z6539,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3745,(R Z7536 u88 88),(R u102 Z288 102)⟩,⟨Z1181,(R Z4857 u124 124),Z1181,Z1181⟩,⟨Z2154,Z5829,Z2154,Z2154⟩,⟨Z2912,Z6690,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z4018,(R (R Z7670 u92 92) u104 104),(R u15 Z531 15)⟩,⟨Z1401,(R Z5033 u76 76),Z1401,Z1401⟩,⟨Z2354,(R Z6122 u92 92),Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4284 u22 22) u86 86),Z7771,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6331,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z7202 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7449,(R u65 Z70 65)⟩,⟨Z981,(R Z4734 u76 76),Z981,Z981⟩,⟨(R Z2025 u104 104),Z5595,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6567,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3787,(R Z7556 u88 88),(R u79 Z344 79)⟩,⟨Z1248,(R Z4892 u124 124),Z1248,Z1248⟩,⟨Z2240,Z5854,Z2240,Z2240⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z620 15),(R Z4080 u76 76),Z7688,(R u15 Z620 15)⟩,⟨Z1471,(R (R Z5052 u76 76) u124 124),Z1471,Z1471⟩,⟨(R u102 Z2388 102),Z6159,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3208,(R Z7112 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4306 u22 22) u86 86) u124 124),Z7795,(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),(R (R Z5322 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2570 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,(R Z7233 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3641,(R Z7500 u88 88),(R u36 (R u4 Z160 4) 36)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R Z4768 u22 22) u86 86),(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2084,Z5647,Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z6614,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3847,Z7591,(R u1 Z408 1)⟩,⟨(R u90 Z1320 90),(R (R Z4935 u76 76) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u36 Z2256 36),Z5931,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3025 63),(R Z6954 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,(R (R Z4127 u22 22) u86 86),Z7730,Z690⟩,⟨(R u90 Z1527 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2475,(R Z6207 u104 104),Z2475,Z2475⟩,⟨Z3226,(R Z7138 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R Z810 u76 76),Z4440,(R Z7829 u104 104),(R Z810 u76 76)⟩,⟨(R u36 (R u4 Z1834 4) 36),(R (R Z5359 u22 22) u86 86),(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨(R u113 Z2623 113),Z6434,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7260,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7309 u88 88),(R u65 Z19 65)⟩,⟨Z935,Z4632,Z935,Z935⟩,⟨(R u102 Z1955 102),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6490 u92 92),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z249,Z3706,(R Z7523 u88 88),Z249⟩,⟨Z1142,Z4800,Z1142,Z1142⟩,⟨Z2142,Z5749,Z2142,Z2142⟩,⟨Z2880,Z6662,Z2880,Z2880⟩⟩,⟨⟨(R Z482 u26 26),Z3883,(R Z7647 u92 92),(R Z482 u26 26)⟩,⟨Z1356,(R Z4988 u76 76),Z1356,Z1356⟩,⟨Z2328,Z6090,Z2328,Z2328⟩,⟨Z3124,Z7027,Z3124,Z3124⟩⟩,⟨⟨Z719,(R (R Z4254 u22 22) u86 86),Z7755,Z719⟩,⟨Z1617,(R (R Z5204 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2525 113),Z6286,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z7169,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3557,(R Z7400 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,Z4684,Z969,Z969⟩,⟨Z1977,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6546,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3756,(R Z7541 u88 88),(R u15 Z305 15)⟩,⟨Z1190,Z4879,Z1190,Z1190⟩,⟨Z2189,(R Z5833 u124 124),Z2189,Z2189⟩,⟨(R u49 Z2930 49),Z6695,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4032,(R Z7674 u92 92),(R u79 Z556 79)⟩,⟨Z1411,(R (R Z5037 u76 76) u106 106),Z1411,Z1411⟩,⟨Z2361,Z6134,Z2361,Z2361⟩,⟨Z3177,(R Z7089 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7778 u104 104),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5294 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6342,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R Z7207 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R Z7469 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z985,(R Z4743 u76 76),Z985,Z985⟩,⟨(R u36 Z2035 36),Z5603,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2790,(R Z6576 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z356,Z3814,(R Z7560 u88 88),Z356⟩,⟨(R u90 Z1262 90),Z4898,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2244 36),(R Z5858 u124 124),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z2987 u26 26),Z6898,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4098 u76 76),Z7696,(R u79 Z645 79)⟩,⟨Z1491,Z5069,Z1491,Z1491⟩,⟨(R Z2397 u106 106),Z6167,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3212,(R Z7117 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4312 u22 22) u86 86),(R Z7802 u104 104),(R u15 Z763 15)⟩,⟨(R u36 Z1821 36),(R (R Z5326 u22 22) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2574 113),(R Z6386 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3328,(R Z7237 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3661,(R (R Z7504 u88 88) u92 92),(R u1 Z195 1)⟩,⟨(R Z1046 u22 22),Z4776,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,Z5681,Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R Z6631 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,(R Z7617 u104 104),(R u1 Z426 1)⟩,⟨(R u90 Z1324 90),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u36 Z2260 36),Z6038,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3057 127),Z6970,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z694,Z4142,Z7736,Z694⟩,⟨(R u90 Z1533 90),Z5143,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2479,Z6222,Z2479,Z2479⟩,⟨(R u63 Z3233 63),Z7146,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4458,Z7833,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 (R u4 Z1838 4) 36),(R (R Z5365 u22 22) u86 86),(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨(R u113 Z2634 113),(R Z6454 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7273 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7317 u88 88),(R u65 Z23 65)⟩,⟨Z941,Z4640,Z941,Z941⟩,⟨(R u102 Z1959 102),(R (R Z5403 u22 22) u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2701 49),Z6510,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3718,(R Z7527 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨Z2146,(R Z5819 u106 106),Z2146,Z2146⟩,⟨Z2886,Z6670,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z491 90),(R Z3976 u76 76),(R Z7651 u92 92),(R u90 Z491 90)⟩,⟨Z1382,(R Z5007 u76 76),Z1382,Z1382⟩,⟨Z2343,Z6098,Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z7039 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z723,(R (R Z4262 u22 22) u86 86),Z7761,Z723⟩,⟨Z1631,Z5209,Z1631,Z1631⟩,⟨(R u113 Z2529 113),(R Z6302 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z7174 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7412,(R u1 Z42 1)⟩,⟨(R u4 Z973 4),Z4700,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1998,(R Z5436 u106 106),Z1998,Z1998⟩,⟨Z2753,Z6554,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R (R Z7547 u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1200,(R Z4883 u106 106),Z1200,Z1200⟩,⟨Z2218,(R Z5837 u124 124),Z2218,Z2218⟩,⟨(R u113 Z2946 113),Z6703,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4052 u76 76),(R Z7680 u92 92),(R u4 Z579 4)⟩,⟨(R Z1418 u26 26),(R Z5043 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2370 u38 38),(R Z6143 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3194,(R Z7093 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4297 u22 22) u86 86),Z7782,(R u79 Z749 79)⟩,⟨Z1765,Z5307,Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6357 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),(R Z7212 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7485,(R u65 Z128 65)⟩,⟨(R u4 Z989 4),(R (R Z4749 u76 76) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2039,Z5607,Z2039,Z2039⟩,⟨(R Z2801 u86 86),Z6590,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u4 Z372 4),Z3827,(R Z7564 u88 88),(R u4 Z372 4)⟩,⟨(R u90 Z1268 90),Z4902,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2248,(R Z5866 u124 124),Z2248,Z2248⟩,⟨(R Z2991 u26 26),Z6912,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4106 u76 76),(R Z7715 u104 104),(R u79 Z656 79)⟩,⟨Z1497,(R (R Z5075 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6182,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,Z7127,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z767 15),Z4352,(R Z7818 u104 104),(R u15 Z767 15)⟩,⟨(R u36 (R u4 Z1825 4) 36),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨Z2593,(R Z6395 u88 88),Z2593,Z2593⟩,⟨Z3372,Z7248,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3670,(R (R Z7508 u88 88) u92 92),(R u1 Z213 1)⟩,⟨Z1069,Z4783,Z1069,Z1069⟩,⟨Z2125,Z5726,Z2125,Z2125⟩,⟨(R u127 Z2852 127),(R Z6639 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7631,(R u65 Z441 65)⟩,⟨(R u90 Z1334 90),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6054 u92 92),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R Z3068 u124 124),(R Z6985 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z702,(R Z4162 u106 106),(R Z7741 u104 104),Z702⟩,⟨Z1542,(R Z5170 u124 124),Z1542,Z1542⟩,⟨(R Z2501 u104 104),Z6231,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3239 63),(R Z7154 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4484,Z7839,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5369 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2652,(R Z6470 u92 92),Z2652,Z2652⟩,⟨Z3456,(R Z7277 u104 104),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z7285,(R u1 Z5 1)⟩,⟨(R Z888 u26 26),Z4502,Z7852,(R Z888 u26 26)⟩,⟨(R u102 Z1900 102),(R (R Z5392 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2667 36),(R Z6478 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R (R Z7515 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1075,(R (R Z4791 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2134 u106 106),Z5731,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2870,(R Z6646 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z459,Z3875,(R Z7639 u92 92),Z459⟩,⟨(R u90 Z1339 90),(R Z4955 u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3091,(R Z7002 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z711,Z4186,(R Z7748 u104 104),Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5195 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6250,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z7159,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R Z7340 u92 92),(R u65 Z30 65)⟩,⟨Z952,(R Z4660 u106 106),Z952,Z952⟩,⟨(R u102 Z1970 102),(R (R Z5408 u22 22) u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2719 49),Z6530,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3735,(R (R Z7532 u88 88) u104 104),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),Z4854,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,Z5824,Z2151,Z2151⟩,⟨(R (R Z2909 u88 88) u104 104),Z6683,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3992,(R Z7662 u92 92),(R u15 Z517 15)⟩,⟨Z1393,(R Z5030 u76 76),Z1393,Z1393⟩,⟨Z2349,(R Z6114 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3154 127),Z7049,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4270 u22 22) u86 86),Z7767,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6322 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),Z7185,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,Z7439,(R u65 Z67 65)⟩,⟨(R u4 Z978 4),Z4720,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2016,Z5485,Z2016,Z2016⟩,⟨(R (R Z2776 u22 22) u38 38),Z6562,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R Z7553 u88 88),(R u79 Z340 79)⟩,⟨(R Z1205 u22 22),(R Z4888 u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2236,(R Z5844 u106 106),Z2236,Z2236⟩,⟨(R u113 Z2956 113),Z6708,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z588,(R Z4072 u76 76),(R Z7685 u92 92),Z588⟩,⟨Z1464,(R (R Z5049 u76 76) u124 124),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6154,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3199,(R Z7109 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4302 u22 22) u86 86),Z7790,(R u79 Z755 79)⟩,⟨Z1809,(R (R Z5319 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u49 Z2551 49),(R Z6366 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R Z7229 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3635,(R Z7496 u88 88),(R u4 Z152 4)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4761 u106 106),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2050,(R (R Z5636 u106 106) u124 124),Z2050,Z2050⟩,⟨(R u63 Z2815 63),(R Z6602 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3832,(R Z7575 u92 92),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1280,(R Z4924 u76 76),Z1280,Z1280⟩,⟨(R u36 Z2253 36),Z5903,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3019 63),(R Z6951 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z677,(R Z4120 u76 76),Z7727,Z677⟩,⟨Z1510,(R (R Z5082 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6198,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3223,Z7132,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z792 79),Z4368,(R Z7826 u104 104),(R u79 Z792 79)⟩,⟨(R u36 (R u4 Z1831 4) 36),(R (R Z5352 u22 22) u86 86),(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨Z2619,(R Z6423 u104 104),Z2619,Z2619⟩,⟨Z3412,Z7255,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7292,(R u1 Z12 1)⟩,⟨(R Z913 u86 86),(R Z4622 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1911,(R (R Z5396 u22 22) u86 86),Z1911,Z1911⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6483 u92 92),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,(R Z7520 u88 88),(R u65 Z239 65)⟩,⟨Z1135,(R (R Z4796 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2139,Z5746,Z2139,Z2139⟩,⟨Z2875,Z6655,Z2875,Z2875⟩⟩,⟨⟨Z470,Z3880,(R Z7643 u92 92),Z470⟩,⟨Z1345,(R (R Z4984 u76 76) u106 106),Z1345,Z1345⟩,⟨Z2319,Z6082,Z2319,Z2319⟩,⟨Z3095,(R Z7019 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z716,(R (R Z4191 u22 22) u86 86),(R Z7752 u104 104),Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5201 u22 22) u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6266 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z7166,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3551,(R Z7380 u104 104),Z35⟩,⟨Z965,Z4678,Z965,Z965⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5412 u22 22) u86 86),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2733 113),(R Z6541 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3746,(R Z7537 u88 88),(R u102 Z291 102)⟩,⟨Z1187,(R Z4876 u106 106),Z1187,Z1187⟩,⟨Z2155,(R Z5830 u124 124),Z2155,Z2155⟩,⟨(R u49 Z2917 49),Z6691,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4020,(R (R Z7671 u92 92) u104 104),(R u79 Z550 79)⟩,⟨Z1402,(R (R Z5034 u76 76) u124 124),Z1402,Z1402⟩,⟨Z2355,Z6126,Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z7084 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4285 u22 22) u86 86) u106 106),Z7775,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5266 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6334,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R (R Z7203 u88 88) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7452,(R u65 Z71 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2027 u104 104),Z5597,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2781,Z6570,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R Z7557 u88 88),(R u79 Z346 79)⟩,⟨(R Z1256 u26 26),Z4894,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2241,(R Z5855 u124 124),Z2241,Z2241⟩,⟨Z2966,(R Z6887 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z621 15),(R Z4090 u76 76),(R Z7690 u104 104),(R u15 Z621 15)⟩,⟨Z1478,(R (R Z5054 u76 76) u124 124),Z1478,Z1478⟩,⟨(R u102 Z2389 102),Z6160,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3209,(R Z7113 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4307 u22 22) u86 86) u124 124),(R Z7798 u104 104),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),(R (R Z5323 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2571 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,(R Z7234 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3642,(R (R Z7501 u88 88) u92 92),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1023,Z4769,Z1023,Z1023⟩,⟨Z2104,(R Z5648 u124 124),Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z6618,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,Z7596,(R u1 Z411 1)⟩,⟨(R u90 Z1321 90),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u36 Z2257 36),Z5939,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3036 63),(R Z6955 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z691,(R (R Z4128 u22 22) u86 86),Z7732,Z691⟩,⟨Z1529,(R (R (R Z5086 u22 22) u86 86) u124 124),Z1529,Z1529⟩,⟨Z2476,Z6210,Z2476,Z2476⟩,⟨Z3227,Z7139,Z3227,Z3227⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4444 u106 106),(R Z7830 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1835 36),(R (R Z5360 u22 22) u86 86),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2624 113),Z6439,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,Z7262,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7310 u88 88),(R u65 Z20 65)⟩,⟨Z937,Z4634,Z937,Z937⟩,⟨(R u102 Z1956 102),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6494,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z258,Z3708,(R (R Z7524 u88 88) u104 104),Z258⟩,⟨Z1153,Z4802,Z1153,Z1153⟩,⟨Z2143,(R Z5750 u124 124),Z2143,Z2143⟩,⟨Z2881,Z6663,Z2881,Z2881⟩⟩,⟨⟨(R Z483 u26 26),Z3884,(R Z7648 u92 92),(R Z483 u26 26)⟩,⟨Z1364,(R (R Z4989 u76 76) u124 124),Z1364,Z1364⟩,⟨Z2338,Z6091,Z2338,Z2338⟩,⟨(R u63 Z3125 63),Z7029,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z720,(R (R Z4255 u22 22) u86 86),Z7758,Z720⟩,⟨Z1623,(R (R Z5205 u22 22) u86 86),Z1623,Z1623⟩,⟨(R u113 Z2526 113),Z6290,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7170,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3559,(R Z7401 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z4686 u124 124),Z970,Z970⟩,⟨Z1978,(R (R Z5416 u22 22) u86 86),Z1978,Z1978⟩,⟨(R u113 Z2744 113),Z6547,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,(R Z7542 u88 88),(R u15 Z308 15)⟩,⟨Z1191,Z4880,Z1191,Z1191⟩,⟨Z2212,Z5834,Z2212,Z2212⟩,⟨(R u49 Z2932 49),Z6698,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4034,(R Z7677 u92 92),(R u79 Z557 79)⟩,⟨Z1412,(R (R Z5038 u76 76) u106 106),Z1412,Z1412⟩,⟨Z2364,Z6135,Z2364,Z2364⟩,⟨Z3182,(R Z7090 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4290 u22 22) u86 86),(R Z7779 u104 104),(R u79 Z746 79)⟩,⟨Z1712,(R (R Z5296 u106 106) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6346,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R (R Z7208 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z7471 u104 104),(R u1 Z104 1)⟩,⟨(R u4 Z986 4),(R (R Z4744 u76 76) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u36 Z2036 36),Z5604,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u102 Z2791 102),Z6583,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u4 Z365 4),Z3817,(R Z7561 u88 88),(R u4 Z365 4)⟩,⟨(R u90 Z1264 90),(R Z4899 u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2245,Z5859,Z2245,Z2245⟩,⟨(R Z2988 u26 26),Z6900,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4100 u76 76),(R Z7698 u104 104),(R u79 Z646 79)⟩,⟨Z1494,(R Z5071 u124 124),Z1494,Z1494⟩,⟨Z2401,Z6170,Z2401,Z2401⟩,⟨Z3214,(R Z7121 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z764 15),Z4320,Z7804,(R u15 Z764 15)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R (R Z5340 u22 22) u86 86),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R u113 Z2575 113),(R Z6387 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,(R Z7241 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3665,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),Z4780,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,Z5693,Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R Z6635 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7622,(R u65 Z434 65)⟩,⟨(R u90 Z1331 90),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2261,Z6042,Z2261,Z2261⟩,⟨(R u127 Z3061 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z695,Z4144,Z7737,Z695⟩,⟨Z1536,Z5144,Z1536,Z1536⟩,⟨Z2492,Z6223,Z2492,Z2492⟩,⟨(R u63 Z3234 63),Z7151,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4460,Z7834,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1839 36),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2635 113),(R Z6455 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,(R Z7274 u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7321,(R u65 Z24 65)⟩,⟨Z948,(R Z4642 u124 124),Z948,Z948⟩,⟨(R u102 Z1960 102),(R (R Z5404 u22 22) u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2705 49),Z6518,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3719,(R Z7528 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,Z4835,Z1168,Z1168⟩,⟨Z2147,(R Z5820 u106 106),Z2147,Z2147⟩,⟨Z2896,Z6671,Z2896,Z2896⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z3985 u22 22) u86 86),(R (R Z7653 u92 92) u104 104),(R u90 Z502 90)⟩,⟨(R Z1388 u92 92),(R Z5008 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z6099,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z7041 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4263 u22 22) u86 86),Z7762,(R u15 Z726 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5211,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2530 113),Z6306,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z7176 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7422,(R u1 Z43 1)⟩,⟨Z974,Z4708,Z974,Z974⟩,⟨Z2001,Z5440,Z2001,Z2001⟩,⟨Z2755,Z6555,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R (R Z7548 u88 88) u104 104),(R u79 Z328 79)⟩,⟨Z1201,(R Z4884 u106 106),Z1201,Z1201⟩,⟨Z2223,(R Z5838 u106 106),Z2223,Z2223⟩,⟨(R u113 Z2947 113),Z6704,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u4 Z580 4),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7681 u92 92),(R u4 Z580 4)⟩,⟨(R Z1420 u26 26),(R Z5044 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2372 u38 38),Z6146,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3195,(R Z7094 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4298 u22 22) u86 86),Z7786,(R u79 Z750 79)⟩,⟨(R u36 Z1770 36),Z5309,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2547 49),(R Z6358 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R Z7213 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R (R Z7489 u88 88) u92 92),(R u65 Z129 65)⟩,⟨(R u4 Z990 4),(R Z4750 u76 76),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2040,Z5628,Z2040,Z2040⟩,⟨Z2806,Z6591,Z2806,Z2806⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3828,(R Z7565 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1271 90),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2249,Z5867,Z2249,Z2249⟩,⟨(R u90 Z2998 90),(R (R Z6947 u88 88) u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4108 u76 76),(R Z7716 u104 104),(R u79 Z658 79)⟩,⟨Z1499,(R (R Z5076 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6186 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3218,Z7128,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z768 15),Z4356,(R Z7822 u104 104),(R u15 Z768 15)⟩,⟨(R u36 (R u4 Z1827 4) 36),(R (R Z5348 u22 22) u86 86),(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨Z2594,(R Z6398 u88 88),Z2594,Z2594⟩,⟨Z3373,(R Z7250 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,(R (R Z7509 u88 88) u92 92),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),(R (R Z4784 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2128,Z5727,Z2128,Z2128⟩,⟨Z2855,(R Z6642 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z7632,(R u65 Z447 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6058,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3075,Z6987,Z3075,Z3075⟩⟩,⟨⟨Z704,(R Z4164 u106 106),Z7742,Z704⟩,⟨(R u90 Z1545 90),Z5178,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2502 u104 104),Z6234,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3241 63),(R Z7155 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z864,(R Z4486 u106 106),Z7844,Z864⟩,⟨(R Z1894 u38 38),(R (R Z5370 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2658,(R Z6471 u92 92),Z2658,Z2658⟩,⟨Z3458,Z7279,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z7287,(R u1 Z6 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4504,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1901 102),(R (R Z5393 u22 22) u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2669,(R Z6479 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z233 65),Z3694,(R Z7517 u88 88),(R u65 Z233 65)⟩,⟨Z1129,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1129,Z1129⟩,⟨Z2135,(R (R Z5736 u106 106) u124 124),Z2135,Z2135⟩,⟨Z2871,(R Z6647 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z460,Z3876,(R Z7640 u92 92),Z460⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z4963 u76 76),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2300,(R Z6074 u104 104),Z2300,Z2300⟩,⟨Z3092,(R Z7009 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z713,Z4188,(R Z7749 u104 104),Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5196 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6254,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z7161,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R Z7341 u92 92),(R u65 Z31 65)⟩,⟨Z960,(R Z4664 u106 106),Z960,Z960⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5409 u22 22) u86 86),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2727 113),Z6534,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3739,(R Z7534 u88 88),Z284⟩,⟨(R Z1179 u88 88),Z4855,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2152,(R Z5826 u124 124),Z2152,Z2152⟩,⟨(R (R Z2910 u88 88) u104 104),Z6685,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,(R (R Z7668 u92 92) u104 104),(R u15 Z518 15)⟩,⟨Z1399,(R Z5031 u76 76),Z1399,Z1399⟩,⟨Z2351,(R Z6115 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z7052,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4271 u22 22) u86 86),Z7768,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5261 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6323 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z7188 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7445,(R u65 Z68 65)⟩,⟨Z979,(R Z4722 u124 124),Z979,Z979⟩,⟨Z2022,Z5502,Z2022,Z2022⟩,⟨(R (R Z2777 u22 22) u38 38),Z6563,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R Z7554 u88 88),(R u79 Z341 79)⟩,⟨(R Z1208 u22 22),Z4889,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2237,(R Z5847 u106 106),Z2237,Z2237⟩,⟨(R u113 Z2958 113),Z6710,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,(R Z4074 u76 76),(R Z7686 u92 92),Z618⟩,⟨Z1465,(R Z5050 u76 76),Z1465,Z1465⟩,⟨(R u102 Z2383 102),Z6155,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3200,(R Z7110 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4303 u22 22) u86 86),Z7792,(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2568 113),(R Z6370 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,(R (R Z7231 u92 92) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3637,(R Z7497 u88 88),(R u4 Z158 4)⟩,⟨(R (R Z1020 u68 68) u92 92),Z4763,(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨(R Z2054 u38 38),Z5644,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6603 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3842,(R Z7577 u92 92),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1287,(R Z4926 u76 76),Z1287,Z1287⟩,⟨Z2254,(R Z5907 u92 92),Z2254,Z2254⟩,⟨(R u63 Z3023 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z688,(R (R Z4125 u22 22) u86 86),Z7728,Z688⟩,⟨Z1516,(R (R Z5083 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,⟨Z3224,Z7133,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z793 79),Z4422,(R Z7827 u104 104),(R u79 Z793 79)⟩,⟨(R u36 Z1832 36),(R (R Z5355 u22 22) u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2621 113),Z6426,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7256,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,Z7296,(R u1 Z14 1)⟩,⟨Z917,(R Z4624 u106 106),Z917,Z917⟩,⟨Z1912,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1912,Z1912⟩,⟨(R Z2695 u124 124),(R Z6484 u92 92),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z244,Z3701,(R Z7521 u88 88),Z244⟩,⟨Z1136,(R (R (R Z4797 u22 22) u86 86) u124 124),Z1136,Z1136⟩,⟨Z2140,Z5747,Z2140,Z2140⟩,⟨Z2878,Z6658,Z2878,Z2878⟩⟩,⟨⟨Z472,Z3881,(R (R Z7645 u92 92) u104 104),Z472⟩,⟨Z1350,(R Z4986 u76 76),Z1350,Z1350⟩,⟨Z2326,Z6083,Z2326,Z2326⟩,⟨Z3096,(R Z7020 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z717,(R (R Z4192 u22 22) u86 86),(R Z7753 u104 104),Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5202 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6267 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z7167,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3553,Z7389,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4680,Z966,Z966⟩,⟨(R u102 Z1975 102),(R (R (R Z5413 u22 22) u86 86) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2738 113),(R Z6542 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3747,(R (R Z7539 u88 88) u104 104),(R Z294 u86 86)⟩,⟨Z1188,Z4877,Z1188,Z1188⟩,⟨Z2156,Z5831,Z2156,Z2156⟩,⟨(R u49 Z2920 49),Z6692,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4024 u106 106),(R (R Z7672 u92 92) u104 104),(R u79 Z551 79)⟩,⟨Z1403,(R Z5035 u76 76),Z1403,Z1403⟩,⟨Z2358,Z6130,Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7085 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7776 u104 104),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5288,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6338,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z7205 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z7454 u104 104),Z88⟩,⟨Z983,(R Z4738 u76 76),Z983,Z983⟩,⟨(R Z2028 u104 104),Z5600,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2782 102),(R Z6574 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z353,Z3810,(R Z7558 u88 88),Z353⟩,⟨(R Z1259 u26 26),(R Z4896 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨Z2976,(R Z6889 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z622 15),(R Z4092 u76 76),Z7693,(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5057 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2390,Z6162,Z2390,Z2390⟩,⟨Z3210,(R Z7115 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4308 u22 22) u86 86) u124 124),(R Z7800 u104 104),(R u15 Z761 15)⟩,⟨Z1817,(R (R Z5324 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2572 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,(R Z7235 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3651,(R (R Z7502 u88 88) u92 92),(R u4 Z162 4)⟩,⟨Z1037,Z4771,Z1037,Z1037⟩,⟨Z2105,(R Z5650 u124 124),Z2105,Z2105⟩,⟨(R u127 Z2840 127),Z6619,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3849,Z7604,(R u1 Z414 1)⟩,⟨(R u90 Z1322 90),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2258,Z6030,Z2258,Z2258⟩,⟨(R u63 Z3037 63),(R Z6956 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z692,Z4138,(R Z7734 u104 104),Z692⟩,⟨Z1530,(R (R Z5087 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2477,Z6215,Z2477,Z2477⟩,⟨Z3228,Z7143,Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4452,(R Z7831 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 (R u4 Z1836 4) 36),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,Z7264,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R (R Z7313 u88 88) u104 104),(R u65 Z21 65)⟩,⟨Z939,Z4636,Z939,Z939⟩,⟨(R u102 Z1957 102),(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6506 u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R Z269 u38 38),Z3710,(R Z7525 u88 88),(R Z269 u38 38)⟩,⟨Z1154,Z4810,Z1154,Z1154⟩,⟨Z2144,(R Z5817 u106 106),Z2144,Z2144⟩,⟨Z2883,Z6664,Z2883,Z2883⟩⟩,⟨⟨(R Z484 u26 26),Z3885,(R Z7649 u92 92),(R Z484 u26 26)⟩,⟨Z1366,(R Z4997 u76 76),Z1366,Z1366⟩,⟨Z2340,Z6092,Z2340,Z2340⟩,⟨(R u63 Z3126 63),Z7030,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z721,(R (R Z4256 u22 22) u86 86),Z7759,Z721⟩,⟨Z1629,(R (R (R Z5206 u22 22) u86 86) u124 124),Z1629,Z1629⟩,⟨(R u113 Z2527 113),(R Z6294 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z7171,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R (R Z7404 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z971,Z4692,Z971,Z971⟩,⟨Z1980,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1980,Z1980⟩,⟨(R u113 Z2745 113),Z6550,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,(R Z7543 u88 88),(R u15 Z309 15)⟩,⟨Z1192,(R Z4881 u124 124),Z1192,Z1192⟩,⟨Z2214,(R Z5835 u124 124),Z2214,Z2214⟩,⟨(R u113 Z2940 113),Z6699,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u4 Z573 4),Z4038,(R Z7678 u92 92),(R u4 Z573 4)⟩,⟨Z1413,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1413,Z1413⟩,⟨Z2367,Z6138,Z2367,Z2367⟩,⟨Z3185,(R Z7091 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4294 u22 22) u86 86),(R Z7780 u104 104),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),(R Z5297 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),(R Z6350 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z7210 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7472 u104 104),(R u65 Z126 65)⟩,⟨(R u4 Z987 4),(R Z4746 u76 76),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u36 Z2037 36),Z5605,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u102 Z2793 102),Z6584,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u4 Z366 4),Z3823,(R Z7562 u88 88),(R u4 Z366 4)⟩,⟨(R u90 Z1265 90),Z4900,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2246,Z5863,Z2246,Z2246⟩,⟨(R Z2989 u26 26),(R Z6903 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4102 u76 76),(R Z7712 u104 104),(R u79 Z647 79)⟩,⟨Z1495,Z5072,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6174,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,Z7125,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z765 15),Z4340,Z7810,(R u15 Z765 15)⟩,⟨(R u36 Z1823 36),(R (R Z5341 u22 22) u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2576 113),(R Z6390 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3352,Z7246,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3666,(R (R Z7506 u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z1063,Z4781,Z1063,Z1063⟩,⟨Z2121,Z5699,Z2121,Z2121⟩,⟨(R u127 Z2849 127),(R Z6636 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,Z7629,(R u65 Z437 65)⟩,⟨(R u90 Z1332 90),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u36 Z2262 36),(R Z6046 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3062 127),(R Z6977 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z696,Z4158,Z7738,Z696⟩,⟨(R u90 Z1538 90),Z5167,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2493,Z6226,Z2493,Z2493⟩,⟨(R u63 Z3235 63),(R Z7152 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4468,Z7836,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5367 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R (R Z6466 u92 92) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R Z7275 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,Z7331,(R u65 Z25 65)⟩,⟨Z949,Z4648,Z949,Z949⟩,⟨(R u102 Z1967 102),(R (R Z5405 u22 22) u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2706 49),Z6519,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3721,(R Z7529 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1171,(R Z4836 u124 124),Z1171,Z1171⟩,⟨Z2148,(R (R Z5821 u106 106) u124 124),Z2148,Z2148⟩,⟨(R Z2906 u104 104),Z6675,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z3986 u22 22) u86 86),(R Z7655 u92 92),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1389 u92 92),(R Z5009 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z6102,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z7043,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4264 u22 22) u86 86),Z7764,(R u15 Z727 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5219,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2531 113),Z6310,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z7178,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R (R Z7427 u92 92) u104 104),(R u1 Z44 1)⟩,⟨Z975,Z4710,Z975,Z975⟩,⟨Z2002,Z5451,Z2002,Z2002⟩,⟨Z2764,Z6558,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R (R Z7549 u88 88) u104 104),(R u79 Z331 79)⟩,⟨Z1202,(R Z4885 u106 106),Z1202,Z1202⟩,⟨Z2224,(R Z5839 u106 106),Z2224,Z2224⟩,⟨(R u113 Z2952 113),Z6705,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z581,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7682 u92 92),Z581⟩,⟨Z1447,(R (R Z5045 u76 76) u124 124),Z1447,Z1447⟩,⟨(R u102 Z2376 102),Z6147,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3196,Z7101,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4299 u22 22) u86 86),Z7787,(R u79 Z751 79)⟩,⟨Z1783,(R (R Z5314 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2548 49),(R Z6359 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),(R Z7214 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7490 u88 88),(R u65 Z130 65)⟩,⟨Z1000,Z4751,Z1000,Z1000⟩,⟨(R u36 Z2047 36),Z5629,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2808 63),Z6594,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3829,(R Z7566 u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨Z1273,(R Z4910 u76 76),Z1273,Z1273⟩,⟨(R u36 Z2250 36),(R Z5868 u124 124),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u90 Z3009 90),(R Z6948 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4110 u76 76),(R Z7717 u104 104),(R u79 Z659 79)⟩,⟨Z1500,(R (R Z5077 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6190,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,Z7129,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z786 79),Z4357,(R Z7823 u104 104),(R u79 Z786 79)⟩,⟨(R u36 (R u4 Z1828 4) 36),(R (R Z5349 u22 22) u86 86),(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R u49 Z2597 49),(R Z6402 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z7251,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3684,(R (R Z7510 u88 88) u92 92),(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),(R (R Z4786 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2130 u106 106),Z5728,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2859,(R Z6643 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R Z7633 u92 92),(R u65 Z450 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),Z6062,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3085,Z6989,Z3085,Z3085⟩⟩,⟨⟨Z705,Z4170,Z7743,Z705⟩,⟨(R Z1550 u86 86),(R Z5185 u124 124),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2504 u104 104),(R Z6238 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3242 63),(R Z7156 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4494,Z7845,(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1896 u38 38),(R (R (R Z5371 u22 22) u86 86) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6473 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3460,Z7282,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7289,(R u1 Z8 1)⟩,⟨(R u90 Z904 90),Z4510,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1905 102),(R (R Z5394 u22 22) u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2680,(R Z6481 u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z237 65),Z3696,(R Z7518 u88 88),(R u65 Z237 65)⟩,⟨Z1130,(R (R Z4794 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2137,Z5738,Z2137,Z2137⟩,⟨Z2872,(R Z6650 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z463,Z3878,(R Z7641 u92 92),Z463⟩,⟨Z1341,(R Z4980 u76 76),Z1341,Z1341⟩,⟨Z2312,(R Z6075 u104 104),Z2312,Z2312⟩,⟨Z3093,(R Z7017 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z714,(R (R Z4189 u22 22) u86 86),(R Z7750 u104 104),Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5197 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2512 49),Z6255,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3251 127),Z7162,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7342 u92 92),(R u65 Z32 65)⟩,⟨Z961,(R (R Z4668 u106 106) u124 124),Z961,Z961⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z5410 u22 22) u86 86) u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2731 113),Z6535,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3742,(R Z7535 u88 88),(R u102 Z286 102)⟩,⟨(R Z1180 u88 88),Z4856,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,Z5827,Z2153,Z2153⟩,⟨(R (R Z2911 u88 88) u104 104),Z6687,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z4004,(R (R Z7669 u92 92) u104 104),(R u15 Z519 15)⟩,⟨Z1400,(R Z5032 u76 76),Z1400,Z1400⟩,⟨Z2352,Z6118,Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z7081,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4272 u22 22) u86 86),Z7770,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5263,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6326,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),Z7192,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z7446 u104 104),(R u65 Z69 65)⟩,⟨(R u4 Z980 4),Z4728,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2024 u104 104),Z5587,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6566,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R Z7555 u88 88),(R u79 Z343 79)⟩,⟨Z1235,Z4890,Z1235,Z1235⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨Z2961,Z6711,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z619 15),(R Z4076 u76 76),(R Z7687 u92 92),(R u15 Z619 15)⟩,⟨Z1470,(R Z5051 u76 76),Z1470,Z1470⟩,⟨Z2384,Z6158,Z2384,Z2384⟩,⟨Z3201,(R (R Z7111 u92 92) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z758,(R (R (R Z4305 u22 22) u86 86) u124 124),Z7793,Z758⟩,⟨(R Z1813 u100 100),(R (R Z5321 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),(R Z6371 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3322,(R Z7232 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3639,(R Z7499 u88 88),(R u36 (R u4 Z159 4) 36)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z4767,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2083,(R Z5645 u124 124),Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z6611,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3845,Z7587,Z406⟩,⟨(R u90 Z1319 90),(R (R Z4930 u76 76) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2255,Z5915,Z2255,Z2255⟩,⟨(R u63 Z3024 63),(R Z6953 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,(R (R Z4126 u22 22) u86 86),Z7729,Z689⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5084 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2465,(R Z6206 u104 104),Z2465,Z2465⟩,⟨Z3225,Z7136,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z794 79),Z4428,(R Z7828 u104 104),(R u79 Z794 79)⟩,⟨(R u36 (R u4 Z1833 4) 36),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨(R u113 Z2622 113),Z6431,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R Z7258 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R Z7308 u88 88) u92 92),(R u1 Z18 1)⟩,⟨Z922,Z4628,Z922,Z922⟩,⟨Z1923,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1923,Z1923⟩,⟨(R Z2696 u100 100),(R Z6486 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z247,Z3703,(R Z7522 u88 88),Z247⟩,⟨Z1141,(R (R Z4798 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2141,(R Z5748 u124 124),Z2141,Z2141⟩,⟨Z2879,Z6659,Z2879,Z2879⟩⟩,⟨⟨(R Z480 u26 26),Z3882,(R Z7646 u92 92),(R Z480 u26 26)⟩,⟨Z1355,(R Z4987 u76 76),Z1355,Z1355⟩,⟨Z2327,Z6086,Z2327,Z2327⟩,⟨Z3097,(R Z7021 u104 104),Z3097,Z3097⟩⟩,⟨⟨Z718,(R (R Z4253 u22 22) u86 86),Z7754,Z718⟩,⟨Z1606,(R (R Z5203 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6278,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z7168,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3555,(R (R Z7399 u88 88) u92 92),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z4682,Z967,Z967⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5414 u22 22) u86 86),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2739 113),(R Z6543 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3749,(R Z7540 u88 88),Z300⟩,⟨Z1189,Z4878,Z1189,Z1189⟩,⟨Z2159,Z5832,Z2159,Z2159⟩,⟨(R u49 Z2921 49),Z6694,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4028,(R Z7673 u92 92),(R u79 Z555 79)⟩,⟨Z1404,(R (R Z5036 u76 76) u106 106),Z1404,Z1404⟩,⟨Z2360,Z6131,Z2360,Z2360⟩,⟨Z3175,(R (R Z7088 u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z7777 u104 104),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5289,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6339,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z7206 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3602,(R Z7461 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R Z4740 u76 76),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2029,(R Z5601 u106 106),Z2029,Z2029⟩,⟨(R u102 Z2787 102),(R Z6575 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u4 Z354 4),Z3813,(R Z7559 u88 88),(R u4 Z354 4)⟩,⟨(R Z1260 u26 26),Z4897,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2243,Z5857,Z2243,Z2243⟩,⟨Z2977,(R Z6894 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4096 u76 76) u106 106),Z7695,(R u15 Z634 15)⟩,⟨Z1482,(R Z5066 u106 106),Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6166,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3211,(R Z7116 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4310 u22 22) u86 86),(R Z7801 u104 104),(R u15 Z762 15)⟩,⟨(R u36 Z1819 36),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2573 113),(R Z6378 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,(R Z7236 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z194,Z3652,(R (R Z7503 u88 88) u92 92),Z194⟩,⟨(R Z1045 u22 22),Z4773,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2107,(R Z5680 u106 106),Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6627,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,Z7611,(R u1 Z415 1)⟩,⟨(R u90 Z1323 90),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u36 Z2259 36),Z6034,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3056 127),(R Z6957 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z693,Z4140,Z7735,Z693⟩,⟨(R u90 Z1532 90),Z5115,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2478,Z6218,Z2478,Z2478⟩,⟨Z3229,Z7144,Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4456,(R Z7832 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 (R u4 Z1837 4) 36),(R (R Z5362 u22 22) u86 86),(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨(R u113 Z2633 113),(R Z6450 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,Z7267,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7315 u88 88),(R u65 Z22 65)⟩,⟨Z940,Z4638,Z940,Z940⟩,⟨(R u102 Z1958 102),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2700,(R Z6507 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3716,(R Z7526 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1155,Z4827,Z1155,Z1155⟩,⟨Z2145,(R Z5818 u106 106),Z2145,Z2145⟩,⟨Z2884,Z6666,Z2884,Z2884⟩⟩,⟨⟨(R Z485 u26 26),Z3886,(R Z7650 u92 92),(R Z485 u26 26)⟩,⟨Z1381,(R Z5004 u76 76),Z1381,Z1381⟩,⟨Z2342,Z6094,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z7031,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z722,(R (R Z4261 u22 22) u86 86),Z7760,Z722⟩,⟨Z1630,(R (R Z5207 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u113 Z2528 113),Z6298,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z7172,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,(R Z7408 u88 88),(R u1 Z41 1)⟩,⟨Z972,Z4696,Z972,Z972⟩,⟨Z1989,Z5432,Z1989,Z1989⟩,⟨Z2750,Z6551,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R (R Z7546 u88 88) u104 104),(R u15 Z314 15)⟩,⟨Z1199,Z4882,Z1199,Z1199⟩,⟨Z2217,Z5836,Z2217,Z2217⟩,⟨(R u113 Z2943 113),Z6702,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u4 Z576 4),Z4048,(R Z7679 u92 92),(R u4 Z576 4)⟩,⟨Z1414,(R Z5042 u76 76),Z1414,Z1414⟩,⟨(R Z2369 u38 38),(R Z6142 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3186,(R Z7092 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4296 u22 22) u86 86),(R Z7781 u104 104),(R u79 Z748 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5305 u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2545 49),(R (R Z6354 u88 88) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),(R Z7211 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7478,(R u65 Z127 65)⟩,⟨Z988,(R Z4747 u76 76),Z988,Z988⟩,⟨Z2038,(R Z5606 u124 124),Z2038,Z2038⟩,⟨(R u102 Z2796 102),Z6587,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z369,Z3826,(R Z7563 u88 88),Z369⟩,⟨(R u90 Z1267 90),(R Z4901 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2247 36),(R Z5864 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z2990 u26 26),(R Z6910 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4104 u76 76),(R Z7714 u104 104),(R u79 Z648 79)⟩,⟨Z1496,(R (R Z5073 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6178 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3216,Z7126,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z766 15),(R Z4344 u106 106),Z7814,(R u15 Z766 15)⟩,⟨(R u36 Z1824 36),(R (R Z5344 u22 22) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2577 113),(R Z6394 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3357,Z7247,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3668,(R (R Z7507 u88 88) u92 92),(R u1 Z206 1)⟩,⟨Z1064,(R Z4782 u124 124),Z1064,Z1064⟩,⟨Z2122,(R Z5725 u106 106),Z2122,Z2122⟩,⟨(R u127 Z2850 127),(R Z6638 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7630,(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6050,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u127 Z3063 127),(R Z6979 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z697,Z4160,Z7740,Z697⟩,⟨(R u90 Z1539 90),Z5169,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2496,Z6230,Z2496,Z2496⟩,⟨(R u63 Z3237 63),(R Z7153 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4470,Z7838,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),(R (R Z5368 u22 22) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2647,(R (R Z6467 u92 92) u104 104),Z2647,Z2647⟩,⟨Z3455,(R Z7276 u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R (R Z7336 u92 92) u104 104),(R u65 Z26 65)⟩,⟨Z950,(R Z4652 u106 106),Z950,Z950⟩,⟨(R u102 Z1968 102),(R (R (R Z5406 u22 22) u86 86) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2707 49),Z6522,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3724,(R Z7530 u88 88),Z275⟩,⟨Z1174,Z4851,Z1174,Z1174⟩,⟨Z2149,(R Z5822 u106 106),Z2149,Z2149⟩,⟨(R Z2907 u88 88),Z6679,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z512,(R (R Z3987 u22 22) u86 86),(R Z7657 u92 92),Z512⟩,⟨(R Z1390 u92 92),(R (R Z5010 u76 76) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z7046 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4266 u22 22) u86 86),Z7765,(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),Z5236,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2532 113),Z6314,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z7181 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7429 u92 92),(R u1 Z45 1)⟩,⟨(R u4 Z976 4),Z4712,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2003,Z5453,Z2003,Z2003⟩,⟨(R Z2774 u38 38),Z6559,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R (R Z7550 u88 88) u104 104),(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),(R Z4886 u106 106),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2230,(R (R Z5841 u106 106) u124 124),Z2230,Z2230⟩,⟨(R u113 Z2953 113),Z6706,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u4 Z582 4),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7683 u92 92),(R u4 Z582 4)⟩,⟨Z1452,(R Z5047 u76 76),Z1452,Z1452⟩,⟨Z2377,Z6150,Z2377,Z2377⟩,⟨Z3197,Z7106,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4300 u22 22) u86 86),Z7788,(R u79 Z752 79)⟩,⟨Z1791,(R (R Z5315 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2549 49),(R Z6362 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3316 u124 124),(R Z7227 u92 92),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3620,(R Z7491 u88 88),(R Z139 u68 68)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R Z4752 u22 22) u86 86),(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R u36 Z2048 36),(R Z5630 u124 124),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2811 63),Z6597,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3830,(R Z7568 u92 92),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1274,(R Z4917 u76 76),Z1274,Z1274⟩,⟨(R u36 Z2251 36),Z5870,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6949 u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4114 u76 76) u124 124),Z7721,(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5080 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6194,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,(R Z7130 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z787 79),Z4359,(R Z7824 u104 104),(R u79 Z787 79)⟩,⟨(R u36 Z1829 36),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2598 49),Z6406,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z7252,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3686,(R (R Z7511 u88 88) u92 92),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),(R (R Z4787 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2131 u106 106),Z5729,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2860,(R Z6644 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R Z7637 u92 92),(R u65 Z452 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R (R Z4951 u22 22) u76 76) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6063,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3086,(R Z6994 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z708,Z4172,Z7744,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5186,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u104 104),Z6242,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3247 63),(R Z7157 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4496,Z7847,(R (R Z886 u22 22) u26 26)⟩,⟨Z1897,(R (R Z5372 u22 22) u86 86),Z1897,Z1897⟩,⟨Z2665,(R Z6474 u92 92),Z2665,Z2665⟩,⟨Z3465,Z7283,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34561 ok34561)
