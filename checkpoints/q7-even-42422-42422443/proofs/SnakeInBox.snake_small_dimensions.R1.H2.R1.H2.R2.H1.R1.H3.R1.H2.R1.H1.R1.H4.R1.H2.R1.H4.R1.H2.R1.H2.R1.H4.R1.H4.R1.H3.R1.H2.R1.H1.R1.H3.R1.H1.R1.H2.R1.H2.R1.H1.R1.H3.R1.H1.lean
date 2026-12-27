import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 1098989367538040844) (lf 57349)) (node (lf 88859811120685952419553314) (lf 136350381572192) (lf 111063023042628) (lf 88859811120685952419553314)) (node (lf 120410416439435) (lf 9150539916047970631720) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 860280998322323492) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174032212100) (lf 3539325) (lf 9003001981259928535060) (lf 79174032212100)) (node (lf 33538393350157) (lf 1080943082922901520) (lf 945866979670638666) (lf 33538393350157)) (node (lf 64327135043605) (lf 9150512896649229615148) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 127556167467076) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 878301993364799516) (lf 846767993437683750) (lf 46732801187861)) (node (lf 64324987297813) (lf 113256140750872) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820701) (lf 6443040820) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719037) (lf 8560054936911655288840) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 846764701413228692) (lf 13086818350) (lf 103366441533488) (lf 846764701413228692)) (node (lf 8389107765) (lf 1134992876326420508) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 981902372954128470) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 891802890870751244) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3424599) (lf 747678905225494548) (lf 1335443)) (node (lf 57727112241161) (lf 1134986279256260624) (lf 1098993770148298834) (lf 57727112241161)) (node (lf 7315431437) (lf 94562832203820) (lf 7315431437) (lf 7315431437)) (node (lf 7986896947) (lf 105014769352746) (lf 7986896947) (lf 7986896947))) (node (node (lf 909820593553129611) (lf 89619861766160) (lf 765702103854563364) (lf 909820593553129611)) (node (lf 61026184060967) (lf 85764994203672) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 9150666019036560490540) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1098993770618060882) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 107213658374184) (lf 7453331373773036159014) (lf 5838921751)) (node (lf 101717107859607) (lf 756690504137375772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 119853210615860) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 9002812823478508863496) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 138549404860468) (lf 111055641018416) (lf 1564833)) (node (lf 1564859) (lf 9150666010240467468316) (lf 1564859) (lf 1564859)) (node (lf 66527500509225) (lf 105012487815176) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 93463052107788) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 7305712375291212873748) (lf 11074183301)) (node (lf 1044936279962468516) (lf 774698303832293392) (lf 9002920938456868274236) (lf 1044936279962468516)) (node (lf 16107815056) (lf 1080958476085526572) (lf 16107815056) (lf 16107815056)) (node (lf 68727329415221) (lf 12818677808) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 927820697673220230) (lf 1116982327450206224) (lf 801730900873592868) (lf 927820697673220230)) (node (lf 3288703017) (lf 819749693805658136) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 102261024309294) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 909801896485683208) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 107213926858796) (lf 1044926380263669798) (lf 6107144219)) (node (lf 1531963) (lf 8855211860285916020764) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 1116992771199860790) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 909801896486141960) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 1080971125435793466) (lf 120953527566384) (lf 6509830169)) (node (lf 5704851525) (lf 819747494782418984) (lf 5704851525) (lf 5704851525)) (node (lf 1080992019110461608) (lf 93464864047116) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 97863783038988) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 891794094777991188) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 963849490866225168) (lf 1044950569250865220) (lf 8633913990596238000266)) (node (lf 133605361344659) (lf 8043618180232095678508) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205973) (lf 127556168122472) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570453523) (lf 117658683621400) (lf 90167201792036) (lf 5570453523)) (node (lf 133603213631667) (lf 117653515911192) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321755) (lf 131948912312366) (lf 6510321755) (lf 6510321755)) (node (lf 68727732019261) (lf 6567779555349635563528) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 1080958476085461027) (lf 846770192997908522) (lf 33537050976269)) (node (lf 138001260044443) (lf 963856087936040988) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 119853210615880) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 1098953083654602760) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 1135020366734786638) (lf 97863783186482) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 1134999473396023336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194661) (lf 115455096930316) (lf 7584194661) (lf 7584194661)) (node (lf 3350935) (lf 108856349327372) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 127550597431308) (lf 1106053)) (node (lf 127005875314855) (lf 1117024662070427760) (lf 12348915780) (lf 127005875314855)) (node (lf 981897982089117834) (lf 8855419032465845207080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722695729) (lf 105014366863396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 92368641532036) (lf 3539327) (lf 747687701318516772) (lf 92368641532036)) (node (lf 59927477723173) (lf 9298113855443775946768) (lf 990907373990936658) (lf 59927477723173)) (node (lf 12544308438262509764628) (lf 8855392013067104190508) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880247) (lf 134153237332036) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237060) (lf 963877533110681628) (lf 91266713255974) (lf 83418980840616371656237060)) (node (lf 11363716796102272647188) (lf 119853210615832) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733455517) (lf 963883575726948404) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606975676) (lf 74771354484744) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 990895282651873428) (lf 131954482479150) (lf 115461069619248) (lf 990895282651873428)) (node (lf 33538661785629) (lf 8043735265026314502172) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 1135026961187078234) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 90167201529868) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3391835) (lf 801722100888240148) (lf 872488965)) (node (lf 57727649128457) (lf 702640711539064848) (lf 127555697737832) (lf 57727649128457)) (node (lf 12322920488879339945998) (lf 94564442816556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 93464864260138) (lf 16846332147) (lf 16846332147))) (node (node (lf 3020038157) (lf 837759150552727568) (lf 90164517273636) (lf 3020038157)) (node (lf 11142328842871013457934) (lf 85768349646872) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14430134471) (lf 102258474123310) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 127550597431391) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 927848736896958504) (lf 909818389160558630) (lf 14429642887)) (node (lf 135801968418983) (lf 756690505747988508) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 131948912312372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 909828288926007304) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 927848737836482614) (lf 7248314416) (lf 1826971)) (node (lf 175930450870320) (lf 6715389554328785485864) (lf 175930450870320) (lf 175930450870320)) (node (lf 108807751456828358694338600) (lf 945860934235734024) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 97859890708492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 846777894948012052) (lf 2617319431)) (node (lf 1044936279962452104) (lf 774698305577123856) (lf 909835981346619460) (lf 1044936279962452104)) (node (lf 63227757748243) (lf 819749695013699628) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528305913909) (lf 122607492431922) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035244958226898321416) (lf 107212852920344) (lf 891813892295540772) (lf 10035244958226898321416)) (node (lf 3288670225) (lf 954857684640038936) (lf 3288670225) (lf 3288670225)) (node (lf 104576584825607806998102042) (lf 131948912115758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255135803) (lf 74774038544392) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 878304193461829676) (lf 101166478655530) (lf 10537361555)) (node (lf 67623924949035) (lf 837755296490569756) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 1135009369000837178) (lf 1892515) (lf 1892515)) (node (lf 1056889) (lf 74774039003144) (lf 1056889) (lf 1056889))) (node (node (lf 10805813393) (lf 117660831105096) (lf 846777896961278002) (lf 10805813393)) (node (lf 56630151028807) (lf 92365419561000) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 12819300364) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 108863999754252) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 1044916484390289428) (lf 22541666164741)) (node (lf 33538393350187) (lf 1134986279256440848) (lf 120953527566404) (lf 33538393350187)) (node (lf 8929206032956583854226) (lf 9297996777246626889772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 134153237889140) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161191059) (lf 131952334995480) (lf 891802893421166628) (lf 14161191059)) (node (lf 1089971177395601554) (lf 136347495284760) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605909) (lf 1135039055815114798) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 7748371176069194350600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85835946946058649289785356) (lf 1116987273641295907) (lf 891806189405896746) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 1116978477548339228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 1135039055815114824) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 846758097832804364) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 981902379597906006) (lf 909824988512075826) (lf 125905692598437)) (node (lf 40136939708425) (lf 837761894499958824) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501029) (lf 127550328922124) (lf 8389501029) (lf 8389501029)) (node (lf 3473729) (lf 127550328700940) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 6567779561946705330196) (lf 1597573)) (node (lf 8486322021408760414342) (lf 702640708586242064) (lf 990900782021443654) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 1116985074618466344) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323242032) (lf 945860936114782244) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5033287691) (lf 107212047581200) (lf 7453232293481722200100) (lf 5033287691)) (node (lf 103365704237220) (lf 9298140877041540218896) (lf 1099005860212736104) (lf 103365704237220)) (node (lf 134705007206611) (lf 8855401020266358947884) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 990900782491205702) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558702747794) (lf 1080971123422527516) (lf 801732000385220646) (lf 116558702747794)) (node (lf 65424633258023) (lf 138546787385368) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510666338460) (lf 981901273039798324) (lf 121510666338460) (lf 121510666338460)) (node (lf 1153060609204125884) (lf 990866690986606600) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270351) (lf 102265520603188) (lf 134152767569968) (lf 270351)) (node (lf 139100906021037) (lf 963856088607408156) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781927) (lf 12818571276) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 846767993437601804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 909808493555744788) (lf 1409392645)) (node (lf 101716168335497) (lf 756683905322778640) (lf 909830483788464188) (lf 101716168335497)) (node (lf 13893197967) (lf 819749693805723692) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 1098983323848310826) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 1044925280483147812) (lf 3154255887)) (node (lf 3288719405) (lf 774711497837576216) (lf 3288719405) (lf 3288719405)) (node (lf 14430036119) (lf 119852807651374) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283577) (lf 666607512983797768) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330320810210796666888) (lf 92369916264488) (lf 1098969576328691750) (lf 10330320810210796666888)) (node (lf 9076653868811560468630) (lf 774704900902060060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1135039055815114804) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 101164197445640) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 1080971125167358006) (lf 108858899480624) (lf 8191210140627507527822)) (node (lf 1597507) (lf 7822194198753371848744) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 1098983321566609416) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 108856349163532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 990893083024130068) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 8855211853688846254096) (lf 108858899480644) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 8043600165833586163756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 97863783407666) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956873) (lf 107213926793240) (lf 846766894463025188) (lf 9731956873)) (node (lf 1466419) (lf 1080958476085461016) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 981901273039798318) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 6936642379230459625480) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 927848737165393964) (lf 93465736511530) (lf 12550627475)) (node (lf 103916399648939) (lf 1080949679992455196) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 981886979791339578) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 891787500258377736) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 131954482479176) (lf 846774591044419634) (lf 352291)) (node (lf 98531217785703672605851654) (lf 819747494782468136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 103360468844556) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 127555697704972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 891794097328144404) (lf 40134926016521)) (node (lf 24741897609229) (lf 79171280076816) (lf 134148204101700) (lf 24741897609229)) (node (lf 64327672045651) (lf 981879282807144492) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 103361341546556) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 138551552344088) (lf 909817291930681380) (lf 14161240211)) (node (lf 33538661834773) (lf 6442876952) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605853) (lf 1080963973643681844) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 747672308155727880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 1135001675037114412) (lf 93465736675370) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 837755297430192156) (lf 4094124077) (lf 4094124077)) (node (lf 15638241445) (lf 1117005965339394126) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 81371108376588) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284316102818) (lf 1135024766928781398) (lf 9003056040948131495986) (lf 1026915284316102818)) (node (lf 1477237857281687560) (lf 927833887450136616) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584211023) (lf 134148203995148) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 990900775847247884) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 7305649324896429572116) (lf 1597575)) (node (lf 22542605918217) (lf 79169669234704) (lf 990902981044699210) (lf 22542605918217)) (node (lf 6241738765) (lf 9298275998224501112872) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541480) (lf 105014501081126) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624270987) (lf 774698303698001936) (lf 765702099828031524) (lf 13624270987)) (node (lf 103365704237220) (lf 9298239956233342550032) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832803989) (lf 9298140892434703007788) (lf 14832803989) (lf 14832803989)) (node (lf 1693423836756623476) (lf 111063493083210) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1237015) (lf 774711497837576227) (lf 990893084232089638) (lf 1237015)) (node (lf 1396180759362191382) (lf 756690502392545308) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 778331) (lf 1135023662652096564) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 6936777487219280986120) (lf 1007735) (lf 1007735))) (node (node (lf 10551960966120767406094) (lf 119859854393396) (lf 1044938474622779440) (lf 10551960966120767406094)) (node (lf 138551150198956) (lf 9298140883638609985564) (lf 138551150198956) (lf 138551150198956)) (node (lf 66527500738633) (lf 860277697908342792) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522845) (lf 1098969576328445964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 1098959680723877908) (lf 4630683653)) (node (lf 128105521160357) (lf 756683908678221840) (lf 1098981670956597308) (lf 128105521160357)) (node (lf 8781650092016033906830) (lf 954857684640104492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 103360468844592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 89619862126608) (lf 6936777502612443775012) (lf 9731956871)) (node (lf 26941189333009) (lf 92365419511832) (lf 26941189333009) (lf 26941189333009)) (node (lf 1753300) (lf 138546787024942) (lf 1753300) (lf 1753300)) (node (lf 17249018089) (lf 101164196659208) (lf 17249018089) (lf 17249018089))) (node (node (lf 1261025489527685128) (lf 1134999476013858856) (lf 909818391442309158) (lf 1261025489527685128)) (node (lf 16644513974) (lf 774704902646890524) (lf 16644513974) (lf 16644513974)) (node (lf 1892581) (lf 100062001168438) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 7453331357280361742344) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270365) (lf 107214866546746) (lf 111057922768944) (lf 270365)) (node (lf 680003) (lf 8855211866882985787432) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 90166329114636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 127550328537100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 846758098370002964) (lf 13355835527)) (node (lf 129204227498123) (lf 819734300642885648) (lf 1044946171204288580) (lf 129204227498123)) (node (lf 133605361361107) (lf 9297978762848117375020) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 14966784068) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 107214866432024) (lf 909817289648930852) (lf 1543675923)) (node (lf 63225878437907) (lf 100059182383128) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 117654187327534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 666607518889443336) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 963877534184423468) (lf 846777896424407082) (lf 14698373275)) (node (lf 138001394393259) (lf 837755296490618908) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 113256140750920) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 945830695786921992) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 113260637192270) (lf 909824986230325298) (lf 1400995)) (node (lf 118211393151111) (lf 981877083783725096) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 108858027065356) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 909830483788398604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 8117513229723985657876) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 8855256889685120040976) (lf 990900776921169990) (lf 59926403964941)) (node (lf 64327135158293) (lf 1135001672419442732) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 111057050353732) (lf 8121147447) (lf 8121147447))) (node (node (lf 46730922074131) (lf 89620667023388) (lf 9003056033251550101540) (lf 46730922074131)) (node (lf 64324987412501) (lf 102261024309272) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389402717) (lf 102261024309300) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245789) (lf 747672312182259720) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914654638229) (lf 13086654510) (lf 846774590507466800) (lf 103914654638229)) (node (lf 68723570860085) (lf 981870486714122268) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 9298140914424935563348) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 90163174998028) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 1080983768276009050) (lf 1044938479991849020) (lf 1368103)) (node (lf 7181295691) (lf 1134999473396187176) (lf 7181295691) (lf 7181295691)) (node (lf 16175194347) (lf 105013293121556) (lf 16175194347) (lf 16175194347)) (node (lf 3342661) (lf 945866977925742604) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 115455969345548) (lf 155653)) (node (lf 88859811084653856798556166) (lf 136352529055840) (lf 115461069619268) (lf 88859811084653856798556166)) (node (lf 129206509461643) (lf 9298113868637915480104) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080995317913796814) (lf 105014366699556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 756683911430455428) (lf 3359103) (lf 1044916484659019796) (lf 756683911430455428)) (node (lf 59927477755949) (lf 1116971880478736400) (lf 990902975944425546) (lf 59927477755949)) (node (lf 12544308438262509879364) (lf 9298086849239174463532) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130775) (lf 127550328922180) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371656237074) (lf 837759151358033948) (lf 91264028901414) (lf 83418980840616371656237074)) (node (lf 11363464594523139899412) (lf 116554675683352) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 68725718556701) (lf 131948912115764) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 801715503818473480) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990879889489084564) (lf 117660831105070) (lf 12348588080) (lf 990879889489084564)) (node (lf 4094009373) (lf 927827291588378652) (lf 4094009373) (lf 4094009373)) (node (lf 16040927463) (lf 1080981565830070358) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 909817289648668684) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3490135) (lf 6936723450620822208532) (lf 1597587)) (node (lf 26940786647049) (lf 6198808649475800924176) (lf 1044956072177893468) (lf 26940786647049)) (node (lf 7315628045) (lf 927836086473179180) (lf 7315628045) (lf 7315628045)) (node (lf 8255332403) (lf 860285396771553322) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946263563) (lf 107212047810576) (lf 801730896981262372) (lf 1946263563)) (node (lf 25841409253391) (lf 85765396856856) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 9298239971626505338924) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 120959097733212) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159251) (lf 107213658423336) (lf 846767996659007526) (lf 12282159251)) (node (lf 135802102669479) (lf 7822176177757792567324) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1080983764853276724) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 846777894142705672) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 138551552344116) (lf 115454224400432) (lf 1269911)) (node (lf 1564855) (lf 9298239962830412316700) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 74773166587912) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 909820588183601164) (lf 3522847) (lf 3522847)))) (node (node (node (lf 90169886703749) (lf 3309923) (lf 8560090972305744085012) (lf 90169886703749)) (node (lf 1044928033423917192) (lf 774698304234946576) (lf 990895279363031100) (lf 1044928033423917192)) (node (lf 16107815056) (lf 1116987273641361452) (lf 16107815056) (lf 16107815056)) (node (lf 68727597867109) (lf 134153237332016) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 1116999919636250640) (lf 9002812838871671652388) (lf 1187857)) (node (lf 3288702993) (lf 837764092583575576) (lf 3288702993) (lf 3288702993)) (node (lf 51133398212635) (lf 1080966172666970158) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 945830694041518088) (lf 2056315) (lf 2056315))) (node (node (lf 3959644171) (lf 819749701120606252) (lf 9003056034351061729318) (lf 3959644171)) (node (lf 33539064487979) (lf 9150359765465805717532) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 1135007169977778230) (lf 1925351) (lf 1925351)) (node (lf 1056893) (lf 945830694041976840) (lf 1056893) (lf 1056893))) (node (node (lf 270353) (lf 1135014320964337722) (lf 1098999263142838320) (lf 270353)) (node (lf 97926681115941660810297348) (lf 837761893560336424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129425576) (lf 12818186252) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408175) (lf 1098976173398310924) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3228021) (lf 909808493555908628) (lf 1122313)) (node (lf 1053944578863022218) (lf 79171280027664) (lf 115455969345604) (lf 1053944578863022218)) (node (lf 8929206034056162730178) (lf 837764095133827116) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 12819300460) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 117660831105048) (lf 1098968476817063972) (lf 10134659219)) (node (lf 133603213598867) (lf 119852807602200) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 136347495694382) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 828752500516749320) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237020685) (lf 1080958479508570156) (lf 7453331375972059414570) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 981870486713958428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 131948912312392) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 738671705165299724) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414891845003001860) (lf 1135020368882270286) (lf 1098976173398458418) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 7896026211044618059816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389533805) (lf 120959097602060) (lf 8389533805) (lf 8389533805)) (node (lf 3375425) (lf 111055641018380) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1099005860212703244) (lf 1138821)) (node (lf 819747502366670982) (lf 1135039058432458864) (lf 134152767569988) (lf 819747502366670982)) (node (lf 1053955576127045770) (lf 9150566937645734903848) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084153393) (lf 90166329376804) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1138699) (lf 13086654499) (lf 828753601907441700) (lf 1138699)) (node (lf 59926403915789) (lf 963849491537641488) (lf 9003002015344788996178) (lf 59926403915789)) (node (lf 14832804051) (lf 9150539918246993887276) (lf 14832804051) (lf 14832804051)) (node (lf 16577781975) (lf 134148203995204) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 981874339434151964) (lf 6936777503711955402790) (lf 117108525670547)) (node (lf 11363716799950764670996) (lf 1135026961187029016) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 139103053766813) (lf 113256140750900) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 891787497708060680) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224596) (lf 136352529055790) (lf 120958627840048) (lf 990895282853224596)) (node (lf 68723570810925) (lf 954848889352650780) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 1117024657037197408) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 1098968476816801804) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 101165002260500) (lf 1409359877)) (node (lf 101716168335525) (lf 702640713149677584) (lf 1099005864776204392) (lf 101716168335525)) (node (lf 12322920488879339913230) (lf 1080958476085477420) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 891817740988891178) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020136461) (lf 107212047974416) (lf 891802890870849572) (lf 3020136461)) (node (lf 11142328842871013425166) (lf 1080949679992307736) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16577650899) (lf 4832264238) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 1099005865245966440) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 954855490918711336) (lf 990883183661187110) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 8855193845887406506012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 136347495694388) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 945857085945036808) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 981891933365026870) (lf 134148203774000) (lf 1237135)) (node (lf 175930450870304) (lf 6862963506918730334248) (lf 175930450870304) (lf 175930450870304)) (node (lf 108807751488355205487591464) (lf 990896930509520904) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 12348424204) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 101165002424340) (lf 4764803079)) (node (lf 1400875) (lf 7822194185559232315408) (lf 945864778902454340) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 7600878308063751618604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 891817741525762098) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035244966473436872716) (lf 92369915805720) (lf 1044936279626416164) (lf 10035244966473436872716)) (node (lf 7583703081) (lf 963864884028997656) (lf 7583703081) (lf 7583703081)) (node (lf 121510733439179) (lf 136347495497774) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 1098953083653816328) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 94568939323436) (lf 846770192460939306) (lf 10537361547)) (node (lf 11585104750433446281258) (lf 85766739181596) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1990891) (lf 927843784262795322) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 1098953083654275080) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805805200) (lf 119859854393416) (lf 101167015690290) (lf 10805805200)) (node (lf 56630687899719) (lf 1080956277062221864) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742795) (lf 12348809228) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 111063023042572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852209157) (lf 3375481) (lf 81371108769812) (lf 40133852209157)) (node (lf 26941055131661) (lf 837748699420852240) (lf 1098999263142838340) (lf 26941055131661)) (node (lf 8929206034056095482002) (lf 927836086473392172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 105015977476156) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013723795) (lf 131954482479128) (lf 9002902910864219226148) (lf 12013723795)) (node (lf 1089973376418857106) (lf 138546786975768) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398294557) (lf 1135043453861691438) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 8560027915313891016712) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 1116987276527599660) (lf 909820588183814186) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 1134992876326256668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 1135043453861691464) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 81368424022028) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 117658683703382) (lf 945853785531105330) (lf 125905424130181)) (node (lf 57729259986953) (lf 837761896110571560) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389500973) (lf 12818677772) (lf 8389500973) (lf 8389500973)) (node (lf 3506497) (lf 7248314380) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 828752501322055700) (lf 1138823)) (node (lf 1035927981061849222) (lf 774698303697911824) (lf 1044943977549987910) (lf 1035927981061849222)) (node (lf 7315480645) (lf 1134999473396383784) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323209264) (lf 990896932388569124) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5033385995) (lf 734172510832263184) (lf 8560036937906308562980) (lf 5033385995)) (node (lf 103365704237220) (lf 1116971880478933008) (lf 103365704237220) (lf 103365704237220)) (node (lf 121510330785941) (lf 9298122878036193493036) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 108864469827654) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 1116999920441557020) (lf 846777896155971622) (lf 116558232961156)) (node (lf 65424633159703) (lf 1117024657037197336) (lf 65424633159703) (lf 65424633159703)) (node (lf 138553297944732) (lf 116554675683380) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 1044909887320358920) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 13086818356) (lf 103358656905264) (lf 221207)) (node (lf 139100906021021) (lf 9150548916650155622428) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 12818571332) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 909818389160312844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 945837291111579668) (lf 2483134469)) (node (lf 128105521160359) (lf 756683905725431824) (lf 990895278289092668) (lf 128105521160359)) (node (lf 16040714439) (lf 837764092583641132) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 105015306240048) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 963859940119330832) (lf 90167201628196) (lf 5301739535)) (node (lf 26941189365777) (lf 92362064068632) (lf 26941189365777) (lf 26941189365777)) (node (lf 118211661586583) (lf 6442876974) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114409) (lf 738665108095467528) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330320810210796666888) (lf 107213658783784) (lf 8117459196424061763622) (lf 10330320810210796666888)) (node (lf 136901614297257) (lf 774704901304713244) (lf 136901614297257) (lf 136901614297257)) (node (lf 876647) (lf 1135043453861691444) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 1098979473275912200) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 1116999922186387510) (lf 1098987168514752560) (lf 1318945)) (node (lf 565315) (lf 7895981175048344272936) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 105013292728332) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211559) (lf 111055640854540) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 1044936278552674324) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 9150359758868735950864) (lf 1098987168514752580) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 819749696624312364) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676543674628493180980) (lf 1098983324385181746) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805715081) (lf 13086605336) (lf 846766897147379748) (lf 10805715081)) (node (lf 32439284441139) (lf 1116987273641295896) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 116554675683374) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 666607516205088776) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 954857689941966892) (lf 1098971775351783466) (lf 14698111123)) (node (lf 103916399648923) (lf 1116978477548290076) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 1080966172667281466) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 9002902895471056437256) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 136350381572168) (lf 846774593728774194) (lf 417827)) (node (lf 98531217821732469624815622) (lf 837761893560385576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 12818350092) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 12348915724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 9002902902068126203924) (lf 40134926082057)) (node (lf 59926403964965) (lf 1080943082922737680) (lf 8560199086184591867974) (lf 59926403964965)) (node (lf 51132995624981) (lf 94564443029548) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 108864469516356) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 756694358065217564) (lf 8560280132286187012132) (lf 14161436819)) (node (lf 64325524299827) (lf 131948911951896) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510321749) (lf 1135007169977434164) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658288700) (lf 828753600028393480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 1135014320024813612) (lf 8560181056392919564330) (lf 103914386186389)) (node (lf 4094124061) (lf 837755299040804892) (lf 4094124061) (lf 4094124061)) (node (lf 16443547813) (lf 1135020364117311566) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 1098959680723648524) (lf 3375377) (lf 3375377))) (node (node (lf 8412490009117514285188) (lf 119853210615843) (lf 1098976173398786098) (lf 8412490009117514285188)) (node (lf 1477237857281671176) (lf 981877083783888936) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7584210991) (lf 860277698713649172) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 1044943972181000204) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 8560027921910960783380) (lf 1204363)) (node (lf 57727112241189) (lf 954842291477086224) (lf 111063023321162) (lf 57727112241189)) (node (lf 7315480589) (lf 94561490026540) (lf 7315480589) (lf 7315480589)) (node (lf 1990771) (lf 91265841004582) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 774708755769425936) (lf 828755800930730020) (lf 11476885643)) (node (lf 12617883812) (lf 9298275985030361579536) (lf 12617883812) (lf 12617883812)) (node (lf 16443416725) (lf 1080958476085887020) (lf 16443416725) (lf 16443416725)) (node (lf 1693419988264583272) (lf 111057922941002) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1677910023) (lf 774711505823563816) (lf 1044936279760633894) (lf 1677910023)) (node (lf 101717107957927) (lf 756690502795198492) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 117654187327540) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 801715505026449416) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 10939531316) (lf 103361341259824) (lf 1319067)) (node (lf 138551150198940) (lf 1080949679992864796) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642313) (lf 860280996443275272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 93461709930508) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 828760197903564820) (lf 4630814725)) (node (lf 128104447385737) (lf 8855193839290336739344) (lf 8560181066288524214332) (lf 128104447385737)) (node (lf 16174932113) (lf 963864884029063212) (lf 16174932113) (lf 16174932113)) (node (lf 2007157) (lf 12818350128) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 107212048171024) (lf 801730898189238308) (lf 13892722831)) (node (lf 3288719377) (lf 1080956277062172696) (lf 3288719377) (lf 3288719377)) (node (lf 16644751572) (lf 100062001020974) (lf 16644751572) (lf 16644751572)) (node (lf 141303956185273) (lf 846751500762972168) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1261025489527668744) (lf 94568939110444) (lf 9002920926362240368678) (lf 1261025489527668744)) (node (lf 136351858475176) (lf 7822194192156302082076) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 1116992771199664182) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 8560136001704948105224) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 927843788759089210) (lf 1098989367538040880) (lf 6509830173)) (node (lf 1630403) (lf 9150359772062875484200) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 105014500835340) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195179) (lf 7248150540) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 8560136008302017871892) (lf 11208417415)) (node (lf 837764100167843978) (lf 837748699420803088) (lf 111057922768964) (lf 837764100167843978)) (node (lf 120410819158163) (lf 837764093523214380) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 108864470450246) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 10939334680) (lf 945846087204765732) (lf 1812111379)) (node (lf 92487031301390908245950482) (lf 4832215064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 1080981565829988398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 9002677715489687502856) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 981879287706239020) (lf 101166478819370) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 85766739230748) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 116554675683400) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 990866692060708872) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 113262784675918) (lf 945853783786160178) (lf 1466531)) (node (lf 127007486173319) (lf 92365419610152) (lf 127007486173319) (lf 127007486173319)) (node (lf 1126030764498567338) (lf 111063492804620) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391803) (lf 990895278289027084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 9002956945263654748180) (lf 92918464454791)) (node (lf 33538393350181) (lf 8855274904083629555728) (lf 1044943972449714246) (lf 33538393350181)) (node (lf 64327672045637) (lf 7822347323339725979692) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 115461539381316) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004497941) (lf 107212853067804) (lf 1098968476817391652) (lf 29139004497941)) (node (lf 33538661720085) (lf 1080966172666970136) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321693) (lf 1080966172666970164) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245757) (lf 765686706665242632) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506840682645) (lf 107214597963822) (lf 97861098684464) (lf 121506840682645)) (node (lf 68723570860061) (lf 85768350007324) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1080980466318442580) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 101166075904012) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 1117012567442522202) (lf 103366441926716) (lf 30239724216359)) (node (lf 5302214667) (lf 8855364989270316662824) (lf 5302214667) (lf 5302214667)) (node (lf 16175194343) (lf 81370236354580) (lf 16175194343) (lf 16175194343)) (node (lf 3162439) (lf 990902974870536204) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 120953527566348) (lf 155659)) (node (lf 88859811120682653817520134) (lf 138549404860512) (lf 120958627840068) (lf 88859811120682653817520134)) (node (lf 129207314768011) (lf 963862685677174824) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 860285396368900132) (lf 1974385) (lf 1974385))) (node (node (lf 92368171745412) (lf 3383707) (lf 9003056024455457079316) (lf 92368171745412)) (node (lf 59926672416781) (lf 1134986279256653840) (lf 1044946171472969802) (lf 59926672416781)) (node (lf 12544200348022960848916) (lf 8043735273822407524396) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130743) (lf 12818677828) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840614172431630340) (lf 107212853280796) (lf 891803990382477350) (lf 83418980840614172431630340)) (node (lf 11363716799950764785700) (lf 1080980466318344216) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8389369885) (lf 136347495497780) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 101164196954120) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 10939531310) (lf 108863999754288) (lf 8117414157133615939732)) (node (lf 8389107757) (lf 9150512887853136592924) (lf 8389107757) (lf 8389107757)) (node (lf 16577798375) (lf 1135024762163822678) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 990882084149297164) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 747678909252026388) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 6346382602065745772560) (lf 120958627971164) (lf 57727649128485)) (node (lf 1495254456089477132) (lf 954857684640055340) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7718199347) (lf 105015709876266) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957921293) (lf 819744752043212816) (lf 101166076002340) (lf 24740957921293)) (node (lf 61026049810471) (lf 85766739034136) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 9298276000423524368428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 120953527591004) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 878301994170105896) (lf 9002857875967457067046) (lf 14429642899)) (node (lf 135802102669463) (lf 7895963154052764991516) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585337444088922204) (lf 1117012562409111604) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105583) (lf 101164197117960) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 878304194132918326) (lf 120952453627952) (lf 1269903)) (node (lf 8657543217) (lf 774711497971826728) (lf 8657543217) (lf 8657543217)) (node (lf 108807751488355205487820840) (lf 891817738707189768) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 1044928579017981964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3342691) (lf 801722104780570644) (lf 1105927)) (node (lf 8560118005452542083208) (lf 6715389541134645952528) (lf 1044938474891575356) (lf 8560118005452542083208)) (node (lf 1966224) (lf 1135001672419278892) (lf 1966224) (lf 1966224)) (node (lf 68727597867093) (lf 105015709941810) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 1134996725959720976) (lf 846777896021753892) (lf 26939175837705)) (node (lf 7583703085) (lf 94562832187416) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608357357961242) (lf 1135009369000722478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 990866690986311688) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 878301994438541356) (lf 1098969576329019430) (lf 6107389979)) (node (lf 67624059232307) (lf 9297933718055750565916) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 9298239977124063477814) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 990866690986770440) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 113262784528456) (lf 127550597431344) (lf 6509830161)) (node (lf 1630279) (lf 92363808948264) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 105015306240012) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440943) (lf 103366441533452) (lf 3440943) (lf 3440943)))) (node (node (node (lf 22541666164743) (lf 3277173) (lf 945837291111743508) (lf 22541666164743)) (node (lf 1417261) (lf 1080943082922688528) (lf 1098993765584617540) (lf 1417261)) (node (lf 8043744303020015894674) (lf 8855274919476792344620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 12348915807) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403094675) (lf 119859854393368) (lf 7748524313849688014884) (lf 10403094675)) (node (lf 837769598262853778) (lf 6442827800) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555816989) (lf 138546787385390) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492541) (lf 738665110243147784) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569877) (lf 1080958476085649452) (lf 846770195682263082) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 85768349843484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 136347495694408) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 81367081844748) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 116554675683363) (lf 891810590002561074) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 819747497601056808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 120952655151116) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 115454224400396) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 134148204101644) (lf 1204357)) (node (lf 1035927981128999074) (lf 1135039060579942512) (lf 909835988728627270) (lf 1035927981128999074)) (node (lf 1053962173196812426) (lf 9298140890235679752232) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 891817740586237988) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 13086818339) (lf 6936723459416915230756) (lf 2885787659)) (node (lf 59927477723149) (lf 8855401004873196158992) (lf 1044956067077619804) (lf 59927477723149)) (node (lf 16443416787) (lf 9298113870836938735660) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 909835989198389318) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 107212853477404) (lf 801731997700866086) (lf 117108525670533)) (node (lf 1499191) (lf 131948912312344) (lf 1499191) (lf 1499191)) (node (lf 139103053717661) (lf 1117005965339246644) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606779068) (lf 909801896485978120) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270363) (lf 138551552344110) (lf 127555697705008) (lf 270363)) (node (lf 68723570810909) (lf 8855392004271011168284) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 1135039055815114848) (lf 16040911015) (lf 16040911015)) (node (lf 3244315) (lf 91262686642188) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 846758097833033748) (lf 2483101701)) (node (lf 92919941079177) (lf 9297861653864642740240) (lf 134152767570028) (lf 92919941079177)) (node (lf 13893198023) (lf 1116987273641312300) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 1044940128319766570) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 927831143100301328) (lf 909817289648767012) (lf 80999653353768227677749252)) (node (lf 11142328842320922066958) (lf 1116978477548142616) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134423) (lf 116553870114862) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283625) (lf 134153237332076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 954870334661230632) (lf 1044926379994939430) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 9150341751067296202780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 138546787385396) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 990893082218823688) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 100066497658934) (lf 945864778902454320) (lf 1564823)) (node (lf 1441222253529661472) (lf 774711499716657192) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 108807751488355205353373736) (lf 105012488142856) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 103358119936012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 891813891221798932) (lf 4765048839)) (node (lf 32438747504683) (lf 8043555114444149587984) (lf 990900775847247940) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 7822239236948668891180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 1044940128856637490) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035244966473436872712) (lf 107213658325016) (lf 101166076493860) (lf 10035244966473436872712)) (node (lf 7583703057) (lf 981879282806915096) (lf 7583703057) (lf 7583703057)) (node (lf 138003542139083) (lf 138546787188782) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 6051198663690790535176) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 107213927022636) (lf 93463052156970) (lf 12550643867)) (node (lf 11585104750433446281242) (lf 954848888547033116) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925315) (lf 954865382027067450) (lf 1925315) (lf 1925315)) (node (lf 1056881) (lf 7453376393276635529224) (lf 1056881) (lf 1056881))) (node (node (lf 303139) (lf 10939531336) (lf 990893085037396018) (lf 303139)) (node (lf 98531217821735768226848834) (lf 1116985074618056744) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 14966784012) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 115461069619212) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 1098959680724041748) (lf 22541666230281)) (node (lf 59926672416811) (lf 79169669464080) (lf 127550597431364) (lf 59926672416811)) (node (lf 1744981) (lf 954857684640268332) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 103360468910140) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161207443) (lf 136350381572120) (lf 8117477209723059650596) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 4832264216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369947) (lf 954863182198259764) (lf 8389369947) (lf 8389369947)) (node (lf 68726792364093) (lf 738665112927502344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 1116987273641484332) (lf 990885382684442666) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 819740900531290140) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 9298122896727891165262) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 891794094777597964) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 117660831187030) (lf 8560280139982768406578) (lf 125905692565637)) (node (lf 57729259970569) (lf 8855274917277769089064) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 7248535564) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522881) (lf 134148203773964) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 6936714443421567451156) (lf 1204359)) (node (lf 1384489) (lf 79167924404240) (lf 108864000065606) (lf 1384489)) (node (lf 5033730061) (lf 9150666016837537234984) (lf 5033730061) (lf 5033730061)) (node (lf 16175194345) (lf 1044940127917113380) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 756694357259911184) (lf 747687705345048612) (lf 5033517067)) (node (lf 11611226276) (lf 1134986279256850448) (lf 11611226276) (lf 11611226276)) (node (lf 134704470319253) (lf 981879283209945132) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122665) (lf 108858899685446) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 954848892909928580) (lf 1134996726765027356) (lf 101166210383910) (lf 954848892909928580)) (node (lf 1396146124410372118) (lf 1135039055815114776) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 138553297895580) (lf 1080980466318344244) (lf 138553297895580) (lf 138553297895580)) (node (lf 1056887) (lf 74774038839304) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 113262784528436) (lf 909830483788398640) (lf 221199)) (node (lf 139100905906333) (lf 9298122869240100470812) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266164902) (lf 105012487356424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 1044926379994693644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 990873288056373268) (lf 4630618117)) (node (lf 128104447402121) (lf 6715371526736136437776) (lf 1044938474622844988) (lf 128104447402121)) (node (lf 13893165199) (lf 94562832252972) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 12819300400) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 1098968476816900132) (lf 5301985295)) (node (lf 62125695688749) (lf 92362466721816) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 131948911951918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 747672307484426248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1261025489527685140) (lf 1080956280485314600) (lf 8560181054193896308774) (lf 1261025489527685140)) (node (lf 12416630952) (lf 6715389547731715719196) (lf 12416630952) (lf 12416630952)) (node (lf 942187) (lf 837769592691966006) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 846751501300236296) (lf 1958111) (lf 1958111))) (node (node (lf 2214830105) (lf 1135007172595253302) (lf 945866977925742640) (lf 2214830105)) (node (lf 581699) (lf 8043555127638289121320) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 81370235961356) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227943) (lf 115454224236556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 101165002752020) (lf 13355786375)) (node (lf 102815948431499) (lf 9297933711458680799248) (lf 945866977925742660) (lf 102815948431499)) (node (lf 133605092925651) (lf 8855256905078282829868) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187076642734132) (lf 12819300420) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 87970662170760) (lf 13086654488) (lf 9002857874867945439268) (lf 87970662170760)) (node (lf 30240126951443) (lf 1135001672419213336) (lf 30240126951443) (lf 30240126951443)) (node (lf 8191345281055680184474) (lf 1080980466318344238) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 7305577260705321746440) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 954870334929666092) (lf 6936777505910978658346) (lf 12550627467)) (node (lf 138001394393267) (lf 1134992876326207516) (lf 138001394393267) (lf 138001394393267)) (node (lf 1597603) (lf 1116994970223116346) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 8560199052099731406856) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351843) (lf 138551552344136) (lf 9002857882564526833714) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 92363808997416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 6375899148) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 134152767569932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 8117477200926966628372) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 1116971880478572560) (lf 909835983628353606) (lf 33538124898317)) (node (lf 64327135158341) (lf 1080958476085690412) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147495) (lf 108858027065412) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 774708756574732316) (lf 990882085223497764) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 138546787024920) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057749) (lf 102259413696564) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 747672309497905160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 3490037795) (lf 1044928579286925354) (lf 121506572230805)) (node (lf 8389107771) (lf 8855274910680699322396) (lf 8389107771) (lf 8389107771)) (node (lf 134155989721252) (lf 963886874932985940) (lf 134155989721252) (lf 134155989721252)) (node (lf 3457297) (lf 747687700647411724) (lf 3457297) (lf 3457297))) (node (node (lf 1026913085091496068) (lf 119857706958938) (lf 103366441599036) (lf 1026913085091496068)) (node (lf 1663051) (lf 92365419773992) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 860285395295158292) (lf 7449960527) (lf 7449960527)) (node (lf 3260741) (lf 108858899480588) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 738671709997269012) (lf 1335435)) (node (lf 26940786663433) (lf 79171279847440) (lf 1098989372101787722) (lf 26940786663433)) (node (lf 7315628101) (lf 819749693805674540) (lf 7315628101) (lf 7315628101)) (node (lf 7852679251) (lf 105014501408806) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 878296495001272336) (lf 6936741473815424745508) (lf 13624369291)) (node (lf 26941189349415) (lf 756690501989793816) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206549) (lf 1116987273641721900) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693423836756623464) (lf 115461539594322) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 3691192343) (lf 774711499381112872) (lf 101166210711590) (lf 3691192343)) (node (lf 101717107957911) (lf 6715371533333206204444) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 1117010363385823284) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8560090965708674318344) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 13087014964) (lf 1098981670956531760) (lf 1319063)) (node (lf 1135011022429847708) (lf 1116978477548699676) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66528037642281) (lf 860285394489851912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 101166478606348) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 6936777493816350752788) (lf 10000343173)) (node (lf 128105521160329) (lf 9150341744470226436112) (lf 891816087560699964) (lf 128105521160329)) (node (lf 1966286) (lf 981879282806980652) (lf 1966286) (lf 1966286)) (node (lf 68727597867123) (lf 108864469516336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 7305712384087305895972) (lf 13892706443)) (node (lf 7583703087) (lf 94561087356952) (lf 7583703087) (lf 7583703087)) (node (lf 2031830) (lf 1080963973643681838) (lf 2031830) (lf 2031830)) (node (lf 17249018041) (lf 74771354189832) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 107213926809644) (lf 8560235097389424853030) (lf 1269787)) (node (lf 136351858475176) (lf 7895981168451274506268) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990885) (lf 963870382258569270) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 846751503984590856) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 102265520914490) (lf 115455969345584) (lf 2214797329)) (node (lf 1663171) (lf 9297933724652820332584) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 91265840758796) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 134148203610124) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 846758101054357524) (lf 13355901063)) (node (lf 1053944578930204834) (lf 79169669414928) (lf 1098989367538040900) (lf 1053944578930204834)) (node (lf 133605361377491) (lf 7600896322462261133356) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 111063493705802) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 13086818328) (lf 990882084149559332) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 113254932529176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 1135024762163740718) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 6125057697579801018376) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 94568939520044) (lf 990893084500525098) (lf 1286173)) (node (lf 138001260109995) (lf 927827290380206108) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 981902372551442504) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1044909887589253128) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1080977173353726030) (lf 990889780730953778) (lf 1351717)) (node (lf 127008023044231) (lf 1080956277062271016) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584194667) (lf 111057050353676) (lf 7584194667) (lf 7584194667)) (node (lf 3440955) (lf 1044938474622779404) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 8560280123490093989908) (lf 92918464454789)) (node (lf 26941055082509) (lf 9297996761853464100880) (lf 9003056051943247773766) (lf 26941055082509)) (node (lf 51132995510293) (lf 927836087681400876) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 115455096930372) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 89620667072540) (lf 6936741474914936373286) (lf 46731190542357)) (node (lf 64325524299813) (lf 6443040792) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 1116994970222805044) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 765686708007419912) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719763613) (lf 102265520603182) (lf 97863783039024) (lf 121508719763613)) (node (lf 4094074925) (lf 1080949679992668188) (lf 4094074925) (lf 4094074925)) (node (lf 7047274535) (lf 1135023662652194900) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 846766893925957644) (lf 3277077) (lf 3277077))) (node (node (lf 30239724199943) (lf 131952334995552) (lf 1098981675520393276) (lf 30239724199943)) (node (lf 7181393995) (lf 954855486422417448) (lf 7181393995) (lf 7181393995)) (node (lf 16175194319) (lf 81371108990996) (lf 16175194319) (lf 16175194319)) (node (lf 3211591) (lf 1044946171204288524) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 1098999263142838284) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 138551552344160) (lf 127555697705028) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 981877084186689576) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 105015709827108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92368641532038) (lf 3506559) (lf 1098959680724369428) (lf 92368641532038)) (node (lf 33538124849165) (lf 8855391997673941401616) (lf 1098989367538319434) (lf 33538124849165)) (node (lf 12544308438262509879316) (lf 954857685445673004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 7248535620) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 927831143905607708) (lf 1044926379994775590) (lf 83418980840616371454885892)) (node (lf 11363716799950764785684) (lf 117654187327512) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 139103053766869) (lf 138546787188788) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606975708) (lf 846751500763267080) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990895282853224602) (lf 13087014958) (lf 111063023042608) (lf 990895282853224602)) (node (lf 8389107741) (lf 9298086840443081441308) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 1117012562409160794) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 1044925280483049484) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3359067) (lf 6936741465019331723284) (lf 1089541)) (node (lf 57727112224777) (lf 702640710196887568) (lf 1098999267706437724) (lf 57727112224777)) (node (lf 1695823) (lf 963864884029014060) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 105014769516586) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946296333) (lf 878301992559493136) (lf 846766893926055972) (lf 1946296333)) (node (lf 11142049619144025096206) (lf 981870486713761816) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12618104422856248573974) (lf 100059182432302) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 127556167499880) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 107213658587176) (lf 891803990382641190) (lf 12282159239)) (node (lf 100617327796375) (lf 8043537106642709839900) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 1135026961187029044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 891813890416492552) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 107214598111286) (lf 127550328700976) (lf 1564827)) (node (lf 175925887369248) (lf 774711498374479912) (lf 175925887369248) (lf 175925887369248)) (node (lf 108807456308923179341512744) (lf 909832137216704520) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 93465736462348) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 9002812830075578630164) (lf 1006706695)) (node (lf 1044936279962468488) (lf 6862963493724590800912) (lf 1098981670956924988) (lf 1044936279962468488)) (node (lf 1728595) (lf 6863008545114027376684) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 105015306387506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26940249612297) (lf 1135014318145765392) (lf 101166076166180) (lf 26940249612297)) (node (lf 62125695672337) (lf 927836086473162776) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584825608357357895706) (lf 6443040814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1044909887320064008) (lf 8389615675) (lf 8389615675))) (node (node (lf 85232590957988797898440714) (lf 837764099630121004) (lf 801734195516145706) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 85765397004316) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 102261024423994) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 1044909887320522760) (lf 8658034785) (lf 8658034785))) (node (node (lf 794657) (lf 117658683621448) (lf 134148204101680) (lf 794657)) (node (lf 47834058006599) (lf 954855485616799784) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621449384) (lf 97862910623756) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506479) (lf 12348588044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852209159) (lf 3309941) (lf 990873288056537108) (lf 40133852209159)) (node (lf 26941055131685) (lf 1116971880478523408) (lf 1044956066809086020) (lf 26941055131685)) (node (lf 8929188018558074372242) (lf 9150422824656682041388) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 14966784108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 13087014936) (lf 8560181053094384680996) (lf 12013707411)) (node (lf 1089973376620322978) (lf 131948911902744) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241869909) (lf 1117024657037197358) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366109) (lf 7305649318299359805448) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569869) (lf 1080971124496269356) (lf 9002857878166480322602) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 1080949679992504348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 138546787385416) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 101165002031116) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 116561319559252) (lf 9002902918560800620594) (lf 95119098552453)) (node (lf 57729259987013) (lf 8855256902879259574312) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 127556167467020) (lf 7584194605) (lf 7584194605)) (node (lf 3440961) (lf 120952453627916) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 738671705970737172) (lf 1335429)) (node (lf 1035920284480454790) (lf 1135043458626453624) (lf 945864785747656774) (lf 1035920284480454790)) (node (lf 8634058124478159274122) (lf 1080956277062631464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991999184944) (lf 909832139095752740) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5033271307) (lf 89619861536784) (lf 747687702660694052) (lf 5033271307)) (node (lf 103915460059301) (lf 981863890047156240) (lf 1098999263142969436) (lf 103915460059301)) (node (lf 14295916693) (lf 963864884700430380) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 945864786217418822) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 1080953531236483100) (lf 8560090982201348735014) (lf 85771907383428)) (node (lf 30239992635415) (lf 136347495694360) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297944788) (lf 1135020364117164084) (lf 138553297944788) (lf 138553297944788)) (node (lf 1139548161054572732) (lf 945830694041813000) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270359) (lf 107214597963828) (lf 12348915760) (lf 270359)) (node (lf 103916399599773) (lf 9298113862040845713436) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781959) (lf 9298276037806919712880) (lf 16577781959) (lf 16577781959)) (node (lf 3277083) (lf 101166210138124) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 81368424251412) (lf 4630585349)) (node (lf 128104447402149) (lf 6346436645261274316816) (lf 891816085010546748) (lf 128104447402149)) (node (lf 16040714443) (lf 1135001672419229740) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 105014769844266) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 927848735286345744) (lf 990882084149395492) (lf 1171471)) (node (lf 26941189365801) (lf 1134992876326060056) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650887) (lf 117653515960366) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 134148204101727) (lf 17249018101) (lf 17249018101))) (node (node (lf 18143619751945) (lf 963877533915988008) (lf 91266713419814) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 9297915703657241051164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1117024657037197364) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 1044936277747367944) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 107214598307894) (lf 1044943972181000240) (lf 1564815)) (node (lf 175930450772000) (lf 7600833269868454576168) (lf 175930450772000) (lf 175930450772000)) (node (lf 136905372803303) (lf 74774039224328) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 4563795980) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 945857086750343188) (lf 9597689991)) (node (lf 32438747488267) (lf 774698307187736592) (lf 1044943972181000260) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 7896026213243641315372) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 105015306715186) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10035244966473436856328) (lf 94568939094040) (lf 1098979475154960420) (lf 10035244966473436856328)) (node (lf 91882494582086001678942224) (lf 94564442800152) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733373595) (lf 113256140750894) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 6567707497755597504520) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 927836092177694764) (lf 1044928579018031146) (lf 14698127515)) (node (lf 11585104750433446215706) (lf 85768349794332) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925283) (lf 963872581281824826) (lf 1925283) (lf 1925283)) (node (lf 1056865) (lf 8560181037701221892104) (lf 1056865) (lf 1056865))) (node (node (lf 319523) (lf 13087014984) (lf 1098979476094484530) (lf 319523)) (node (lf 98530627489893313900199942) (lf 1134999473395974184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 105015977410572) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 120958627840012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 8560181044298291658772) (lf 40133852274697)) (node (lf 33538124898341) (lf 963849490866274320) (lf 1099005860212703300) (lf 33538124898341)) (node (lf 51132995625029) (lf 963864884029227052) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 105015977803836) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013756563) (lf 136352529055768) (lf 8560199067492894195748) (lf 12013756563)) (node (lf 33538661834789) (lf 119852807651352) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869853) (lf 100062001020980) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419804) (lf 9002749773083725561864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 1116999921515298860) (lf 1044928579018194986) (lf 85837127663780156267462668)) (node (lf 4094124085) (lf 8855256896282189807644) (lf 4094124085) (lf 4094124085)) (node (lf 16443580645) (lf 981897974907617358) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 909808493555515404) (lf 3178765) (lf 3178765))) (node (node (lf 774711505958748292) (lf 1080981571400237142) (lf 990889781804892210) (lf 774711505958748292)) (node (lf 1477237857281687620) (lf 9150422822457658785832) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1957999) (lf 134153237331980) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 945864778902454284) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 738671707312914452) (lf 1335431)) (node (lf 26940786663461) (lf 79168327057424) (lf 1098987173078532166) (lf 26940786663461)) (node (lf 7315628107) (lf 9298239969427482083368) (lf 7315628107) (lf 7315628107)) (node (lf 17248952553) (lf 105014367191076) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476787339) (lf 878294295977984016) (lf 9002758795676143108132) (lf 11476787339)) (node (lf 12617883818) (lf 9150666003643397701648) (lf 12617883818) (lf 12617883818)) (node (lf 16443482325) (lf 9150566939844758159404) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515496) (lf 1098987173548294214) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 116558702747780) (lf 1135014318951071772) (lf 891813892429758502) (lf 116558702747780)) (node (lf 1396180759362289686) (lf 6346436651858344083484) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 794719) (lf 1117009263874179124) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 1098953083654111240) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 117660831105076) (lf 990895278289027120) (lf 188431)) (node (lf 103916332482716) (lf 981870487116922908) (lf 103916332482716) (lf 103916332482716)) (node (lf 1908841) (lf 74773166129160) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 91266713174028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 81371108605972) (lf 2483200005)) (node (lf 101716168319113) (lf 756683907067609104) (lf 103361341325372) (lf 101716168319113)) (node (lf 131405532717255) (lf 927836086473228332) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 12348809264) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 828760198977306660) (lf 9731956875)) (node (lf 3288719401) (lf 92363808899096) (lf 3288719401) (lf 3288719401)) (node (lf 16711868629) (lf 136347495333934) (lf 16711868629) (lf 16711868629)) (node (lf 16712114361) (lf 74770012012552) (lf 16712114361) (lf 16712114361))) (node (node (lf 1261021641035644936) (lf 1080971124227833896) (lf 8560199068592405823526) (lf 1261021641035644936)) (node (lf 136351858475176) (lf 6862963500321660567580) (lf 136351858475176) (lf 136351858475176)) (node (lf 106994141370981130044981282) (lf 963870381587365942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 7305757404690416893960) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1135014320695902262) (lf 990902974870536240) (lf 2214830097)) (node (lf 614467) (lf 774711501327269928) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 105014366601228) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 120952453464076) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 1098979474081218580) (lf 11208351879)) (node (lf 129205167038635) (lf 79168327237648) (lf 990902974870536260) (lf 129205167038635)) (node (lf 118211795902611) (lf 9150404810258172526636) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 12348809284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 107214597963800) (lf 891802890871013412) (lf 1204243)) (node (lf 63225878470707) (lf 3490037784) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 1135023662652096558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 8559955857719852957704) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 963864889196724268) (lf 801734196724121642) (lf 14698111115)) (node (lf 103916399583387) (lf 819740897712701468) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 1135009369001033786) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157634800) (lf 909801898767892488) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1368227) (lf 981897979403911246) (lf 891810587452407858) (lf 1368227)) (node (lf 127008023109831) (lf 927833887449972776) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 108864469516300) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 103358656905228) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 909808495837659156) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 1134986279256490000) (lf 945864780647383110) (lf 59927477723179)) (node (lf 46734814781461) (lf 1116987273641525292) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 111063492804676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 878296495806578716) (lf 1044925280752042020) (lf 1220629)) (node (lf 64324987412517) (lf 100062001020952) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555767837) (lf 954865381221548084) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 8560036922513145774088) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 4496719918) (lf 101167015542832) (lf 121508719730843)) (node (lf 33539064504365) (lf 9297996768450533867548) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 981901273442500692) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 765702099425329164) (lf 3490065) (lf 3490065))) (node (node (lf 1026915284114751620) (lf 119859854442586) (lf 891816092660973628) (lf 1026915284114751620)) (node (lf 6107553867) (lf 1080956277062434856) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 105015709696020) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 1098987168514752524) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 9002749779680795328532) (lf 1597579)) (node (lf 57727649128487) (lf 1080943082922508304) (lf 115461069832274) (lf 57727649128487)) (node (lf 6241689613) (lf 837764092583591980) (lf 6241689613) (lf 6241689613)) (node (lf 7852679219) (lf 91266713640998) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 107212047761424) (lf 765702101170208804) (lf 13624500363)) (node (lf 61026184060971) (lf 774704900767711256) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269653364884) (lf 1135001672419639340) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693423836756607080) (lf 115455969452114) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5838675991) (lf 92369915854888) (lf 846767993974652966) (lf 5838675991)) (node (lf 135802102669491) (lf 6862945485923151052828) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 1135024762163740724) (lf 1827035) (lf 1827035)) (node (lf 14093889000144529899614) (lf 801715507710803976) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319055) (lf 131954482479156) (lf 108856349327408) (lf 1319055)) (node (lf 138551150084252) (lf 1134992876326617116) (lf 138551150084252) (lf 138551150084252)) (node (lf 62129453998121) (lf 105015709597704) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 846770192460890124) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 801722102096216084) (lf 11074084997)) (node (lf 828755251310133384) (lf 9297915697060171284496) (lf 909830486070214716) (lf 828755251310133384)) (node (lf 1687696) (lf 94564442865708) (lf 1687696) (lf 1687696)) (node (lf 66528306159701) (lf 111063492804656) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 8560090981101837107236) (lf 13892706439)) (node (lf 62125695688721) (lf 94561490010136) (lf 62125695688721) (lf 62125695688721)) (node (lf 2031828) (lf 954865381221548078) (lf 2031828) (lf 2031828)) (node (lf 16712016057) (lf 891787497707765768) (lf 16712016057) (lf 16712016057))) (node (node (lf 3959660571) (lf 94568939159596) (lf 9002956955159259398182) (lf 3959660571)) (node (lf 16644513960) (lf 774704904257503260) (lf 16644513960) (lf 16644513960)) (node (lf 1876163) (lf 1080963973644025910) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 9002857859474782650376) (lf 8658067569) (lf 8658067569))) (node (node (lf 270361) (lf 107214866743354) (lf 1098993765584617520) (lf 270361)) (node (lf 1728707) (lf 92362466770984) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 105014769303564) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326251) (lf 990889780730806284) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 9002857866071852417044) (lf 13356032135)) (node (lf 1053936882281627786) (lf 954842291477266448) (lf 990907372917112900) (lf 1053936882281627786)) (node (lf 133605092909203) (lf 7822257251347178405932) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 115461540216914) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570207763) (lf 113262784528408) (lf 1044925280483311652) (lf 5570207763)) (node (lf 102816619585683) (lf 116553870065688) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817045) (lf 119853210615854) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 738665108900970504) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 107213927219244) (lf 101166479147050) (lf 15944730714125)) (node (lf 138001260109979) (lf 954848888547082268) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 117654187327560) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 9003056017858387312648) (lf 3227907) (lf 3227907))) (node (node (lf 88253503491431971867082756) (lf 1117005970372755534) (lf 1044932977064706098) (lf 88253503491431971867082756)) (node (lf 1035945575865442498) (lf 1116985074618105896) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389501035) (lf 115461539381260) (lf 8389501035) (lf 8389501035)) (node (lf 3506491) (lf 103361341259788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 756683911430455428) (lf 3506557) (lf 990873289130475540) (lf 756683911430455428)) (node (lf 59926672416805) (lf 79171280240656) (lf 1098987168515063878) (lf 59926672416805)) (node (lf 64327672045589) (lf 8855364991469339918380) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 120952655151172) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801155093) (lf 107212853116956) (lf 101166210220070) (lf 46732801155093)) (node (lf 64325524299797) (lf 131948912115736) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369941) (lf 1135009369000722484) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719069) (lf 7305676339897124077576) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730837) (lf 107214866432046) (lf 1098976173398310960) (lf 121508719730837)) (node (lf 4094074909) (lf 1116978477548503068) (lf 4094074909) (lf 4094074909)) (node (lf 7986798663) (lf 9298239993616737894484) (lf 7986798663) (lf 7986798663)) (node (lf 3293461) (lf 90164517175308) (lf 3293461) (lf 3293461))) (node (node (lf 56628540203047) (lf 131954482479200) (lf 108863999754308) (lf 56628540203047)) (node (lf 129207314800843) (lf 8855392010868080934952) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1098983322371915796) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 111057922768908) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p37005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a1efc3bb07bd0f861dd83e088170ef4205440d877a1032234c3bf08d1136e28f84da89af147c26b44d58a3e135226cc51f09b14dfe0ec937ea7cf15cc9a5532183b64c8297ec3a325f94f9609a93e390661e1e43787868f3b1e740cc53e180720f0a9efc5450ccd208e41c88228fab21bc3ea53dd80ae06c29edc14d03014f66105820d001214e40fa53d78ca20f0c3fb8866a7ab126408853d38b22162436053d182ae4b8a1e1c3b307854f3e2a38019041d4f3628b874f0a4d4f2e81a919702c23eda955c15525554f263a784f701fa4ebc9a093c0a78f1b3c285870aa78b13dc9dc53c38a7207ca9e0c1b906e604fc0b5525f88f2497a930c48108f249829dfc157277b02dc0d853bb907605ac3ccc7ef0f314ee60e393a0a76f1b441b2452b8a2e14aa9dac5890b854ece2fd85f90aad4ec6419886d90de21b29d7c517037613dc29353ad8b1216fa9d5c41308424002945d08124d611dc94553a98e461cac38353a7876600e4082878107854e963a98708a37f46ac81c8477237d4e8e3a99327272a155a9d0c5170e9e149c99783aca73f0ef42ec855686cf0e841b3539d807e014c03f47bf8b9a023429b8251108a1f843df539b81d211a29ccc011003201fa9cbc01500fd4e562c8858d0e710b6e0e982daa7270a0c1468f7888cf0efc0748466a7231b441b353278ea64c9a9c7c3bf08cd4e36426876b905a1daa9c5c03d01094e261dd858707c54e1e0eb858904194e1605882aa86d30e841b4538387421b441b45381829a061a9bfc5d9013e09829bec73d0c8e1bca0fbc1d50ae607da9bdd37b1f4e3e7c1368fde9f4f4a5c1348fa6a6f73e6c7d682771f754aee14092baa6eb157c2d4500583a202341294fe39fc64dd47f3841320094dd67f1937508223faa9bcc3ed0abe0f0a9bbc1d504560cb41095375882e3f8e7ff8ffb083a3f8a665cccb05762a0a9b9c041021d4dc6114821d1f293be677c8f15043e3d729b7d1030442469a9b6c3a10c5218b41b5536b88321054934536983a2025412947f7905a1fda9b3c5730ccd4d9697881048eff20b43bf53638d6e0cfa9b0c70526bf125c33447818ff21f843c0535d883a107c76446dd8a86151436e535b820205aa9acc5f3057e02c4154485590f621f442a53578be6179430853558e860eaa294c5170e9614a29a9c7b90f494d4699f87510e714d3e35486bb0e711f3643a87cca69b179c2f18c9ea697075402081f4a6934d242b5856724e14d26870856321c54d1e079846a8ed31da43f953458ae207ca9a1c521259600940a481b08f8322143e0534190621e4e43e8792a67f1b343658556a67b174430141f383aa07ca107c1d7041d4cee2ea840b080e00743698556a673065406553378d9e142c38653358282131a999c6d308b2135a998c517038e4cb4294932f8fd620de41c8836a65b071c1d7532b8d9205141a6532987421b64993c5f90e714c9628f83a10db61ce2991c65f0e154c8631b80f305d1062e31385570d0219aa0c4c1890336062a98fc2f909020374083531d8ac2078a98dc581009a0f4a98cc09b0a92151c2a1826302a2009298bc0770f4e1da643b8768a62b07343d287f1108e078c1e186490b514c4e3688738a6231d4c383530f903e22143c1530d844e4aba985c75b0fe14c261128267255d4c1e29f853907c54c16373847f0ca54c0e1ab81b090a321a4428530185fa4bfe3748652a5fb1a3c095832ca5f7181422041e1806a0744138856d03c14be631a86db05d54bde23c80df020d4bd62b5830103c94bce08392f18f561df6429877ca5df1a843568738a5db047c33b92eb82724ba634e92e78f1220e443852e589360442971c6cf09ad045e2b881f08223045c00681108113022413f827d1d91022675982851dd9021e0448009010d4b8635386b90e714b761de92dca5bf212408752dd8bb2027c20552dba3f608ac891484981ca038c0d847b183aa08ac0f7471190921ec2387c70f0e421c4295cc1db25714b668d2916b882e46823ffc7b70ff720b43ff475b8eb61fea424c875108d1ee643a87b8902f17342e5916a8ec71d8c40b47fd8af60f423aec75d10911f3e3ae87fc8f671ecc43b87cea5af21dc3d952d58f6621dc3dd52d390ea1ec2968c1d503ed4b3e41a877590b61dd2966c1c903054b2e092812900494b26093812300494b1e367814f09ad4b1605882bb019921e63ec888510f14b0e07382e88cdf01ec03e80248cd319bc29e8668a5834afc7cd828b22a14afe13f827d04ce3e9a84ccf79216609e484c4f8ba1f642d41428f8aa57b0a2c13f8fbca5770a141359164a573039c31682e8a56f4adc90d842124014ade20d8415241148c62109230a56b106c20a9236a567075c00c85470425490e0cf81a5030d3f6e7ed8fdf083e490a7edc421083a3f6a958c31b06714abe0e681e0a55b075c2a282e104254aae394872104aa0da2954c7290e4205341b3529fa53e262415d88bea54b429c17b9178a5434a9495052a781ce00942a882eaa54b4a9417982fd216d4a9686782ef239d296e1668a5aa547429417e9190a54343148e482f723f94a7e15e82cd113d4a7602b805b0361299e15e82cd14cd4a6e115829aa5334a6494d8029005a3d8a94dd2991d9a00cc7585299805600c401b8eb2a52f0a3414182771f354a5613b828305124262949c1c70755) (ReplayFast.packedGroup 6 0x13ec3a59330a66b13742709334a8e70deca3954ab823a04e2a54c32705d1529ea369381030e33f409e814f1a4a5244a2694a59052202aa51c14d27055286295949fa7c604eaa3cc7230e561c3253ad47914ea0aec65b549d901210a2a4dc6d10e1951e66959479088a1d3ca4cd331266f51b427c84e11a6634943a99336a92f09348a55495882a46a2a49c6870e7152461fb948f8bee10a2a46c6d506ce18c63188738855317dc154548b80824b42a44c75d0f4d521ea3e80caa90b175c13154838db20da299ad335030d520605885f30ef151fe09f837302d94fc69f880caa8fb1dd43f483aea8f71dd441a93cca8f32da469584fb14ea029c0db874f27d620d43ba8cb728ef02c415d80caa8eb04fca39c6c7069d51c626d932106cd4fce9f9852aa8db34aca368d2b28df071c3a7852aa8db1d3c1b693f2a8d70eb437a9469908a1f92a33c1c3058602a4a0d4805900a20d2a32c36d2831518e41084a6a8c301bc066545f90fe517641b8524a8b7071403794598a564f8c09c5359814a4d62a2bc1f90485515627d9406a8a705b43c98831279951463d787f8a89f4b3c2955359858e02c412680cb26b21f043b9544d8d920fdc263544b8f261f941d554498756511e9fa8138a88b4b241975443816a10aaa20c6db09b5347621d8d051a1a2da46998d2b09fa06ec3a093eb105e20242fb80b5085210ac1fa83f7078e349468e86db02b250fe26d84d908a61452a1ec3c70cfa048425354058be25012a1dc00d05d150e615d80b128370eb4a0d80caa86f17cc15e9421284b4fec30848818bc61cfc28281410d8a0fdc37a9425098d1e6637a8799110150d60a286c9069d50260dd84fb281150ce0a284c6a863098c14a542f80a6083a99cd33902d950b62c4820ea857047c09c5429829e1362a13c59307c950963f0887ea7ef4fdc308542389f21492a10c1b92839507e0dd84fb274150763a683aca8371ddc3f55419838e505e3a783ad282b1fac41b852aa827148422992c6a8231d3c1d6540f807e07d2a06d32f27d5502e38993eaa8131d3ca03d3eb10761fb41d55405816610a2a01c56f0b8550064298612a7ff05b49a0d34127d54ff636784d8a7f71fb442f53f9807e4daa9fbc85d0a554fd63c487eaa7e720ec3f6929290bb20dc42e53f190121dca9f7c5f705554fb63b187f4898b1b14262485590aa1bd29ebd3eb0dea4efe4228830a747088485853938fd620dc9f453798fee1e7a9bbc04126d715c40fa5357823e04d299dd18f230610847d55335829e3492027c04f00a206c2993c0070f3d4c8e0cc88408ef3032c308877910bd4c7e2b493d6a63b210c29b5315807e07ba984c475205d4c1675b8f1504f23bea8a7cfb9238a09e48a7530181e618dc17552f583ae4e8a962c56926291efe0e887bea54f4ddc1074fa785023e9a293c7470a4d222639f9356910f158c98248858ad64c02441c1db254d21f628f93be90f7106c9b54877805e4de243ac6cd264d21be144939290d3146499a47fd876a1ff2432c03725e9216e0e6931c90b30ef499d483980724c7a416c751264520ae2b0930883bf07340ef425383a2094a128c1d104a11fbe0e192c4879b0ed41e643d3876a0f4a102c1cf040908060e782008407073c10141e3839a078a0f2c1cd03c90b760e982dc889b0ee422643cf876a0f3a1e8c3b507a10f561da83d488970ee4225445187721142263c519098d10a628e84288f371fbc3cd47ed8fde1fb23ebc7ef0fad1e2e3f7878a8ef31fbc3bc4199907206623cbc8390f2d204641c88108fc320e4415477790721dda3c4c8390f111ebe3f087ae8edb1f843b64007905a001a3b8c82d0ee1214e42d8858901f216c407480590b6201240ec86f10391f4643787d0904321bc410480390de200a422c87d10f520a643e8828903721f440d480790fa201a3edc87d0fb520fe442883e8f1b22143c64827910a209a40fc885103d202644288088fb322143ec47d3910a1f4a3b2c8530ec9210e4298864828f21a40a347cb90d21f2a3e4c8770f911e8e43a87a28eb321d43ac481390ea204a38fc8890e3d2106443871e907f220c38f4537908214da41ec83f0a6d1e8e41e85368f43211429b479f908614da0ccc7a103311e6e3d181988f1f1e7c0cc478d8f3606620a3c78d028d1d963c78146800f1d9400347618ec2001a3afc75f000d1d663ac80068993146426444c58a321312252c51b0949129e28d84a688571474215444f8772113a9f5c5170a4d149628b8524a7a3147c9e853e9838e4f329dbc3a1276d4b8e28f92e2a73b08b49ce539f83b24e7a9c8c3a127214e6e1df939aa65b1d3c99653698b9e4da29a3c637268d4c1e02a9306a5f3076c97c411783aa045a98dc3b526354cce28f9332a58f142c96347b180821ec20fac1d503e907be0ea81ee83e307540f844398a4610e212dc1d904b5097e0ec825e84bb076412e44d38a3e134a207c3bd081d10261de8408880f0ef420352c383b64b0a195c3a306550cbe1d1832e86630e8c1984463877e118a1b5c3a106d50d961d0836486c70e841b1421183ae0842106c1d70419084e0eb821284c3076413042e583b60b92174c1db05d111ae1df846a88cb0efc232420b83ae082a1f2c3bb07c912d629084b4865b0e8c19642ed83b60bb2173c1db05cd0bae0ed82ea84c7076413143e38776)) (q (ReplayFast.packedGroup 6 0x1084209860680f315ec1f5804b076a55bc39b81af005a01e46c98e850ef218843d687a71c4e1dac3ae958100ee169c21c80c325f51de6957828b1ba50786016857b07d6012c1d187f90fe61db43d7875d00ee4abc2d385a9058e1a4c19c8e3480f300b42bd83eb00960ed40f088770fe21fe43f9875b0eda1ebc3ae87fd00f201dc95785a70b5206f405980a90e8a179c2f882c70ef1078601683eb1c7e078421084130c0e4abc1398dbe8c0f15ec1f5804b0f4a1eb43d3875b0ed61d743fe807900ee169c0de80b30c12181c68b41e188da15ec1f5804b1c5e560c3ad83d3094207843d3875d0b521a4c25d41e183c237aaac1c57b07d60e8c42385a90d260ce47314e3f8af638fcac08e99082a37aaac0c3a12aff176404f82629c7f10842098e3f013e376a71fc3a104c6096c2ec826510474abc3d38e3f0eba188e30485a68c4315ec02581d30b9a09cc95787a50f5a1e9c3ad87a30ed61d743fe83d30c4a188c31080790b4e16a42f891af0e8a208c420557d8af60ed43ad87a30ffa173c2e6842708163a62abdc7590f4a078aabcc543081555de2a282ecaaeb096c711557384ba388aab8c0070f5955be1d1956d8b26017c109556b8746101c20495698a86004c1095567885a4b721e6c57b0799559602a83e4aac718242f655618016098aaafc3a107465576079863705d9556e42885ec9c3b0aec65a4e198c5a0b9a67fc37319fd36ee70e8e19084236eaaacc01b0225555e35f8338aaab15bc33555538746554635b8338aa9f2d641ba8b6aaa9b0fac2bd804b07a54dd61f3857b26e9552e2c383e4aa931894070844c9a0732ac15e8d02aa8f03a4089554583ca1944aa1c8430f5555061d083a305ce0b9429e800d03e954fea9d8336aa7b18ac9cd553b8e520e8c39983350d8154e601f857303e954de1d1953580a6082aa99c6c7107d54c61c0837519e954be1ba81210cfa0b4c18b93550fa61f8aa0dc74d03860b34a0d5451a8a24aba22fc54507c6117c25a552d8eaa16ec30c46318c6a18c237ac6c70de9077e01b81deaa574ec434f548f816a523aa94c7230e621862a93c677023e129aa92c1590db6135a9dfc741277d548e0e0806f2941548605b80b90049547e3468330aa3b1d3ca8dc1c50a55546633e8121063146be08f86770949469e8d783e9234d1e661bd8798aa2f545ca8c90cb04464632a8cc229044e4292a8bcf051e5e08947715515906620d443688530d3a1c7430655138a5654343eb883aaa23123425a5505aa0a4d3464d550f89e213ac6be550d823a19e418c50b1aa1a0a2c14290b0aa1b3ee413f8f86aa17542c7d5827f1ef5542e1458285214954267e9827d2199541e87b91c504fa4022a82d34d0bd63632a81c59b181d54063ea8314a9ff04ac25a4aaf89c62aba9ebc6c527ad53f60e08138a9f719dc34c54f9823a047c6275283823a53a292bcfe310f6495c2109282a9ef03c407681b0a9eb114c25e54f389f213ec2708b98a9e313e427d8aaea9df10e421e54ed89f213ec2798b8ea9d7002c0098084a9d31d1ca2cc1c128b1539e0df94e587024d52a71c3a1029a06c2a70c14d06d152a603794aaa55b4ab4a5454dfa14e3eb4138914aa96f0484a5b543586e20934a1a54dda97e4a82a6dc3ad29b31f6c3f254a38726528aa08c1c7282150ce3649432a9af05349c854d5a722534e316866a98870504275935a8b8f06dc39f80a7188517162e285390b8d4ce60db87770f2e4ce2a27c1c5289e0332a63d4c702a60b92a68c0490409533e0378138a98f4c84a6382e6a99b03ec0da816aa9971b1437a54c985ee3c5aa63c63509ad531601e8080901f203c41a54c38292042c0c154c185a64caaa5fc0e705c94efe9f593bf0de552f63eb871ea97711ac24f53d78e824f5aa5cc3bf077a1352a5bc67d062d518e00a810e901b518c40654b582a606c23ccc13f0d8e1e640b654b38f0e1e3aa58c20f065d1f7e3f087dea94f1d7441e549f8fa20c12a4cc1fb21fd523600387bca903018c0fc8597048d511e3a19447075d51fe4248112a8db1b6412b8368a80f0e84a4653f1807a013c01253a18f0e1f9c1d7533780ba12c42c783e4a56b06ec07e949f275d4a4e07381129a6714ec2a5866a9a5f15cc0f84d2b83de07c40058d258a76097a68ec2552931345e9f884289a1b20a44184d05875a05b467ec7970fd532dea2883c29887178ca404a75a74229d462182b1196d2f7e0e3874f09f60e0ca034a7594ea32da5b4c74f252529d653a8d2f1a561d3c0e38b69266e4fac4178809039210ec68680b5294e52446928509097d2da665b8a751a5e34ac9d0874f038e2da427d93eb106221143c9882f101210ec68682b70bee02d4a488bdf085234945b4946d1a0a0e1c1b98d3319fa1d4c367815906ce0a6c9d2870d0c5a07a4283866a9a0b51b46828d1d0ea61b3c38685071a2e4ad41e08fd69a3b34ac5b484fb038e1d3c6998d1d19fa51fc363841b0de94e8669581c72741526616f8024a74334bc695874f274252645b453a194ea34bc695946d0e9e10ec68684fb27d64e84417838706e61f044048d3319fa32dc05a9491055234941258159270552b60a4814b0cdd4cc63a683ae9a5f34bc99882bd196d51ce09f9472a66b018c09c533194ea34bc69594ad16d207243a59335266152be0a4814b00494cd6a369334a95b) (q (ReplayFast.packedGroup 6 0x36fcac08dda8ed315ec2d3463f80a6531203ccdbb03a601e22e7c6b30b790b6624b84be83c300bc1e1876900ed074e1d19387042a08cc11a822f2ade381c71a8e551b3e396c2b6803b07d2074c95787ad0ed618fa0e9c26504ce382471240958d6612fa03ccdbb2ade0e8c03c8dab1be6381442782651c1a08541158e551b3e396cac283b31b4a15ec0258e4503a620f43ad83d3094202542e485430a961e8c109861f0c4a00547348e5f091a4e3a04ad56f1cb6367c025875b07a612840e98e55005e0ecc1d18e151cd2025404580130eb2084c07085451cbe078406e8df6812b396c3ad83d1084e1ee40e983a104c6173c2058e250f46397404a936905b21d6270ad56f1cb6367c025875b07a6074c72a802f0766187c70a8df70f46173c25081d31b3e55bc72d804b1caa00bc1d983a30116004c00d82130a8a1d640708e5f091e4e3a41ec8471079385630f81d30766037424083c30fe21d6c3d187590116173e1d082631cb638941e885cf084e102c72e4a7b87420e8c5398a7b05a629e2706c1d707464f62427ce051be638341158e551c1a08ac10a8dab2ade36944278e15005e18fe72d8e351b92012c31f4e0d8746082c0048e0c9c2b36ac6cf4e119486383e15d8c1a9c1b0e8c9e1820c9b4b0f9c1f68da4909f1db4427956f1c22383c7064e1380124b42708d56f074614e41068e0f842a08ac41ece631cb615ec41e4e0d8746082c00481f29c0b38147304e0987420e8c12e956904b537ce6f98e810aca3a9a702c1d7074608ac9ec4df38ab6157c7424dab845a54da03cc0791b5615842af8e089b573a042b68e1480f301e46dd4da785762e926ccc0530425345e08f94fb196f4b9c09a44638996118a411c21506691ff634985a48c7f031403b46218a96199a303c62b03c303a424a938e835b002400a811280f301e40d6958503c2181c70a82f71c99181eac2863b2ade0e8c3038e0d1c2e381430f8dab1c0e366431082152a7d181eac2956f07460bdc01d8e4b1c9e0f9c303820b042a561c957827f1c65078670482f71c8d06b6ab781ad1ce63a047048e850af6369c6d083eb044e00b4aba81e2835b01e4ab78cb70c3e1de40f08e0d1d2618fc11381ac8c7f55bc74984130ffa208c2e695811c5507863bc863f1c2e078468b47f98f4e1d749ba41e180760f9c2bd861f03a60ecc02582272b0607843ad87a307860f4423d8475084e0fe47518e9d1d32132cab5463f8ef20f9c2bd861f03a60ecc1d083a30c7e36ac6cc804b0c420854105820d0026150c1318e010b9a104c3cf8e0f0ff61fe420546218af6074c1d984131c1e560470085cd0c421e7a6d5d5370462381a31fc61f07420e8c31f8215044e082c10695370ffa004c2a185cd04c6366a65bc0790ef20eccab78cb71c1a392c74981cd0076557c6d58e8f042a187423a81e30f4a1eb43d587f7108621dc3298e130bbe1e8a65bc3e72ae6557c6d582151be6385c74e803b08ea32dc0f14df39b560854aaf83e70af60ecc1d083a30c7e384430e84751c42084c2a1854505da006c07382631be6380401c81d10b9a4de41e14e2187ce0ecc1d083a3008a004c00a805305da36642a5887704c61fc470081d12af936ae1d083a30416083400a95768c7f00ec0e683e70af60ecc0f192c50f5a1e9c3fb875d07864dd42d3863f0bba1e8a03cc0791b5638fc71055758f4e1d742d386091c7555ceab783a31c8e392c7028e4f0076181c10582152b0e216a710d56f07420e8c7108e8d2b0a3814727803b2aea150c303820b042a561c957826504e655caac3c2150af61e9c3ae85a70c1238ca303d5750a8600ec1d0801300a6098c6ce8e23044e181c13992aeaaeb00ec1d083a3041a084c10a801300a6367430392af04ca09ccaba558587420e8c74bc2e705ca1514748c015042538861d083a31c413a361d083a31d1938fe1d083a31c7e3a367448e191c8d38feab783a107460f9c710ce4b1c323a5a6d5c3a107463aac70c8e4c80f301e46d4c7791d011fe621383d08ef33a9c2108de680f301e43bc87f91b42369ea9b82311ca91fe63fc8d179b5a54dc1188e628ff3104c41195810ff217346cd9537046238923fcc41310461ff430d86250ff1208e01d8e132ade369c7468d172a6e0f9c10a88228ff30e8c3fc821504160834a9b80130a8636a420684cb083a36aa3fcc7f9084236523fcc03b1c2655bc1d18053042614e42a187f9255e1ea43d388510eba38843048e3d8842370a710c5a70b4a17b41f386930dbe3a5c747848d0cc920f672d8e3507ce188a3fec41300760ecc70981d3074220f43d087cf0f5e1ff410a92af04ca09cc68b937f1c4a08c46cd47fdaade0e8c105820d2a6e011400985431b4a369c20583e7084e1ff2709d56f074615dc2bd821300a6369268bc72f07421cdc1d182650ff2150c2ed82130026096a3fcc3a104ca09fc139825d1c4101e603c82270ef101e6ab780791ce6383474981ad835a104c74641ad87da00ecab795811c5609cc95787ad0f521e9c3fb88510eba0f0c20e8e91035a182471e41ad88da55bcac08e2b0b9a06b439985ad0bda1a4c36f84bb0a1e132c25a407980f21de67048e17084236da310d5811c021734017857b07d6012c1da81d30ff61fdc3fe83d30786109c250846d083a55ac70984cb1c2212ec31286930f46211c9ba4607805e) (ReplayFast.packedGroup 6 0x2e2aad9c81f10d556c611b80849bcf15cc6f355af802a0ba2ad6c03f2b1d4e9e01c83c30fe21f3406e82db2a1a4e9a0f1d54303c51d9e969876690031db440055ab86360b9aad4c17f0221569e174836aab4b04d4ad1d3f507555686a5385a4ab3f0a7467b559d8066158413e8225255d566e0bf8510ab3315f4024822104054c362b0930cab2f158495755958cf220fa9c9c1c70e9e4e4c1d7559387ce0f0a9bac69326e956464088428ab1f014c042558d8c5a562e07382eaab1315ccac3c03f25a10f46026858107a11c9e39a87270a46186421e558583821d1c9f59583a7621a72ab4c15d2ad155f608f81c10e824f949f5557b8a42148c9e155778a8a0ba2abacd7f057a335aab9c36b073555be04f85d9081d55ae31682eaaad31b7c289555f90da1a72aa9d4690de12c2e1988338954f2a9caa98b0909fa2c2aaa9c4e509e22c42154c0b5055154fe02081f6aa6f18749935401a8020eba42ec85d0c2553463a683a8a80350043f45475a8d21bcaa35c0e726e54d1e1df9346a84f0c040f153c380aa0f829cdc677023e1d241d787e70f0e20844368139094e0fac34e4b8f971e138c5c453798db605641b453698e861b14a35536186de0be499550319eca40c420a902ea62713e434c93b127d54bfe0eb81d504814bce02f9426955f4ec434c4aa7954e2abc55452f18ea64c4a311c2290c454bb60268202a5cf17042e185fd269d4b16a9284d7029e0e6a767cecf05ee0be47664ecf9d9e0c047704ea7850e3a9a755c6cf09a53a9e17d816125e60792750c543041d3a762ec840c9d1f52249574e8d872a0a6a730c50f029e145272fc50f0a2a39560a784da9ca712fc34184b89c971d4425f4e438af60fac02583d09c7f1f4c3f183aa9b770bfc6dd816110ce1dfc97b4e338b9a09e48024e3186360842715c57d29a1385625084b89bff0c6c1744865839a206440987af10c221942f586529beb027404f83689be71a3ca7f4ddf8a7614e421683e31b67004c2054db1806600b475e4d0584aa05541b14cf784060b3c3e587b4907b085c95747a1874205fc71542d7aaa637220ffc4cb273507f66db809103fa11b46e9803b0ada07fc16b8dc51b66373c6f982f501ba07943d287ad0f9a1dfc08381651c2a378c16e84910c4a377a16bc46d0f4215b401d8dc51b66373c6f98def01ba079430f87a50f5a1eac3e6877f1086093e16e883906f6194a0ffcdc91b6e374c2b6803b03fa11b40488dc51b66037417a824f1bde07fc97882d6849f0bd41b6856d007601e46f5824f03ca09cc209883c99db1d241d587dd90e61a62371c86b0d39093e30f80dd0766073c3d287ad0f561f343bf88431072194c2ef87a30afa093c37147a19bfe37d41808e5285af0e841d181e503c6099410a83990cbe0cda0ffc46d07420e8c083815d0736197c19c41fd9ba61e846db8db31b9207f423e84811bc637bc3828db083fb02446e281fd1b7e037417a856d00760ecc03c83a1074633b467b8cad05ae07ec0f187a50f5e07fa0fec0dd05ea1f7403c83a1074633b467b81fd19591f7623e84811bc637bc6e486b726c11e560dc8d048dc7187c16d82dd0ca6194418894750dc61a7443687dc849f187c06e87a50f5a1eac3e6877f10860b6c16e8839020a194c3288311068e06d4282873d02da1a74436879483fb093c0fe4dff85ee0bd46ff41fd8ada00ec1d981cf03f607f4abd4e2181c23882715c70507353886312844e8f43373c6db80910342069c6e2818105de37cc3d04e15868620f4706c4131bd507fe03c81cf074207fa3d0c29b1c1907fe0ff81fd0f421d642e4808b04c538361d08e0598660dcc5994df3851237aa002c00505b9379e35b866a9b631adc3344d938e921a641d788738fda21ca42dc749075d0ff69ea8706812302446db83fd2abe01e40e783a1074620ac6eb8deb05ca0b9caa0801b0c36152c1318de710b637fc7508e31076611dc2e68e69046e08e46d88d931d55379e4158db307420e8c17282e70a96006c131861b2a8237ac1fe8dd309020ecc03c81cf1b9236fc11b82390b9a36546f38d9390ee15f49bc4d91a5a6080a1fec3fd0ad2158c74243fd87420e8c42d85651c323ab2048c2d1012215b42b58e8c812337cc6c9882b07fa36ccaaf8ddf1b2200ec0488079042e370a6fbc61b05cd0246180809103c50cf61d186bf0679375e1d083a31c31364e41583fd2abe0b4403c8d931cf637e401b8dd710b602440f182171c75024630e847901be0ee403c81cf0f4a1eb43d588130efe210c226844f25ee041432886530cee047c36284f1028206d439e869d25da21c402487e103321d6404884c69baf0c047464dbb88f2187497f485b85a23a32415c3a1074652fa1fec3a1074652fc6d98dbb00760ecc03c857d0436557c415885b0f4a1eb43fb8df3090221dc1e183e7102601e40e78ddf1b2a375c06f861d00aa1e8c226844f09420ff41f0842d1bb537ce1d083a31c3237ba415cdbb007601e42be83a107460c0417282e70036186c2a5862d04c638c46f9882b1c8537ce1d98079039e1e943d185cd1d5936ee16883a1074636eca5f8e8d060237e26ddd55f1cf60ee403c857d0436073c1d083a305ca52fc173801b1bf2186c2a5803704c6216c71387a50f4617347424441885a11026d5c28b255d369603b938d0b4d213e42385a6907b)))) (q (q (ReplayFast.packedGroup 6 0x18247eccc410c8e47f2634c2db18d215cc8664c6998d20b6c392872d0e121fcc8fd4c6985b64334392853b0e5a15cc38491fb0c8237d4427d209243610547e94641a246188e1c0836f18d10b6e42782db0c82188a79fcfd908263f5a320c283050a3f5c91f84131fb1188e304853b0c4619046fa8f3992ca436420d8f7e92cb10842098f8292c31cb4a70837f16811906a8390d08c47182410a8573045608dcb0d8c410ab218244b289610e5a1c943848ca30bbe190491f86228c8348e488f86410c8e15f4ad046238bbe104c8908f39248215f41f68641294e188a427cf3f109e15ccb0c484f9e7e0b6c2cb872d0e4a1c242ba82150a7608ac11b884f1bea43c484ad095246d213e11b822b042a213c878c2812c3a0b1c15a8f971fd63e44764484f842a156491b92db1e7a43c491e857d22ca0a7442796169e7f3cfc16d56058a7a14ec29c960506363a441744f3f9e7e438491f8f18aa0f31041b78c64a2730af45984fff8026020279fc53b0ae608dc79f91391bea3ffc961cf49204b3d5c20a8ec89fff07ac2b9822b1e7e409489c872d0e4a1c2429d8df50a7a541c7ff92711fd6496c17982ff0052031404791e120d64b0c073830d1c564dcc3db815d0ee202b27ffc0490a7a0fb49d382f305fe3ffc20a8fc11ee24b0c073830d1c56044c3db846d0fee21da7ffc2150a7a15647ff91e920ee031496181e10666192c3248ca4aa0f14ec29c95070c0610cc92883eb1869583e0cd81a501a9541e1f68c34a74f49c49438415201944e639687250e1214f4891923f22724e9c20a927105e60bfc8f0958b20d54e9e80682f305fe3f04ac58f70a47f14ec29c91d3885e180a89cd28705e60bfc8f4958b20ed409639687250e1214f429d9145225e40946fa9139082a3e5a888c0eb05d1409689182f305fe4444ac59024a24731141ba8c329e7f08dc10a923725b63cf429d8f3f22ca43c46fa9094a1e34dfc84acfdf082a48fa79fc29d1f2203147ef42db85b63cfc3049095043e43c4141826d211a582484e50f1a1a214ec620836f18ca587c84784131bea4242868d0d108423df284ad61917713cfe16d8f3f043e08a4b0990949e7f0b6cb0c8f3e909f3e4496982c7109d3e4601783ed0ecf0124acc876700ed3cfe16d90d30a762e9c870836f175637d478cd0f1082a3e226fac72d085e37d42054e718392060216dc72d0e4a15cc38482db0c1239c414196231946582c10f86e92c3e44c42108f989ce30b6c304872d0e4a15cc3848e71050a3c6410f8f912c124dea78cc5eb182d39c63048bb9043e08a4738911f08423e42738d6150ae6587ca8381ef188200fc79f8ed105f23c6216dc72d0e4a15cc38493a705b61fce162961c85b758542b98559246e491c82e923d007212041e187f10fe64b4c3ae960f05b6448c2be9617056a169a16dd2372c2a417401c85590ae6491c24083c30fea210c3f887cd1ce217bc0fc961f2a0e474c30f82f901ba0b6a9d3c72d0e4a15cc3849615274e588c10f96292c16587c8a2902505fe3102b14d3a70e5a1c942b987092c4f0b2cb115625823e5162b11cbbd07022e9a9d3d237247a583c5d6523d87da0f9c91e8f3c8d2b01541f142dba63e0b7416d86530d2a19e49d386c72979588630f80dd05b9587e29e853b0e5a5824b028369063603bc174560f8452583ab0ec38506fa34c2b0dc72d0e4a15cc384960dac1a328ab0cd61905060a047c456199efa0a148695617ab3241cc79e804d247b48f4983c433260d582629d85392c11585602081eeac2714e4a178eecac23072406a560fa62a3cf2adcc0dd2b7158361c08c40ac17328c1ba8c64ac13083cb03c01304bd581639695f786ca0d9c04d825eaa0f14f429c831b1c62005417654a1838252823dfc2790f7d3a9e0198ea69b77158c6dd46238ab6188a9ebc4e327ad4ab602d92aca16342c4a8354a9837a52a2a1bc74d286d50e60e19438855f581415755c189ca57026d5c0331b554bc61d092f0aa1f1394a875491816a5242a26c145289951de0e19476a7b307549ec45278a2e149a444c2b5111157a613c95f6abb3049caec54ff8d1e53fa986c02d261938ae1108e2a9b6300ec6d84877876621daa9ec03f2bd14b1e24a953c8a3f147c963560585720acc48d560385620adc48d42af912a0abc44d560183b60764affc3992bfb0e7cafdc14d06d557e60078011276557de04685cd04a10456020817f022957d601e8112abe7160c2c28738abd71424af555f18cf20c5aaf7c23f0ae2091aaf6d3eb101e10aaaf5c4532bcd57a611d9344abcf053c26b55e58e621cb431c93b2abc701741f055e1834606740c1445f802a049422f55df8ba2103aaeec58b07c5576e02c81b0abb3081c19751f18226060a8f3c1c9017206c2842c237010d41ce2be8202a083410417b82f520e54106820830123cd410e84291f10602410a842c2f705ea4212aebd25124a61b9c92655d587da0fa489a53f984764fe2ae9c63105d5574629180bb0361573e0df8134ab9b075c1dd8593267d53fe24694fe91c723844718556942306e40e181bf1421572e1b7837316c957262ec809f0a161032ae3c5ff0aad571604e84cf0819570e392872d0e0d52d628f94b4ab8305040dd816cab7f1d1ca7d55bda7d20b2caddc83b0fda4cb2adcc61f05b556de1b68180ab6b18b43334b8f971e) (ReplayFast.packedGroup 6 0x97c98b526dad7a14ec29c860305b63ca491c819d085e10cc0ee87312c4e166c93a926d2d82108c7f44f299e52587ab69cf251e62108475c4f29ada614ec29c8603085e3ca4812cebd1e92106c7a04f299e524092b69c2db1772077429c823f2cbe5b4ab6bc4fb2dab0dfc99756d383ba09242b796d2a4eb0fa493a96ab1fc549d6210841524e93ca62098f28ada75b2490496d187d24852b64c2bd2d915b3e24784b4ad9b0af461456cbad5a0f52b64c72d0e4a30a42f19635185e5b1e1b68708ad8b16041ea56c382b205442345317857a4c5c61456c18aea499c0c782d8ad7f0ccc10953179662071c9f9836d06e60da460f530d805a4c341f5804b262d5af6b4096b52c515aee095832ead731264ad456b787d23fd2b5ac2c52c2536466c887a4ad6700540405307a60e5ac68048feb07ce3fd2b57c02d00663b22b04d0091d920fac7fa527b9eba49b41f4927aaab7556c3d452ed8b024bb2ae0d285201210549364ecf81de5a225dcc2db177209ec13f92bf04fa58247cb8217058a3b3a5dcc2db0dca2ee411195c119355a660dc838726a959ae41487e4ab832b443a79341aca6528417d8c409db75a4c3728bb89d9f303cb298aba831f1afcb35418d83ba3b3c76d82f51e4105c69a095c082df05bc0c68170827700dc95741378276063c09b552baa5614aab3fc19302d53f7e13d827f04fa3f7ab16c7d52be14906b3f924117720b2452842dbac5a5a6416d56ad894212f2b4cc36d058a5a62b55c4bf097a122c25a56a982a219bab53c74928913f567ea828524595a061629680acb35964797821f1de55966114821d223543de87b96591dd942869148f3107da48227bbcf77214151260df9448a17b43ac80c82f921795a9698083309e333c6487056a380a212d2b50d4ff09795a76b4e90b107ce5994b4fc2851efd5a767c0828521d159fe162967ead3708dc98a5697858a5a5ab49c2c52d255a66b1a9686ad2f0ac4664569582b20daab49c2c105622f2ab48c05f041d3b7676e821f1dd5566643983aaa5d319e497494a8a14342841358f888e2315f4acc87110b4d3dde142826d1eed5a3e7678eee9c7f1d240df8e3ead1b06fcaaf4f5fac6a35ea7a9d32f16192abe3238aaf0a551d7e7a98f5f07ce3d2a0a3c1470ebd3d3e1e38f4ead17017425883e4ad130d4c175568785623382b42c2b119695a0e694965315e559f60e0967cad030b0c1588a64acfb19e408e87472cf959fe16182c1147559f629588332cf71e1c3ea886d2cf51d9e0158766acf757c409a82f90d3159e607f8649061559de25c8469096959d639e86470d3159ce0298051066159c63a3966f838214aab32d66521ed59b64088870a5ab0474a2c4203a5aa080a98dc7b70ff64c6ab35c6b70ae959a62198602accf570c1cf5665a1d20f9c870566387d2437ab30d635159d597e219805f07c5597629d85390c05596e3ea9518acb30fb48704fff80163ffab2bceef07d243aab0bd617218d595602581e0ac2f585c8664e3f9c7e5432402c8050a55591e3a39582ac5b591cb1682daaabf0eacaaf87e6aca706fc9f95651a40e10847e8564f8bc63112b23d6472c9b0af455e564b838e560ab24c1bb2b05591e16d836d057a06fc9f98c28ac8b04746295643a7ca14aab20c67d2c7f0f1c253563d859a284ab1dc52b01fe4f92b1cc3e7242d58de09a819302d158d60e393f2ac572b440df962aac670b345215239a47258c60d580d4ac5f0fac1f69250ac5b2b440df962ca65f4fa49978b68ac5b0db4b15cc9b27e71d3c9f9538da71a01dab14d0f114a1589e15e8c2cac3f0af4610561d9e6203147e95613857a0b345204fd9859a295277cd4f708d51fce1148ef88dcb0af41658ba485b70b6c3f986e51fb20a0c86282832c253f6616d87f30dca3f6437290c72c2f10847bd5583ab0614aa7ecc7250e5a1cc42b985710e121b04b0b8ca319423f64374922a9fb315cc7ec56178bc65832b09c57123f1517607f8b3aa47f10bc96e46e58dca15bc2b990df08423e1a91cc53b0a721cdcb0795d10c05258635b84be8dcb1cb439287092472584c1418961247e328c37286ed0dd243e42dc8ca10d3e21c4a2e8c9aa47f1cb439287092472584c91f86e92c2d586e33c869cac2f0a0cb06c2bd185d48fe4b090f9047a0a0c91f4961850658341418960ac2748e486852db80aa4e22920c2cd059628ba91cc57124821cb4392870925b6586c91c92daab434ec429552db8ae248f2920c28505063f7291ed23508423f724b0c2cb0bc62ef23f9c2db12c21fcc8668571245131a61b380eb0cdd25862b7857321ed1fce16d89610e5a1c9438487f305b62584634923d21ee08f477690e1248231d41f490e9086610f2920c2db12c21cb4392870918d248f487b823d247f0af4166853b0a72180c5208c2f01760e1c06a81c91661215e4368856a47b1cb439287090fe6586c91cc2bd2437306c1c08c2e98d31cb4392870905b625843f982db12c231a484190f6a1b320d4429860ca1071afc2e24c698e5a1c9438485712c2a4a4484182ff2c4e31024b0d2450ae2434a16dcc6905b6258414182851f8925962f58d3092c3182429d90d90ae6431486395071882258412f809f12c9459632e960ca2470e0465150f1857630aa86cc6090e4a165c39687310e121b046518ca121b21ba4b0d90cea1b3)) (q (ReplayFast.packedGroup 6 0xe140df85eb07561f9c3f2886d108a5bac6595733adea07aab98d4e714e95bd61c29652a8bf13e43a08ae928be5bd2983c0ab260d5bae32396eaae4f07acb93972f85820ac45594ae18e8220cc4188821108a50f437b8ae10c9612dc56f572d95d213e43a0852510622114b7a8ad6ae4f07ac160972705622f22b93c1c10e8214ac41d87ed0562539c5df480d878e19f4406571b8916136a9dfc647277d5b9616082b1178951c625e92bfa57e12fa241c381265d07ae0f59711011e17f430a971b090659826fac4471be5120e29c87250e625cb424186c10ae61984b028241049212e402980d101a65b94095821289071cb42f783332e4e37d46148c7d187e314c05a851d037e539c08e87e70fd61f8c3c6881d102204f4a48948f085632541fa83c709b61364647844708a6137464383c10c96120a6fac6df0a761cb43a081c10a5620bc41d88090fda58d4a73836d070e486c3208c37166652446fa814d28e230f2b96cc9d2e2629d2b94cbb72e262e9ab92d725175958e6aea912c9def089410b8ef6ab071d04a2c522b89da13e464a41ebab06023cb94971b0b6e1cf434985fd0bde07ac915972d07021cf4b3081bf187e30c433c9312a45712f425f87312bb25774a7f920b2c7248aa0f5c08f0bfa5c44b8d95830b6e07aab30cacf157e527e1c0963483d71a4c19c873d0e6212fc25e812b2e5e07740f5822b06620b44b989661037e594c1d58c3f293e1f9ab98c6df0a8214fc39a8381070e190459982df03925484a71572f8a7215d4a7f9605acbe1a541215583811e17f4b0297290a721a4c25e86470dbe17bc39896e7157e560cb2984f92d7604ac374965f2d564892b02d6052e215cb6b3081bf0756594c3f387eb185231f4629886d102202d408e961b08560facb53572b870e2cfab02c6470d261b7c29d872d06725b9c55f965306da0e1c3208b332c0a05340e494e106ce097c04b831d24d95ca6562972798e65c4c61a55838e7a1b7c32396e718362afc61b8c31038213e405a92830cf257b41f59582ae4b0adc610572381ee0602b8dd71d2e365c865db971f856e30a2b8ecab1056e2af2b8dd6530702306c15b8ba6a77f1cf427c81c1277e1c6498952bf88a637ca849c229043a088c84952018e7a19149004f77a57e3ddab8cc2b114c55c5e1588a14ae2b0db4b1a57138e9e06fc27c940da81a539ab88d6f9011d5c3e3968725185a5c3632e87070e125c2e26e970986da4cbaa14c50b28515c1e15d8c22ae0b0aec617570385762af2b80c2bb18515bfe4088417291d5bf665b8698adf70d4412e56f98bfa10fab7bccbb05a63302b7ac747071617ac32384f90ded5bce3a3852a8697029c59c43158fa61f6418a829d0695369e9f293cc9483369cb7982c1056e2902b79cda7145e0ac45184da785920b0c6d356f182560cc2b77c4db09161452b76d6ef2dda2d9ab77c0fb01fa3452b76c0ff17195176b47945d16655a3e07d80fd18711d9e3b39642a17f018c1215043838214ac418879301f6590ca508193018a05a25f1c11f17c5406e821901b217e43e2400c04b2a9a200403b418d831a5a3ab75c6f10e321a6284dd09b1ef6099c7ce509b84fa09ac84d460d8c1a215c34f56e981f604d285fc2f9060242fab73cc3f0c8e327a98dd31b25d93c7617b8f1c901b203421556e58a8214fc29e87370e6a1cc425a94f70cde21f423456e3823a4d02b70c1c92ba14c3e08f84a7261e04e2b6fc0ff18815b7627e8387265d5b6e19c8240a3e3006c0a591f0894f047c25356d983460cc2b64c11d2be15b061be9634894f0f1c33b84a6ad6f0e0cb2956af8382544a85ec74b0a55406e821901aa083410485e54a787f2529a98ed31d0ca55946618836f188d568e618837f16693b6e59a8373188d1b9676d96930dca0adc615557187da0fac86b54b3ac3e31d2983c0fb02dd436655e82bd15a12ee62cd90d885b70b141588ae6811f2ee4a599571047a0b6c047827d04fe4c1cb4b55718a7614e430182db011e09f413f96971d923fac21996b6a9670b6c047827d04fe3f4a975c849025949b639b87350e620cc41ad81b0a1b31d2c86c852aa40313fc37b5165a96604d2047c2db03ba2ee4047806324022b44975823d24da0ccc62a811d0aea19748b28ca329eb1d0ca2453418e9e516298bc1bf01f60dfcad18136a4db480493652eba4024bac936d26d19414bae90087251772023c56880630e6216e436086610cba31046448ca301fe539c9fa8136a4db48040478ad100c60b6c9368c9aa58703bc0d8526d8e924d02900c2db2402023a91cc679023a4baa900c74d057a018cb268c292c6a528417d8c1a9f971d2ca2c4f55aca248a2794d2dd109f4adc7e98fc708263f2a1dbc3b72402482420b9204876f213c2108fe2811f023cb5e8c9b2c6a48e40e48b4106fe3102047d61f24da3ca45dc821505b607740e696bd0a7a14ec2ac85390c0610cc21792c30b720ccc121821324723d540048045002a072430482e9021e5abcb048f571db23c7c95783b7011e0374ab852c38a7614e4301842f24da589c2cd8f550ade5b249614f559eba3d5420d8ec6a4eb53d425f526d85b62ee4b5e81dd0a7614e43988603086610bc93682430ade16e491c819d24ea5b2492d8feb2d5621ea936d6bd0a7614e45dc8f290e5a08cc91c960f039249b419982130026) (q (ReplayFast.packedGroup 6 0x37cc22393e5090e174c31d83692e020decba24bb983460daa0b7d6272d9a07040b7952b0bde12fcbaa960d0bc62ee2baac72d0e4a1434ba9c65b0e0d05be0b79626ae9f0af460e571189fa5d2ab24c11d0cf25922a95d6cd0382589cba997112a5614340e0974f2b8554aeae396272c1a191ca955753ac4e05bcb66575183ae076c195416fa27206d40b7974f8c7654ae3a2961f0b3654aa5dccbb92c3d05be3a29139036a571c0b7960d01f65d341b684fb2e955d3639687250e1105be1c6816eae9706d49f5883310621e1c3c9967facfe04d20b7c4fd0c8e05bc9f55749857a309aba3c3e31be55d1615e8c1eae235a3cb13808f0cd6571c32496270c0a023cb0f859b078249bcb87c5830b795c0615e87250e5a1c24617568f857a3092ae3c2bd18354eee0e0968f193213dc9d7819327754f8e30095c682674f8c09954b7825652dc6f946e388b2579a253c6e3094d0d160df8344adef21b4090863b29f5598e4a0893f0aad592607f86492df952de31b8330967b517459e86590241520625b945ca8ab568cb1a47b38b36586a1a2c0fb06fe569218bc45909a503e633c811d037e20cc417883b0f0e1f54436883f0fda04d409c8319062e586c1d580ff01f201241a290730f660b72a11d429192d502e1df83bb09691d9e3b3961a967b2cf4b6b8c3aa7cb076c1df86370aad49ce1728638a1cf5abc94194812c35255646788d10aad25464a789510aad19f64ae895f0aad12964a989550aad048633e81210e5a1cc441087d509493d3632d870a9933070407e93e5275d3236b3190e68dc719dc40f86e298f7115425f4c71a8ba2afc5648101153d1a7e22e8510894b1294a5b844705a218e234dc69f0e2a1a6a636c7050cd1227644e889b0aad31ae33b869c98470adc6124ae394a60aec616486998420aec5244829ae02293a405cf4d24e60fb492447df8e82508a3c8c1c706fe51520f5c7df289905c63a3964882df20cc418886d108a1a640b6c71926f9023e396872502da023c0b781eb0cc61c24383836d09ba141c286972d05622a84571874f038e02ac0b841eb811e0ac4047816d2e5a05bc6388ade82df023c0b681eb05622baa047c16d03d6023c2fe872d0e4a2b5455e8ac702de198c567870709ba141c2868acd153e52441fb81bb10162024414882f281621a20b7c16d03d62b545648c71159d05b60b782b102de023c64685fd0e5a1c9461186630e121c1c1b684dd0a0e14340df9653199e337c5a783f7015605040b687910f26209c3f288690e260eaa611c16f011e323464c85b70e5a1c943988c230e121c1c1b684dd037e31ac66984bf0d8232cc19980ff19760474ae787830f0a1e1c3e987930fce4c1c1d58b4f0e2a0e4cb7b831698d73234396872518461c1c26e8c6a9847197425f416f811e5c446468c990bfa1cb43928c2302de198c384870706da1374283850d18da594c63e4c6d86da06fcb298c95167e52440a0880b187e1e4c07d816a82df17f40b781bf0e5a1c946368c7d18f61d3c27983c10a5620cc40e965306da1c2461b863b01fe1222636c5fd0b6e05bc0df872d0e4a1cc428e80b518da321c1e084bf0cba1b0461f8707066603fc26e96452b9e1e0c3c288090f1a206ca479491027a12141fa93c9992a111c26d4c6d837e1d3c295882f1012523c1fa949118da31c62798c6b897e1cb43928c6a98db1cb46429429167613ecb6a8c3898d71974b84870882df06fc396872518e631ac3a7816f18da198c38384dd0a0e4facba18c7082df1d3c0df872d0e4a13cc2958833105e20c440e88090f265244a478c7107ea50a459c93c901fa316c0ac84db088e121c242863b082a1c241b6816e984714ec39a8c291842308c0e0874f0a5620cc410970f094e306cb298c272cfa0dbc1bf8c1d183e2cc409594a303925cdea71970d812e097a64ccc9905623264646872d0e4a5cdc331970cae87203ca485737991a32643968725097e1974b86c7090e0e0db426e82b7265e2eda64ccc8d19322b7439687252e1a323464c8add0e5a1c9425f86630e1237d61b69652993330845d280730e5a1c94614874f2ca652841b687091836198c07f8c24991b07ac04785fd191a0ac4ba04c8d8bde30bc63c8c83193e06fc3a7852b106620bc40e880928860f141e38c93193212dc6228c8d01fe13cc1e097371bea121264ccc79193212faba0cce519725cfe1be9652ae7b5cf415882c1179d5cf661782b717795296a2694a529215cee61b94911879326639685ef0e62329464f8c830e8e07042958833105e208440484a72922510ca478c9319320f141fa84532e73136c0d184b4ae6f323464f8c4518b25cce2799732ae6b03fc07e8b46ae6703fcb93c1c1023a369ab75c0b5101b04844065641823e51223cec7db0f393366422880a95c3047465d4add85620b045e4438b8716594a56cc38526a91bde43688452dd507ae0f5808f0bfa1854b938cd92e5a590415887410e4a1cc456d8add15ae0e140e385eb09f24fac4188ae1108a2b6437b83332e695cb61588ae4ac8307ac1588cd92e5a07aa66cd727011e18540f585fd2e665bd415887250e62331c6678cb30e860e142f594e70fce1f9441088452e6e334c33084b70d823364199811f2c8232eab9bc4ff0c961bdab9ac63b0d815cce0f597332e6a0ac4671573583d60ac439e973303d6) (ReplayFast.packedGroup 6 0xccc18486b32c6a1cb4392836d0e124de4b05430985a21c9439886c1049218ec0ee8c4101fe0c22915c19b039213645a084dd01fa0f0424250e78b061702702c16f2c51203e4079442984f2ecc15b8c26992f06e41bf83aa9917075c0ea823e98c3117431c4c51983a0aec522448389ea120a621c731025637ccb2f833097732ee44684c238a8a152c3014bb9837e1d24a7284ff07021f743f28719108a4df25a1c0fb06fe10ae0da842b075522762fd85f9011e22745a182bb12752d0e2fd85f9011e22749d982bb127925be6118bb092bf309415d8a4a91a35c1452a442b8fce1fac3c387972cfd0c5e08e86792df90c1e0b7808f0e5a1c942f7830715a22af446788d115a62b3c2fe93b3038e2b1c18b842b153e2ee43a3851715aa2b14295882f1012510c1e283c715961154af58df3159a2b043629594885717f456381c70e8e233c46893b30e5a5b74b068ad4862f17f45638acf038e2b4c55e872d15920c5c2158ad509e6149c4178809291e52441fa9429159910ae0e384f50a4e20ec3f694e5157d0c5e5648acf0e8e2a7c9d7883b0fda2afc1bf8b68860f05bc047872d0e4a0c1c650896b12de32749d98317168610ac4af8bb98a1a196cb8a870a92bf29d4b898ca488570c5c5a185fd190232743a781c1185a1cb4645842b0a5620bc404948f29220fd4a11442b8e9e070465284f527d620ec3f69730862f30b42fe8c81193a1d3c0e0896b12de4ecc396842b194a257c27d93eb105e2024a47949107ea0c5c64b495f993a322c3a7935714e910aeb6e8c9c860f10ac0b7808f0e5a1c941838bb9193630a44ae895f0bfa1d240df93b318fa310c59f84bf0a1a196c385836d07260eac63187eb0fc61f843ec84c9192a116428f44c987ee0514364932b18a21322621c95d12be4ecc3a48c43187d314622382d12bc9310e2fe8c7d037e0dfc07d83ab0fd61e5c4088c4302d604f40a08c950a0e4cca0b5c16b02d21064a474c43837e0dfc1d587eb0f2e321c1a293171886064c08f8063192a4d6c647845d09ba583c9714bb997720c1c0478e050bf217ec6308c512ca6486c32d96632cfa410a628c5fd0e8e070404790e72c6a5bcc419882f10da202490d863b0c561a6428f867918a1486e1b6974ca1cf17ec2fc874703821294b319649208531861838bb90e5a1c946fa8307177238142fe808f2436439c315851f2ca60db424381c118c25bca873c307177238142fe87470382023c39687252ca60db424393c70e1613749f58c61905e2024630973b18353186873836f18c2524462e521b8bf617e43a381c10e6e1cb439a8731094a598c32480ff1a2e486c9d992f503b65bc44ab521b877e0eec6f989589c0b05bc047872d0e4a38146fac50d1bea1c32702cc8909e64cbc1b695070e120534a6a4c51983a312ca488c5097731d1c183816f011e1cb43928bb91c0a486cb29836d2456196c384522b8bf617e4b3188f70bf617e4b319043276604741a288f4a4371d1c0e0872d0e4a5174b29836d2b46047433c81352dfa1e1c31d88330e1613749f54e0596823104b268c5497730c1c0b7808f2436594c5dc8b37966e38125dcc36d0bf617e4396962d2cc62ee447bc37f11ed2ee639b872d0e6a1cc49d992f503b2076c5dc4b3786fe0dbc59b521b96825b5c620430782de486c64d85f9060e327c61f94e70fca21143f3886d07025b9c3a4872d097e1f74a7d8719191e4df4af5922a860f1cb43a481bf193e2cfc1c383ab0fd61e5c3f387d1187e0e7cb7380fb060e0b449df95f718c54efe28293c0a4374efc19c921b2e7a122462c57018cce4a8290dd6530702486c61882b709122e9ab26c11d06894efe0b7964d277e023cb8086412ca55c066fa8486adef0cb41958127041d4efe6518c4107024efab26d64d188a5b5c5a2564dadba5c4c599562d85c257dab0fc375188d584e0aa825eac1b13ec9f5882f10125244a478acd07ea0c5e2838316a7771d0407d97108f1f58b43c750f1ad2237ca821c94512864eca707c72d0e620b845dccbb9066129464b889730aad10ae0b7808f148220a4571952b208610ac52893bb1933122452247dda9ce191c3ee448983825bcc9d8848888572b8ca9588290382290410a816f011e17bc87885fd2e0e02ccb79882f101210ac64c82bb1c1d326664c952bae06284a821c82902de023c8218a5106724eee521952b144a4eecb29552b86fe594a9ddc36d06de121c523535786fe4eea821cc990671383e0e096f310661e1c3a3893d127630749d996af2dee52a498d4c999c1e20a48218c991bea05bc878808f090e0aec87396349e9b14347a650e786de307a243c5f90e5a0534a70836703b2097c1708486a0871d1c1bf904299330aec598413180c604c2244c74721cd121e00f93b282df5934243816f0e5a1c942448c990a1a197c3834c999932571a244c4892b8d4ad62a6860289133264b4780ff2d9a070430286e5090e1d2c2958833103a1e1c0b7872d0e4a04d408e974f0666587c27983c10912412c902863b02fe1c2264cd6cd03821d2c295883b0fda539cb064487ad9a121cae3913903821d2c0b780fb0a5620cc3c384b726ae5d22243d1392d9a5a3c3a593af1066207427b80fd0c0a1b940b79613011e1cdc39687350e4a1cc495a8c992e96018c08e811f06da5d3cba4833325fa5aecb0793952cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x517c575448785622ba222ccaa902022bc2215d6cf09790e2ea8884bc861318542fd85fd189a023cb0284bd0716090c1248339064237cc1df8308871717e42fd85fd0e6201ec34a834f04822344109434f867208c46f9812b27ca0cc207cc121056203e2184c6150bf617f404787312c0a090c25e81d7127a4eca160c4970916579207cc89d189a048407c8ce705822d4418496870e5a1c941a78df519a90d3e0df81c909e6149c997883306e21e1c66194a3029a174c613430981f22274673812119d206fc56c87eb106e5a1c39e84f927d50b0644e80f902420e0ca04968681f3048407c895119c503e61c585fd189a0484047872d0e4a10ac3a481bf01f20c241d582c10fd61f8c3f087d9130a333c4c38b4f27661434252865b19be1c2c264839319810c261be8cb2858306fc3a483ab0fce1f8c3ec8b4f19a632cc43687d10f0e048404780ff06121924b3c813519761a6413381930e320d3c6608393090d03e62158121011e03e4b29836d06fa0dc416088f908b20724286938085831cb43928f4d168d03e609082c10856023cb29837d06e203e447c8459294607644bc93b288b325fc4be93b281f3594c1b685ef0c362d1c22c8cad0a2e06fc3a484f301f24faa22ccca7090e32a2215c121011e06d43a4838307561fac3cb8bdf085626144c393b3070617e42fe872d18a213742778cdf08b24f44269442b8e9210ac6694bdf97be048247cc8f911f64eca627c63b0d350e2e0908c4f19d6338c1c58a74989f0484ba0808f189e048439e8c7b037e0e1456c87e5108a31fc3968b4f130a261c2f593b3094a337c27694ca98ff04841c28cd30bd6480263dd6f5024131be27c932e989f313c0da812119ca0e0c56c87eb0f2e1414628d3071965313eb5b8120989b048462682c32e2d21e643c86f4989b04841618c4d02425c64b9f8a56989b0ac40904c3b88ba49ca615c1190661309e39b873504be02dc0d880d502324cd259ec4fb27fd134e20584d290af215c34d4a5184da3e924b3c5d304b910ae1c180fd0a0210aa4acc677023e32dc34e4957ad3a09f4b58460d8c8e18324a8d6c114e924f663d84b4913b0b14090476783825bcc419886d0e8e0474a8987672505206e95d937a8f0b542ca8446e38c760c2a252c5090dc51216283815a8613047433c967a860f13dcba5416f89ba127a090c30702de255c2dd85fb0bfa17e404787250bde1cc4242812118fa30a433e8c73016a196425b86c1191e0ccc4068c528243023c183816f12ae12142dd85fb0bfa17e439285ef0e62048436084b70cb2197c49e895512a20c244ac8a5103821d044074121860e05bc4ab84850bfa17bc19984b702422af45638ac1158a5bac56541218bde05bc2fe8957060e12140478333094a12dc32c874f038e1cb4a7c8785103604849f9852b2c860db44198b3d0a1a20b2090c74f038e227409088330a55227661d949f1925206e6258c1d101e313a3c2c6590e5a312461a8c6f02421f9c4198b6929ce4fa41b68c7909ba20b2252c5fb0bfa17e42f789510612256482196eb096e24f2242c08f060e05bc4ab84a50f0a227456784b90bf617f42fc88d109091e165678333113a12162fe8c7d185230fc6438c530a3a02d40df80ff023a04d43c187850f0e20243c6881b0fce04f4a738c9f0cae31cc64385fd18fa02d42f7842907ea1cb4ae183c1292213749e48484913b17ec2fc867c894b023c183816f12ae16ec2fd85f90e4a1cc444e89670d8212944aa86571677598456a44a58bf217f42fd89670b7612e44688b3b0949234639895d925fa04acaee93e509691296398872509721b04252862d25fa23424b3c33311a2259c3968725184e2afcb1a848306da2b5432b8708984f0ccc46884b916771d3c0e085170bfa17e49f9852b06da20cc41787871676573c07b80ff290230dc60d81c9016a1e3409e818096770db4396873502320474b28945503925cdca7049678bf617e44aa90432e66598a468cac9189a30e40e0874f27e65b5c08e836d06de2cecb218c5f03920534b91489d860e05bc4ab85bb0e4a1cc4a95895f038222744b386c11c22195c468874109ea50324b3c957060e0ccc4b3811d18a1259e70880ff038213cc6d3489d913a05ba4abd72112ae5c740b785fd060e17bc0e09725096e309c4b3807312df047c9a04967974a2ebc3a7880e92b325344a5855692af5c740b785fb0bf2023c398895912ce5c944b78957056e07045d38ba90e9e0474b1d4967adee4f9425c90f12d7525664b79725060e1adc4ab81c1056e1cb43928ba709064fccb63973c92af2e9460d807301fe1d3ca50493d92b2255c9d94309927a24ec9d9416f82de30ac183808f15a20c2463f8c9b12ce258c30085ff0aae1964620874f037e14ac41d87ed29ce58d490d8ca298ff31fc64d4c9190221faa63fcc7f037e31d42f7874f101e12dc648430982de2b441848c9b18aa047464481bf0e9e5b7cb21430982de38143728307011e0c2464d487d82721e0c4049442903b162cb2f430995a20c2425c480f878e203c295430986661cdc39687350e4a1cc4b5d92fd272a0c242ff93e52cbe37ca184c7250e6e1cd4396873106665aec9ca92fd02561d3caec8c8918ea06fc4b389632bba180c99e8df30a96174c295844701e620cc234881d245621f43378c89037e1d3c29588330fa2) (ReplayFast.packedGroup 6 0x12fc649870b0232068c3068ba30e265a9a574c1e92db521f60f5814901f2018c43e8d3b2dc6359243ec0d3170a01ec18485fd2bba01f4031861501a20ce4878824103d229d419c85fd0bde06fc5748b9d1a82338c6b880fb023a21f47aa8afb87ce412a574c5fd0bde1d3c5a9860d188526ce50196e31365261639b87350e620cc40d8842b2d1124f60268cf68c1b0464a2c442b8e6e1cd407592c2876f41f487982f523d905260f580f9170a24f40a4860d11d652b4574842b161a26141db8c232cba354cb1a8381162926164758b850e5a06ac9b0836d06de0a5c5d18afa8c1b07ac07c893d03922e1439b8735130a0edc62694ad0c19354e3968725072a1c34384850d0cd526160f5814901f22e14031872d0232068c0d5898529d223e44ff936106da0dbc14b8ba31aa526169a089849ea70db4a24460d81a206c20a4c43d127a052467e842b1ea60af4b1a838115d5052607c81eb127a0edc08c80630bde0524a748f530c190ede05d842f03921cdc39a95d129c64e0414b829502ee08dc1db460d92fa23e42cd860c9ea703e41ca937c8c1b1d1486091130c19052607c893d017607245c281eb00c61cdc39a8731130a1d2ca2c8119023a5744a71814b02924e04337829515c226ca63fc255014131a639b873520864e049de4c4f82aa5aa25d1c25518d12dbe8fd860923f12d763a683aa927b07ac0318c4f127a2d745b78cfd155613ec7a94b6f8e924efa5aec73101f207ac627893d16ba1cb4392836d0e121c345b7842b06fe2aaa5b7c4dd0e922dbc98388f896df137403193e910661e1c09b84972dd92d765d18b5d260633f25aec0632d4e046408e8b6f15c20a5414d839b06a24eba570c237045a0cba49ecc4f0e8a2b8467e893d038e166c295883b0fda31fc9be836d16b931fe0e38c7f26692b860f58c4f0e8a018c570937d06da4efeb2988f9262e2e1a9d7c32d04620cc29c0c09b20854df639687250e124d6e16c870c95c307ac627806301f21cc406880d326b608dc11684bd2d7631fcb539653057a2b829adc7370e6a0a5414d836d07360d5c9ad4c4f83d6018c4c28ae9189e29d43a79316a6c34d84b1a8cfca6c3018c39b873501a64d6e0d881192d4d201609584bc87e320141f8535783b603bc33753358e920eaa983cb43170d4c0e55596dd16294bd615e8cd2a577105483550c1857a339280ec5e327ad379e87d8d45a03a0be48604d3f8e5a1c94384870d092e379a5b7cd4516de5b7469f52b58c5a0ba25d1cba316cd31fe15e8c7ea08b0bdc82252738e92557a915c0b900c1486e2308638a40351ac1c7958aa39f1d24b46515980b60c22889c2bd0bc63392878c7370e6a4b7a821c5d304c53e961318f4d80360baa702c58b07bd37d60ce9630962702e4093806095d32ba45894d37ac6a25f268fc0170026002410392c900c1343e17891ce96ff47f482482f923912ba615e8ae8927b0af456d442b95e60af456b438b8e6224f20f5c4bf097a07ac07c8731170a347c14a829b0ba62dfc05d8433085e343c06a853f033a07241c596ab096a10acae18457008615d469b8da784aa0e6a67eccfd161934de5c2802500c208cc1db4d1f81f22e1425e81eb03d210f4687c731017610cc06a819d127b12d449e83bf27c533f615e8ae499e7047c08e8d3696ef0dbc1bf838116ed337e25e8c438e6212d449e83bf27651c4eae58d5716e60e3467c4303852a0a6c1c7826283d703e45c286152c1e1cc425e8cdf01aa06cc0ce81c9281612fc25e80f9170a18542fc85fb0bfa1cb464983c52bba12a402f96050012004c00a824703ba07a45ef83390aae136c62182e105a218b4131829706da07ac087849e83d717f42f784dd27e60c0c38987491aaa35c46c38b9d027e07ac1a64303a7e60eac3f387eb0fc61f4440887d919e60c0c5c19443169d33ce685944319650c0e5a1830506062be49b08b08992712fc25e8731127a0e2c6494cdf897e12f42fd85fd0e6206ac02c893d071612d41df8c93a7662e4e0f48574970b07640ea829496ff180c5ca8c9292fb25f46b14b7d96fa0af45a54b538e9e071c9f9837f16a62dfc5c9880f1709333e14b836704c52d860738b60992716341214c4f96a60af45d04b87970e2e6a5cac7370e5a1cd439295f32e1e14ec3014b679a620e1c5b34b87857a2d3a5b0cc932a412d769978b6909ba1f9cae1886d189d2d5e0e396350a5620cc41d88210fda2e1ca7296dd16ae2d845ae943d16b52e1e5c38cf31a0e347ca1e8d0e970f071c1bf8c27170e2e044078b949977198cae14cb7a2260a748ac416983720dfc64b8cfd02d1329eb1a8ca7196e5b745a3944316b932de65c94431a1d329e1bf8c270702510c5c34c938aa20ba263fcba318f72d1c1c38cb896930dfc1b78b4898a331445b3837319f531461bf836f16e931362a392b497472e8c15e8c2786fe0e045aa4ba386fe0e045d143098e6e1cb439a872506112f7e2e8840a95b302ec21e49859b160af4671497d857a331a47ccd29113b0af465947e18c5a4d9a385c72d0e4a4e9424b870c89a71cdc39a89672e1a4c0a02cc05907c513262e9825e890f026c0d84309a72a084a16dc45d096903e609080f905b603e4090972f01f2048424384c92e5a134c047830925a257e4baa84be89a704843a382b115ae1e4455044c9824203e4b9682b115ae)) (q (ReplayFast.packedGroup 6 0x159c6d544a58da61292a14c6cf285158c634796baa9af164cb4853138726535a973c73d2625148e29192e6ac5b3f447e483e71f8d46168c6918307ce4612b14c0552d454b0621995dc8437086c87f4133838204ca84cc00d002a02127d0d0992a124b041388fba84e709cc1458279213d09ce7d082731efd584e2e88406ac1b003c00b808499930154aee4bf797ee0b2c15b8cc8ac1712dcab2560582724fd41d355f980a65352afbc72d0e62568e25a81a309ad51ce27784fb1aed498601a80aca37f49849375033a8e640cc8df5591ab224662ad0d5a1207211ec81755a188fe11f48d55595856e0b2c66a5591a14e086c8804ef18b1a0832307c60f2661338615b82cb19c13b7676e8ef0aabf174c14b4be795760af45594bc197820af45f346118c224cc2a89c58d0c055446782918d044243faa84d09904e64b02a83cba9176e2ac49418bbaa7f7162cb34460fa7f6183aa7dc611283953c675c83ed1f8d53868c6918307da3c1275fcebf07ce3b1a93ec3ed07d249f29cdc1bf273518469fd8610a12701349934ef7853a3e4276ed0931dee3b725e3cbc7057a2ffa87cc56921f1413e825905708ea413aa6ac58d041d3e461108f90a4435354240847724415356905847924054e8e30f8652a20f12d425d4ef1a20e3c4c7788edea20f441c9d19088a20f089c10c9106a8e746fc23c848123453bc6113821b1de1517e30e8652a8bb43fc78282192149514e0dd9452a8ab2fb41b98b2aa34f303c15e8bc89313469c16582b71311469e49b82bd1241467e6f984bc9e17467c7898f0b07ce3c228cfd1a707d60fb48cf4bf7978a0af45fb540b86e6502a21bc437267932f60ed8cbca87b012c0249104992718dc64945658aca4d22a11d183230a0fa47825415a35246c41f48f148d3f1a7c25c426f84de537a94acf77024109be94a915104de42caa06d14b04f2466a13ac275252e4542a05c13f0f294ffe0dc887ca7ef53dc2324c65837e2a925bacc6516820dc45ba53dd8b36184a9e8c1c7037e2bf283cd07908ea419a9e4c4b509794f1e03581388c231d343085309865604b2819d30920654efea0a932c9fe70fa47f953bd8e964fda307c74d0c1d31961c1837318c94df69db961327214d860e381bf03722aa298dc4bf08ae12f2983c53d05d524f62c0893c955f0aec655487390e6539218ac747155d064e3f187d903260c5292dc7472b4256fa92bc5d1085e101a39ac7370e6a174c1319381012e06c21a6d5f10327064c1a64ce9859a33a27f1c5070e0d2cf60e28b3c90f73f8c92b887b0846107c92d5303acd651328f6d5910fd52cf60538b3ca227141c0f54c4d85762b5a0a4c149189905ae3cb881102d521ce4399674a1e7020412150c183b20754148507da60237ca70ec2bb19c92bb624c84be90f321e4a394a5995da2962533ca671439354e45d82bb130d350615d8cb28f271e4c3f294e68643092419082429a7b21cca7d4d3b878a37ca0b6c16d2ce92a1e1668a8699ef21acb3a4ce9857633a2543c2bb19a9297e54382bd14bd339e0e296f299bf071c29541498bfa052421f4cdb829a0e3c1b346ef908a1bba576c2cd15d932f62158024994f1cdc39a915927ba084a649c0f308d131a679983e9241531360a48444988719e45d14c27809a5b1253cc29d2635296652c8a7898470714b234ba38e92592a5abcc2718f52d4e5a98381070e289a5a9ca2d06fe29da58ac2bd11792bb615d8cbc94b30af452c4a7394e6295a574c3d900c12ab61668e1c954b19dc9394a73857a29ca54cc1b501f658da54bca69057a2a621a7c2cd069d287e50f8a80951b2a5c5468a60952f0aec1668cda951b0af45464a6785762b9250fc2bd14b926ce4d98a670576339a4d9ca67152d234646882cd057a2852468ca1f05762b9a43ec67924e51e4666382bb14fd0d3e15d8cc883d71cb43929752829321f407c834f03d601ec0a484bd0f220c245c281c900f617f4aee85f900fa034430a8339048207a462181a30e6e1cb425f87692bd60db4147840701424d0cb1a88e690fb03e41a7814903d621f425e879182561e4243ec07b061212f45c281c900f617f4aee807d00c6034430a8339048207a46218119034612fc2fe85f90e6e1cb4af584070ed20db414780a126865a9c4d94769830e12640c0470b8e5a1cc4b9c42ad816a0ab2306c3e70ed10d3e0f581490c1a01ec2fe95dd0bf217ec385834e8f23034c06887370e6a1cc457081b1052a0a6c1ab93808e1707ac06980d10c1a03e40f482950536201439b873503620d5c634434f897a1cc41a788d08c1b183443e870b15fa2a943a3879115d91c2e0f581490c1a21f403d83090e162b9455486150bfa2c043a485ef2db608dc5788c971eaa1fac4089443291e0f9c1fa92b71f8d1c2e07c81eb0292183443e85fd00f60c24aee8aad097e5c543854aad970a1d1c2fe81c70a5620bc40486150e5a17bca7896db046e07a45ab9635194e310c1b681a3052e4b74a1f851324460f9c902487d961e2ab43a7879114e91c4e1f390408c1b21f40f5807b029217f4aee806301f21cb45c2860d003e14fc01185510e260db414b904305d20d9c0d18cde8c1b03e40f5814910fa2e1403d83090bfa5774031861515d21c4c1b6860c8e27594cb538119023a047c6218d3c8c1b1d245c2807b0bfa5774031872d052e) (q (ReplayFast.packedGroup 6 0x5c5cb268581088a1e8c061938b0ede3c6c01480ac83ff5aec0ff575388425d4c8ef5757899e05d428857538842106c8ec842323ba392422085892e9e5d5c25f9753084215c40c791caaeaf1084baac23323955d4e2e086170c2a5d4c2ea9571270d5d4e30a86170b12075c1de94cf0aae5c5c39c86d30a1d5d3e210842309324772ba0c42d07c54756315905f899611a281ec2f705fa0c0481e5047a08e0bd417d91d4a08f417c1779046ae7f0af4308507da0fa4bf2b8bc7510c2a5c5ab75c00b007e50c2986c2272619557614e95e8aa9f2ddcaa7549989964b1a8e4c2d32391524e2909492a6b3151429e85c290a710ec96e42ed8c620bb20c8c46d022240d20c2c375265d033e0e48184819303240c880ce8e3b1d143f387e910da214c38e869c8f3704743cd47958e8605042788794a61302cca0d4d0d89c20fdc263d3eb1a1a131a97dc2b30162032a975c2210d394b0e17c90b4a4434fe414a4a878abe07861f681e086f314e42a2866c869b0de41a6448784b6025c243421984323c1242ec2bf0be61d2c42e8a86836f06dc9ac504fa442413a8b8c5430a960bacb7b50f9867e0cba744c2b729313a162d985b90aad3a0697581b09cf715242a085bc9cef07747df91e305ea41b2739c55f21f1391e98481b09c7715242a085be9c4f150c29d85bc9bf30e8c09192c31baf1a141964dd3a95e06026d0d3b30c3109ce139917121c209c47f544419ba637e46eb8e3b00f20a54220821d043e391c6d044419bf2389c7428e3b2dd657a43dd87c925ae375c1328079035e06849768e732e8239dc21684411b42035406292fb059d11066fc8e271d0a38ecb7595e90f764b5c03c92ed1ce65d0473b842d0f92375c13287370e524b6c74086190c1211041674e6b885a4b6a6fcce85074255fc6fc4e47a7f23a026ebce850742375c9bf8df9ae7e39da6ebce851c760e841d18e272dd609b460f8c1d1bae306ca5f82d31c8d375eba78e6b074630741d08c1f1bf2375c72382d31835375e39783a10e520e8caae8dd71cf63a241cc839708f21c1c2868c24ae9f0e8460f872f0e520db41ba8343185e391c6eb8708ae93006c005810eae8b15f42d3444181861102ba0c41b1d095cfe20d8dd2add701e414e8e26a8071acca0153f5909257d250ec1bf038628728d3c5f72dd505968d38f6502ca3eb2849c1d1011a1d626c8c1cf212533de0628da483c715ac0f1945e8def1d0c16285e527ea040a299c74326aa1f9c37b87e48a5f037c23c82518c3a113a101c08d0a6614bc296820304a114ce9578cf70f4a14cc3dc825099ef3644957434d85a619e43638cf70fa61f641a646598cc219642ab573d8392061ab9dc58707bd054e0ab8152ae7315bc2de57378de651a499a573396f62bf407d8d00ae6303ec689572d892e35da9b2d7050aae0ffc26c41df83be00dc06e9364ae4b1454a92572382b21b6c1b357219d3e11dc743571d88da12fa332c56f0cc9054e0a98024ae2f509439c5711835612d2b87c1a509b55c1e36784daa8830564a2057058da61b5c2ab53ed8ad24fb2b81c5850d0e155aad8c03f2b614fb623a83c327da112e28c851b0c3a112a1e6c51d0a360f32b7ec23b2deb00fc04256f3802a081c172483d8ada20f23c7c02900ed036606d80d901ba1e3ab6dc6570cba4f8aab8c3a30d0a1ce274ec09f1d394d4e02f9352a53b16d42d78556a2df1a0c3605169a53a084a7dfd6db06020bdc81f4efda2d245bc1f58efc944f3efc52180ab144d3efe05380a916650d2e054834a9dcf3e1417b8fbe991b3b9cab88c8ca6a7164c1f14f1da6a60792775cee7044a3c72773ceeb1dca0f9c77356e785ee3c0ab6fc07300e2285ab6dd01705f242eab67c5430a76170ab63c63105cd55162b59544ad8b41fc835841120ed46de8e091b708363edab5dc6330c5e1ce2b5bc239022d5aa631486270e715a8e11993b49a7b1d2469e83aead3b15cc33656918da20daa9f7c0b527dd5a362fb81fb27095a2638a8318acff1d349df54cf8d0219fc2ab547d875e065c3f387871ad54e860e193a129514fd638d86f0819b070ca3e80cc9ad706f4a674bcba7ea4cc2543c74b2a3528ee200843894631d44383471d8e3a184a325c4b300ba0f92324ca3117960aec51d46458c8a29d43258d6a8c8b19243228d0694bf2a1c52f52178b1e1ce26a4d5f30b79287ea988d48869f0d3c50f4c6998d2485a556c3e9235529ce5568a7294630b3415e8a308c0f147c36786070e0d446e10b911aacf7003c00b8082a7bb070ca7d48578b36215c9ee567983860eb26a4c36f1a914f763a293dcac6758cc62056758b0e16f24a6c94d2b4330d41c08c78929b0df41c28d069297252c4a68024a06b56848d291c3090240d210dd18d04364292b34c3810e8651d4a7356638baa101ab30c65f2cbf1434387565d8e5a1c8430c5651a306462c20e918eac9b16e42d9933ea77f071c9df54258b6a16bc99f47c78552523c40887c6821316c42db933e82071d34a1283a8800704240018102ac97161c2e050838466420a6d2c04b0c12156c114857b07d6369258ccb19057a2caab24c0df01ba476ab1bc5830b9d39867308e710a29469e0b181672059338667091a69b7700c46dd52ad81d64ab22e3c2bf0b8d3e867bb8fa0aa27174ca8954b78d1e52daa21c5f72885117e343845e9b57) (ReplayFast.packedGroup 6 0x1b9435e829500aa021401e91e303fa10542204e479eea2f0673b91dd17ce1b9484c8055010a535c0318ce11c8e58c45e04e47a3be0344069957b00aa0f942a1829b2dd60a541d0835706a2391a7c1c7510d82197c25c4f759eea39dc7ca8f751f06535c7c98ddb00aa021401e8f6f0d6e1af480091e306023e8c14e8bbe9f2b3e5494286bd23c54a1622084211d31478ea7591df00aa4b04abd87390bae3e9c14d825ea3bf163c34195649f4f175c1ac82629f2b477414a86e49e37496421092849cef535c73b8f1b1eeb015421683e30a8653ac2054e77a9ae39dc20a8fa69cef3dd410b8e769eeb3e541128f74a3bb0154960843b0eaa4b6c30c4c0389f213cc60151db89a2127a5e0d6e317813efe2fe8cc8925724ac27989308ff73efc3fd491f926a0af448f51d997ba0af45df51d7ae5e2ac28eac11d29f9474605a917f8bee57b2511d6dd1445455e51982bb177d446e56e8bb6a11f15b4847510d94860b245d350ef87360a42555d6ed1556040457950df976e2c5cb6e8bbc8c4314ec31050bb9012510a848c6570cba155a847c03b28a20f0a82fc3872a9d40fe24e95a89f4f3e9c847821f21bd3e9e112821722593c6e78d8225042e44da78dd0ef043e424273bc21f1f0d299616582b705922992437c0bb016e102a16ec61f05b9094e129908b043e432a129c225223500161a1800504a50a1e040803f048109d61b6937b1f4e09d213dc36d050e09ecb0c428790de42cc1438fba9c93048430c4a2f9c9239dc5178073142539de038806f156139265d68a4900da2b1268fc68f2de11ff68bf82f520711fee73b90e28f93132c64947bba38e3ef413c91528f53095c2f6c6d906d5035ea7b84cb09164fdc82f84ad0a96035a224c04b07721d6c3ac84492a990d2e1a58a48892312448ea439d885a578a02fc7bb0f920b3a000c4210836476402f91e30ff6027c8ab85cd03a2022c2ad842323ba00048ef8f1b29d608548bd86091a3e443411690bb0066567481f87a7097e1d743fe4001884239248eb841b23b21fec04f91570b9a09e4045805f0ab60004026804b221a3c6ca758fff045a030c8bd90bb052a1824ace87a50f5a1ea43dc877110a238cc05685ed068205741b986df073a4742724c421083647643fd8099013a004c2208e49085a07fc21f83e1221a476c25880490362034c78d51e38afa15ec88681ff23ad477e210805f23b6475c35d917aa3b7108420d91d90ff6027c8ab805f03fe443468f917aa07f12642458497207e476c8f19649077254da839c57303e51fee21087fb221a017c20d91d922f641cc78d80490d76347c8eb956722ad41ce210917b0ff6443402f91df2b3a42ec83982372395477e02f821f0c1215f42ad8421083647643d287a70f721d6c3ae955d0b4a455c34992dd2ace109c8eb804d2d9541ce02f87fb007e0214210917b221a106c8ec842323ba1ef40228d1f22ae1764ae2957f04be0a3c1b34d1f843e557414e87bb25ae41ca3fdc05f0ab6106c21091d9084647740ff91d722f6182435d8f1b0ff6347cad690ba9a3f45ecace82251a3d3a86750840c9a3f07fc8eb857b0f4e1d742d2869300a612f425f848b1be6082a3fdc23123951aee0148cf681af57140d8405f8842035c88691df0b125d5402f85238026083a02fc42123be035c886841b23b25d5421191dd08823924291805f2e2e1aec97087bd8baa133420646bbad9e171421d840a8a4710848ef80d7221a5d54a1641ff885a4d4a02fc42101ae44348ef975500be108406b910d270e477a02fc42101ae443402f805b00a6106c8ec842323ba477c0ff86bb0b120ef42208d1f0f7a1024206853b0baa5b3c2918dd68f7b108420d91d9084647748ef80d7221a110472484cd087e10bc22286170e720c8c8e546bb83ae0ef40d281ab00ae0264218938b099603d4012843f00ae1624068820f045e010a06bc42123be5d3c8eb804d2ea6035c8ab841b23b2108c8ee85d9013e3a7426695c5085e109c2c084411c9245ecabf825f06ce0a3c85d82171b561e943ad83d509424b8425e40d78842106c8ec9753085e109cba791d7009a16041da81cf03fe40fc01891df0882392421191dd011a1aec30b917b2aba1ef43fd800707aa035cb2484a109965d6235dc08d0842106c8ec9753085e109cba791d7009a16041da81cf03fe40fc01891df0882392421191dd22f6557414e87bd0f761fec00392d707aa035cb2492ed0942132c10a846b0b8a472c35d96baaeb35aec235575388425d3c8eb843d0842106c8ec92dd22ae023402683b5039e07fc81f803123be1104724842323ba18548bd955d053a1ef43dd800725ae592497684cb042a101cb3191cb269e5b3aba7c42123be1104724841b23b2377c2168587271221640098bdf25c25d3a0ffc42123be5d4c0ff538b813210c420441ff884244342208e490846477420d91d903fe1334b8b92e127155d3e210841b23b24b7421e843f22ae1814061827922f60a74aae87bb0f920b3c10a82170b8615c485d57178c2a10bc21e564d8a8a14f42de41ff83fe4e2eba784be83ff108c21091dd2e9e14440bf850f0ea207fc39586a10e1107fe210841b23b2108c8ee8e4908825d3c92b850f0ea207fc8ed83b91d3a455c2e6808d04f214440ae81cf077a1ce42ea86f92cc610348f1842d002600742b1861d23ae)))) (q (q (ReplayFast.packedGroup 6 0xac21f96c92c3614841d891dd0bfa18f405781af0e7219c43cd869901b2187c2ae865310c21f343ac814305b91ece4d3806f114d1d9e0b796ad0a4e0eec1df84bd1be60e2c2929671106a1dd49418767114e1fbca6c47678c864a0c4d59671105e202421d87668ef726ac3b3c9a92922260a292c16f0c86149c1c5852511225d643b3859718451d9e0b786430a4e0e2c292871f887e17f4364c7530c31149647287470876237c2708525105e2024a4888d28d3b2374b38882f101220cc436874711ba269c4e2811d0cf25abcb0d92830aaa4bac01587671002510a31ec3bb077a0efc395872d27e50e2e1c584bd0a4e0eec1df8df30e8e337c419886d0c7a18ec24f80f70d3a235c47587b311b91a760e383bb077e37cc3a396430232047425a89b10ce22e8a31ec6990d3619e44d845558382590a1c5c3bb097a149c0b785550a7e10f424b84452e2e0e2c6fa84dd0032004404281490e5a1c94384836d2771149eb56816f07760efc68b89ed1be626bc473877b0a4e478c4ff94cd0c7a2434364878910e21a742cd89ce8d93239c0da83bb077e37cc4d7811d108204d231ec9af0c8627dc28c8d170aa2008c4ce82e9262626fc36482d30e3e1f5cb644527837e10ec4ed811d0c8627dc28c8527130e02d43c68141028a24344df850d27ed149e68b8783026a18f44df8841133a0dbc293463d8c7a2434420c0fb133918f628683930c791dee47383bb077e37cc4d7811d0c8627dc45d81bd0ef61e0ca5489ce8ef722ec3bd85190fa61e3442095f1028a0b4498989be91ff143424f48c7838e496a445c86128bd210648688bb02821dec3c646438a0e3aaa31ec7532935149e0df8749077e0eacad287e70fd603dc43688370d3218ec24f84dd0a1a4fa448642a18aa2008c1748901262626920b7c2a11346283c47889b70aa214fc33383bf0e9205bc0df89170a4e127c07b95a52b9e0db41b7878713861f9c0a683af2e7a231c15d898c8a4f06fc4db84dd140e4cbc29388330f0e21b409a82ff13d117d684d975489c72bec826431787022da2150c2a10aa214fc333831711de1d0c48943178542154429f8667062e527c47343178702191c39e83bf0fba05bc0df871912125cdc94284dd093e03dc27683168543235453a873d111611b41dd83bf133a145cb6e975b11fe20cc41d8837250a1e1c41087d510da1fb44cc932d0d8a138c2fa89971be6263c33c950d12f20a8442045f58a2e1cf41d88677023e56fcabe91af18d62104a7e86430c7a17d2badd3e909c65b744cc928511fd244ea7387eb106e05bc4899285140627ec27193e882df008c00883bf02ba2d0c087816eaeb3154429f854d0a8e0eec1df86770cf2238c6f988d6aeab452485282711f55475e1c2898105624ee426e84e309fa272c8eb890493c7278c407c5f7101d5d4e15b93b8a50b14248eb4d1787760efc33b86792509202e1dd83bd10151dee05889868beb00ac2bc80df25ee1dec3ad88130f4611342fa8e432a4d0b7633c96c905ba1a624dbc3bb077e047c08e89b693d31d1c1dd83bf0d3256fc33c89b6936326c42cd89a693070eec1df897b1be6260a484c3bb077e19dc33c8908862f0eec1df8d17062e27a46f989aa8ddf1bbc418574f8e9e1d0c503571f930e0af44ff5187a306461c209918eae2f0eec1de9711887a1114b83c0bb08715bd62608512ade31d0c06654cd8be6261a3c9c3870f26533282fd4410a2525060118011128106a60d48738928305fc087432b8d0a0caa228c51b0a32114247bc8f712812dde82f8b76ad971d0cb1a89ed2c82239a101c0330405578e49783c7125156a61178210aaf715b495755658d82553e3958708936f26dc6f989f0aa6f0a14a84421b84a6086aa6cc8d3250625eaa5cc1c90046007c2a6801129464fdc12f850d022639daa28c4e129494fde1c9814d2e794fceb888438a7870ef41df9706a08f098c14b503da07a411a96dc3bd077e26e4a2089caa5af0eec1df811d023e4a164d78df313d9478e8f18a030e9628228f1c7450e8e27fa484c9011be62422773cee7200d3aae1de83bf1d55477e8ef82c9056e227a8efc89705762482796d22307da3cb28eec3bb077a17f421c51d7829e52e288dd2671e8a0fac92650c3877a21ea80fd4d926554046ab5930101de4b8a79cc5390a8a16bc6d04f1983fe213a67fcf391e312ddeaa78b7719fd400635787569f473e8c17e90469f473e8c80f82f320213e8e17882ff218521e639c84d11f290dee1bd88789aff35ec6bf949f1a292f065e080869f2b5aec2344e9985762f1273bc38f27b52f067ca8bc11cee0154042803f05360db474c843b2ca62f9a74cc055010a00fc14d836d07c6150cb75838f26c24fca5e0cf9500aa021401f94eb1d322f041e280f91cee1b948eb81c10c3210ec39d83e30a56150c417825f10123ddc5d29443175d3e567ca8fa315ba5c7a7d1d11b1f2b0154042803f1782535c0318e771f2a4f0c19f963118222ae45f28749023a51241b6829a9f2b10ec6704e7780aa021401f8e991ced3e4e7d0891a98ff055463f43f18e96166c1f84f7586ea1bd25c4c4e109f613cc5c44e999782171421d92da978301548ee8bc10b0e592c73595650a7615c4372829b052a21ec04294eb2dd63e9c1c8838f06ae50fc2894e478842105474c4bc180aa5bd45e08e4723ba) (q (ReplayFast.packedGroup 6 0x5844455951b139d02be0df8449138a147409b89a7023a27444c080af1326154401182e90f462414989879d06de26e200fc449138a147403289d1130202bc1bb8137134e047406c89930aa2008c174801f0a9a06940cf81bf0f8a2754a9687a30e5a24141ca8cce8f8b06fc1c08743068a569448280f70306137499789ce8893274403280d90bfa54b2057c0af016a47744e24377939e145c00f8023003200444a58993026e269c2a882e9023a070422489d50f462414989879d06ee26e23d1c0fb22ca04f40a093c313951e764c98137134e154401182e9077e4c4c28f89b9139605143ce94c08893273c00f8023003200448eb894a87a74a7c0a143b19fa20f9c7e441cf8eaa1862032c13700ca0ec40e782b712f6261c3a792d51185073e22481cf0762019400c813701b200441dd87a30f8a020c1e947c588761f140a189ae8f8b1f540fd87c48fab050c4c347c58286261c06c83bb077e276c9f787c50f0e1f54a8c89ed0d0612d44738119037e04e23d1c9a7115610ec4e28981016a17dc0fd82ab0f821f8c99689ce889314fc2a385c113a2006400883bb11c90f4e78286bf1e15073e03281cf018620d44e741cf802200640618083076204dc2a3821107a6073c06c43d380220064061808307620eec16494228763019409b8925119a04749a08932839f14fc00886bf03ea3b72034c4f32725019609b83bb077a207c03288e300d2260c00c85470422073c45f806311de0eec21d80d907d20fac90386b3101631a20e7c3bb222e0fa488a40698032151c1088927134e3a244c04065903e006409b8547042203641dd86b70d7e073c49388dd134e01a4032898103f60ec489a822922090ec64e889810876271409b89a703f622341d88449225a15741e94449826e269c0fd80d90d26154401183bd077e15a41e9913d226e187423a83f7263e4b6c16982e9221d0f4e0fd80d90d2615ec2d18229108e4fbc3ad87c52cb60f4a1d8c0d90d260ec41de83bf227644fc8a1913107f20fec2bd855f0b46211c22487a2839f036435f86b7003204dc2a3821107760efc448843b112e22fc46689291266249449091a7125e12dc49683c109e6073cb9383eb237d22fe03988d303f6235a405c0d9119a578c4998925096e24b427984792e4d073e03180d90d7e0eec00c81370a8e084444b81cf0d6e1a4c1d883bf1016492c92792530c3a08842be855d1252529c2d24897ac7257541f59126912323ac0398936826f03641dd83bf1be622fc19981370d7e018c29f801103ea0eec44888cd125e249c4918933023e32343a7965305f61552448c53f002207d403193cf1db9207e44b88cd1122237209bc13707760efc6f989cf11ba25bc4e4413781b222fc19980190022021440f898b026e233240fc0d9117e0ccc29f801103ea006404283bb0d7e323478583bf1be6267c4918997131208947a78994826f036445f81bf07760ccc0088019010a1afc29f81f5191a3c2c35b875f077e37cc46f83012c6a04dc3c18787103e1f9c1d58715120226244ed898b125e047cb1f498b8776036435f8f0b0d6e1d7c199853f002207d476e831b1dd5262621d91de9203036445f83330022006404283bb0d7e26247854897912e22ac0368926912f01cc037889691bf0eec64682fd0ebd22fe45f88df11c724dc47580190a7e151c00883bb13a202142e0807312263c9246fc8bf01b2240446f898a912301c444848df835647741dd83bf1be64e641dd899911c6233444b89272bc6237a471c3bb059222d444888af11c622aa4ccd3990776508c78288ab124e01b446e4901917e240406c898ba79e1492480c011003202146fa48e380e6238a46fc06f1e4d22fe1dd83bf1be6237c47588bf120226644c589dc933327fc05d9611122258d41bf899e9317237c4e883bb077e37cc4f783bd078e260e8ff920d08264852480c9ef023e018c9a089fe917f237c45f88df11d60eec1df8df313de047c4ff874f28b62742471c3c71e4d237e00c801112020204480806301b21a142dd83bb077e37cc2a8853f0a9a151c21d8f832e9e260c47188d311ce237c47888dd038e13e41e391d093075d3c1dd83bf1be606fc3eb8917140e0e04b654917a68258d41c089b69203036434288410b76240412449139e4e0f9c797490987d20fb490948b191621d3cb1d49018aa203641dd83bf1be61a147c1969d092e430a477c3bb077e483c90183e91e5523960428f0a9187233415b88d2906b22ac0e1874f0a5620d43ba87ef130121063aa85bb0d811f5e4c9899f133a265c4bc843b101e26523d9c50f10f51e6e24b887a8ef71a145704767a2de12e234ec21921fd190ea6d932a8c7b0fb48b94599a59e1fba293d7430a551496342832e87171b441c893a485bb27dc1fb89da82df4e9c9d5925d08363fb206cc4bf01b2280c3a788ef02de230c0de898b0a5603640b788c3057656ec501416f81b2280c4c580d902de190c4fd874f19be20bc4048143057a282421d949113bd050e3a793be81b3149cb56816f0c861b7c23683bb077e12f46f9838b0a4a59c441788090ece0364061843b0d3a1decb38883310da1f543a383bb077e19e4b3e961b2d921a642cc83eb07da187c329924b10c2204caa440d9ace220cc43687d5107607043a983bb077e37cc3a385170dbe11b43d9811d2d5e59f42aa81cf0092) (ReplayFast.packedGroup 6 0xeba3cac59700c91c560ea81d906e20dbc149893e8c93005c0ea81d7001e43ca152c07f1db909160408244854703ec4474269856e1c2a133d0c10f46076c0ec8131276e1c2c0eb826704d2251c47a895d027e06ec38a844922020d2415282a30f2a19244a1479585a624fa38ac1db03b204c49db87148c93145c0ed81d70e9e50443f587e303321e5441f426983b6076409893b70e2a1922133c7a3110209a413388969103076c0ec8131276e23d44ae871528111e8e0ea81d905261e8c0ed81d902624edc0ea871522aa220484e48919a3e12f2440c021001e24fc17a810f11211e8e13281db03b204c49db870b05621c548a5460f85621c2a098c13106271c2c0ea81d9056209ba188c36f239107ee3f187c10fd602c40e1938506260662098c1db03b243044b881310f460e1c1b1814d11e904c60fd90c112e20c4409885530a8224fc333889f110104c60ea81d70666250c49f88cf023a0e0444f94e7037e112444b88810fce0bd435a87870262090a188d0c112e21d0c0fd870b03b6075c97f8597119e06fc453832b0b76250c4b185f3057a4cc4451860f21fe38dc8bb87e30dc20c4441f48a7a18224fc2a981db03aa1504b8048978e1607540eb81d9112e429a451c70b03ae076465b918091031c2c0eb81d91101227e224870b03b607540eb81d9254a0bdc44bd09d053a4232448c70b03ae07648169027053a408a446c1db03ae0ccc1954881a33a449414e916688931c2c0ed81d703b245548bc829d221507ee0ea81d905261c2c44682b70892154c2a0854f0a9225c44a387a30e8638e41d487eb0fc607ec0df895483f71c2c0ed81d703b244048a5917903f60a941518347128654cc0cc87958ce230aa224c449127222044da81db03b20d8c0a689150e1607ec15b81d722020dfc4d0444983b607641b1814d08921e541c088fc8f2b0e1c224c70b0f2a11240fd888da182246a3cac1d91102075414889428893075c0ea83410632076c0ec83650d860d8c0a690fd22164234149870b2c06256c47a84f103721e54224936900660bdc2b58f1d1c6522060ed81d703b20d941b1872b2db120d600e854f0816138427d84f913f2243ca148a0a903f519c48d430f86920c3c188932290175a441cb47d78ce20cc23eac13f16791f160ed81d92bf51e8e1ba89468e2b1c5447a8373128d1c561b88383120517c61b6871507221e8c2f880a7261227843ca89d68f4722b446288b71102224a38ac715115a22dc44988a909de06e4981941c8e2b17c4053930913ae26ec277874d281517c6483890b0be202cc1fb81c323da5072389c3f701b11c2e5c2893b0cfb07540ec8fa08c9307540ec86490cfa3df4135909c8cfb099c13e8f9e8c9307540ec94de8b3338ec10d431982b20c622a8c00f002e02022a6c5992a39151e16f836a8a7f31acad995268a071a8c357873884db09b4acf44f79ace2dec2788d6089d71a042ca44498e8651d41d443d380221b5436c929c877f16046c843bb85ee55121bbc4eb0a0613dc6c4416582ca4f2a18cc1db03b21b6c1b542dd94ca1922150c4db09aa1b3c28a413782561a3cb5540d99f66468421091b880cb1d34a00401f803e3cd41f59234803f0fa41f38f3a802300444ce8143003e0af40088978804706fc5e595ce803315a41e1401180ca273c008801f0c0a03641dd971f1e161afca1140118046279c47392d7003e006400880630102034c3a68345289224341b6836f0ed205344df402388da273c00f80d9004600441dd83bf026e27b46f98683135e239c08984b5023a068c0ce81ab05420b7445d874d059a4e8216ec01f2c221d341a2890c8543239c00f80630e9a4c5ca2495b7121904de2368e1480cb007c302806507a502be1f591fe80cb007c0a19635057a0e041bf836f131a23eca5c897e803f14fc008801f25a2036403282dd0b7602bc03181372566090a057c0af026e0a844c7811d26822672150c01f026e0a844a296c1135d0a8605781bf003e154409b802305d252ac3c387e729ca0a841be8376854302bc0df94ab0f061f4c08e82a101b2019416e85bb0a7e004400f92d128921c54a2b83188543007c05781370aa214fc2a68547054226744d7867d06fa06fca5587870fce0e9c1588986803f007c16ec99f026e154401182e913fe58d4b6b838106de244450693131381007e224801905ba56c406c86b700ca16ec00f8551026e008c17483bb0542430c14d899d12820ef63fd871320350b7603280d9089216ec057801f026e154400c854707763c2c10982430f8a17f43d182dd12f2261cb1a971306da34fc4c642dd8bfa02bc00f813701b2008c00883bb077a0efc3ea899d135e276c8d389ed096e1c2c08989e705ba03fc1e090628fab17f405781bf003e15443a7963506da34fc3ea87d70702278c4f847d581b20eec1de83bf096e1c2c28790c28f4702bc0df801f026e03643d187d5114e22bc44f811d234e22d425b88b11aa51f56057801f026e0aec037897b023a4d046a947c580ca54b406c47a392f20aec451479d83921da2224c3bd109d0a860578063026e1d3cb1a92d52942263c07d891706de0a821bbc8f706de25cc9898948815f239c46a81370aa2008c17496352dae0e041b788c911e24c4c46c401f91ba007c09b89a7023a264c05789d507021d0ca739449068a1fac0318905106e))) (q (ReplayFast.packedGroup 6 0x70c3ca4021803a076c01081d503b2003c15490b521460be4807810f02fe3de4857842321650aa603782a922a61ff4089846d1f7a09c484791aa855301bc17b8301228e40a4089846d1f5209c4847917a849b076c0ea816a832707540eb8edd0d7e064a0dbc1db03aa033e8c890a505ee45da041c083003a0db4b1a870b057622e2041c083036e183c45c8b850e1602c400e836d140225743a494668107005c00780cf0106230c0c986b51155033e067824d112a0aa449c87430e1600741b680b1170a207a154c5fd003a0db43808619126222ac9dc865f125509360ea81d9049a0aa45c28f92855309342a085490b82230a151c081191509360db82458a8215242de8648836f005c0ea81d7001e1adc3598244832707540eb945c82d73b7ca648f02819f00741b6870b019e05ac0c982bf2831064e456816b0e16033c2f9801d06da0af49dc9411038e53ecb7f87ea82d72e140b588b90cfa253c20c897082d71c2c45c80b1019e0afc0b585f3003a0db40ea81d90326241c1ca93dd283654dc4a741938e1622e405880cf057e17cc00e836d0e9a4f74a0d96790fd6204420d940482d7033c0c981b7115a22a409f870b0c0a00741b68347037222843a683ad054605ac3f541b7819e064c5c2895d0e1606dc4de41fba07240a417b900e83271c2c067819303f602c400e836d014e506a0fdc605003a0db438581d503b223141c8889b068e5424a1b4193819e0c6438581930b8e1cfc00e836d0e1622dc44d86c509e2179442a88888327033c18c815d0c0a00741a385f0819f2e1438581fb0162064c067801d06da0aa412688f50e9e519a126c1c5003a0db438582b9049a0acc05292fb0eea1fa4a0842b9803a0db438584e505764ee2154c01d06da27644ae89bd06320fdc4fa424d928e0c644ad41fb8326033c44988b911520c6445b84e52e1200720c9cb85019e00741a08396819f064c369801d06da033ca0c88b8819f007438580cf0c1e28144ec8393072a26f44ae824d0f8e0aa41fa87c328521f6ca1a89f4819f07ec067801d06da1c2c0ed81d713b226b43a18d1f2cf227ac3f5881128860f1c4e641fb803a0db4385860f13b21d0c28e85f7287259e43f587e30fca1ddc40887c1108a1fbca4782a90572018c4988835137a0e3c3e2831912ba1b0c4fa8279107e532c26181fa906b07540eb95330cf228042dd82428c1f519400e41938e160aec307801d0e16076c0eb88b911360adc1c78395112a22a446288a10d8e064c4528d1f111a22cc4608647118d064e00e836d0e160b4c0c98b688da727f400e836d068e20d49dc45518aa2090a20cc70b057600741b68743287259e43f587e510222114a48948f12b6106c20c8319114e251a230c6d308c2579a4aac56f0cd9017602e95da92a7029c99c46f18e7e191c378946929a1252e16294fa929313e429447739222060a38bc09f0bb2097a1fbc0b30586070c054946707ee032c38b949d0ee5251686a82f9217113160a084c52cd65a62263c1410376131a4a0c2392695017e135805f2bd1113e06f844e80c315242c4858700c2009249dc6cf0e110ab62fb82ac926f41f49a9963092671cc439286c0925f155c43a85bc925b0e540c445ad8bae155a2d5c589046a1702296c5ad0a5a16aa494c58b242d1ffe2c0804d053a0f543ff92ec80230044848492780223ce2492c0111d0919660088658924700449b2492180225c1248fc0112e05245e0088da082a700440a949158022374a488c011295d04260088108921f0044a12490d8022533a485c0112889241600896da9207004494e4901802232f247ec0111a3923ee0088c4e91ef0044a5648f180224d5a477c01127c50b0600882c091d70044af248e780225482472c01127e1238e00893b291bf00449a848dd80224d0a0c5c01103152366008933e91af004496448d580224b2a337c0110cdd009600880248aaf00442ab48cd919a3e2a469c01125de175c32c427d84fa09fc7f548cd84fa09fc80648c9a586428a461c1d503ae3b7410a960c917f1adc33348bb806e0eee30f83ba916b106c210912891634b8c1cd48af837e58120d4c1a7035122ae2a085490b851e8e0e187a2914f1d0c7ba426984d2247a10cc36d1f45085e10b821891471b3c7f1483d807620f215cc2b92d19227e2b79636869311541a44897ac0200722a3c1510a8d200601d957a8fbb15b473947d7838e287238ac22d2b590abe157870a8aa7580c385454f83824b9a269c5d309a512560ed8b6088931d0c3ee438d871a4eea1a4c5452e8d0c4e1f58800861f1404a3942678b1a329a098c7492c35033e00e836d09f24ee200ec70b03b21c5444f88a3019e1c54385801d087643044ae889b038a0aeca0b401d83aa0764149813104ce153c00e840b28521c5438581d703b2253c4ad83f722c6448414e9194819f0c4c18782672182258c44b871512ba50443f58837038e04c429484f309c2254c4ad941304ce04c42a980210a3e142c0a7938f0e1e125406743478e160aec58a870a861f07540ec82930e2a1124189889f0e16076c0eb81d91136258c05885f3057e070c3a6941d2296440471c87e3068e0d243c6830f107e04643eb89429147183ca4b489f83b6076409893b721820c4c4a34897857a1c2a440c50b2e791c5638a81db03b204c49db90c1128e0df44c847a38576) (q (ReplayFast.packedGroup 6 0x3b4c1f590608d1b1a34344855693b7054c26c49d78baa1ce2099c1332cdd09f6858808907da09f4b4f90f693871a943588738937b120423f92689037431c86583e721910b1e00d812c85070ce4140c6ab0d7a1ce212dc26513860a0c14093450016206c264825f04b6175cb6783a111c10a064e182650506206c140803f03e614ec15ad4eb04bd0a0614182812dc90a0e132881b0e2e0ad44eb4281850226f4163428185060a047f58ec907da402215ac9db05020a0c4e18239045608dc7f59009056a0fb476449ffa5fa12f24fed52d2d7927ee084870c93f33c8c8fa83e923ed27de75c8fc707d23f224fad631097927c60d188fb090d27be33788e7014127b639487370c3127ae00e88fb06d127a693d962f1e920f9c7a8463d9dfa27a431e8efe93d30f9c1f48f00937b26f41428fdd07da3f5a4dec9bd2489279e98d93c8939702ac0548a28803f007c4e5922e93c753c47e849e1ac1e39c2163cf3d050a3aea15ac28305023b248048f971fd60ace16382b50565277e499952c93bb1d4c30c808f01f2238c32b893293b7276c14182811fa5276e7e2828523f52766289851512425c6a150c2a10a21275e84a82851e7d27563a8870893a73bb487483e921c12746b678260939f1cac39086c0858f0acc1638f90939b04b40d849cba4760fb479b49c9a3fa0c0482449c785c6155a4e2c90d1129270e7ef9618938312c41f042b3809215f4114802f0abe0aca4dfc00d132d0ace38885a705664e324dec3ed246d26ee45082129373238430c49b781ce0092464c6e70dda46723fec7fd119126d60e4814d030526c6ae38c40935f2b0455e8ac5158e469c56549ada16a4af48e349ab91aa12d24d4c09d0361172e12b85da877f172c1df49a781d604b24d2c54304c5268e15b8a6293430a541ab829a8ffb0c043fe499d8f0a26724cfc56b006e509a4ced50b231d266ea92957e9333297415b8a36932f18c4174499580660eea4c9c5d5081d0d861b0826287a70e841e987389323311459996dd187d263e17d82fd2071263639c870707420e6a4c5c8ad073d26268e680dd20a1261e0aa81510049260e09180f482af006c0ab92f909b52606afe836492ff56ecb38497ba3aa0facb0d4979839222aa4a2d03d128a405236bc3ff0dae5c3c21c430781fe1d3c1bf830692e70d4498049718e720174960496f80b6015c0d8495b8aba1204ac940838c3a020a4a7c35b0361251e01f9072928315a49f0488d85f256e23c0c48110721e0400c4471807a2232237c94108de41ec23d906488df11bc238906c928341e4840493f813606c249cc40b0812175426b492fa38a46a41f683e71e2a33248d8492b9f723ebc1f683e71d6e33247d845218c2e1ce202ec52100b924a62908928920f148449748d38a42234a281c5210a0523d629096c690f3148443c48ed8a423e52474c5211d012396290947e91c3148497044878a42121a176c52105d9035e29080d691bf14849fa48db8a4237e2465c5212ba5231e2908d48918b1484b5d48c18a425aa245ec52122d122e62909570916f14848f348b38a4257ca456c52125e118c6290863091571484a7148a98a4253da453c52111c922962909406809f148402748758a4221d2450c5212729226e290934e912b148446f48938a424bba447c5212651223629092de9093148442447398a421ce20d8c521036122260dc837328964f0242ac5212d763be241acbf1178a2fd45f4945117e5207e290805d07c51f7e029823528591f6e2a2853d0b811f1e9978c3e8f8b14f42df47958a8a19aa393c333097914863ca85210e4d1e5672c87951ccd19f604681d1009219f23e1c01b04c11e562108dcc8da7101c42746c3853a182402f467da91a5572324c00928c5183e004820e8be31264afa45e58b1256a22e3c29b052a095c1cd4599807a043a2a8c0332a89148629086bf097915062b582f72745130e2cd859f1659106635f833e87ef0af4a7d43c79826191c60843ad8e6254b21a3c4f927250d0626691da863306fc71f887d023a07e42cb90bf2d4d0afe270852885731d04a2d42afa89a209c41787de855335141809044854b06fc3a4923885470aec1648bc8850f0a1c043424d8ae22502002c61f0ac61ba42e6865310c21ee43e680048107037c23b844c804313e42768d20802f005c4508017170a00843a7899a804324fc38580b1003a0db4a334017802e59ec04181d503b23e845c28a2f055e093200bc02103aa075c00b85bb0aa106de21191a8802f06dc19c8017001e0a8a0dbc1d703b6347c00e836d002e075400780810486165c0db88db13a631944e341b7810600741b681b71182223c63288b2836f00741b681b700de23b447081c3154906de38582bb049901fe180903a8043005c0ea81d7001e008403f81b7112a38ec15241b7836e008445e807f11821d140ea81d70552090c0318339003a0db40ed81d71a3e22ccb20888e855301fc73d41b7804201fc2a08549036e16f497f41b783aa075c2cc889480ff020c03f8347036d01fe010801703aa075c00782a9112a01fc35f8edc85531afc0108347003a0db4447888d114a04740ea81d70486018c45742459a3e0ce2010c2a900420912154c3470042020c19f81b680430d1c0418017001e02040104193823a22ba010c70b03aa075c1268193004223a446585f30486) (ReplayFast.packedGroup 6 0x283e1b586d5141d34962b788c10ccd31ae572948f1601287682087fb031a595482087fb07d20632162c5891179022604482c4940f41c41f48ed8940b1b5436c892493e3570c44a478587421ce44478c6a850b176c48f40f98daa0daa047c72b1d11022607c808f011216ec13296b704ca12f425f84a108da213c38b8a05140e0b64576848b1faa28742b4803907861fc44098083243e0a147e640f993e2023e044808f0c2e09942dd80f9035e096c7bb82b10e7212f434783390f0927c621d808904ca16dc4f88e13271127c6047808904ca5adc4fb828504ff4824b688f30811f0224132953d047a1e12044c089011e27c45e0827f2dc927c6044808f04ca4c522c7c6492989115612092fd1b31023e135826508aa3ddc0ec8089058a27b406989f104b60ac404784bd01a206c409580f905061e1222ac265011208dc22a845d8e2e213a22ac265011e03e4162825b1d0a023c04482c5097e12f413280f90c321c8406880d3087627b403e81d500f623dc46e95eb01423494203408f9dae3b5435586b706663afc1628755011201ec12d82651eee076415889ed2a5a4c4406980d110ea023c26989670992238c2c796fb0036115428888eb08ba04b276bced50d561adc19982c50eaa022403d825b04ca0e641cf81c91dae163e44783a103b20ac412f83512e1a1ce400d88ab011e163a76bcebf1eed3b56162826525fe277413282c525fe022403d87551d7e090475586a304b60e641cf88fb111e07247bb81f900f20ac4b868e37114222ac0958ecb8cb212e275fc2c5011201f4132823703ee277a75dc053137537e647b8182858b37e416296c12d0d3aae9e986c10d0a084a502ca07140a107420f8fd28563175c1584e898bb61a3271dcb0d01f62e6a719c8fb11aa06c26c8c6db2d29347609581b0999305440d880eb06d51f7647185f90e5a07c496882470012002c184825f1b210226044826b84b60db4b1a826a8b1f04b425688ea858f004c16343258fba1fea161c1b105670c9439c42b186b20972135c2c32e310226044826504d610ecb088e3b056207c429c805905650ac612d8e3b2c1e09ac044843b2c220ac46648e33259a137474442b184ca38ecb07808913da09ac6fa88b72c22072421d825b06da347496083e3259a54b42a185450b1e1374532936710de4cbc755816f0562338c3238cb29d570ac46724e8984b60db4158932f198d38ee13596111bea02240e4843b04b609947bb970d09a6150c30c80590e461d54425d60f1bea212a4c5ce3b132d212e25e96ab097e12d424792cc84d7022412d826504d63a1404785f903e24a5412f801325820ace66496e4835f06840d780d484d70224302825b04ca08546fa960f1d0a1cc4396808f01f217ec2fc8693073e0e5c36f898b03aa4b4447189dd00220024005861b04560ccc96084c9199209ac1b582b30a5a4c842ae884b096a210c25c846d0c99262e044826504b63a142fc8f772c0e262a742c6190ea60e7a4c5c08904b60994121824913160c8c199839f01f222b24c5c213061216444c54e678016349629d92d095575bb45558b049a3b522c0b98d1c94a334941ac8a02886b23049b3426b84d62944804426b84d60a148ba427d88ae12d2044c08907465a5cb49825b04fa33247338435048e4bcc40e81ff0d1e39ce532887a886b5a04b078df52d26096c132822b066603e47398435072d39ce1d18e732d220c7c532887b085a10f2739cd2506a2547c68f83e484fb09f4b4b4089ad02583cb4b969304b609940448e67199255b41238e73086a0e5c1d086d12d223a0421982829d033a049688009001a55dc1f14e818a7214f4ad783e29ce7099412d96810e2e38241cb83a10da23494960887b0e06299449483e50d060ce2692c009002634949684e67ad2e5a0412d826519920e7c21ad611086a10f2044c2432ada022272cc6fd0d9e598c43d4e3b86520c7c1234e398e560d541984e37914222f2719c1d5016e01040bf88e701d2385649c887a892b010424a4e099bea58440e48393035e121a532c6fd14c9374e704819f1ba537e616296849ba75c342a188bc9b9b1a3439c4da18e560d541964d9187320b844c04d53a19e42dc17c90129a3b14e440f4cc99a3a30ae6648ebf07da3fca4abc009140509fe4ab828504fe30aa6a2c5150a26122ca204089a16235140444805900a06c26a4d63517e9351668e83eb2c1209fc7c04d1d850a27a268bc751117133de34784bc99bf22841084c2b98563dfa664cfe11fd20fac75e49bd937a4a3a65ec47d08dd32de23784812515329e07a802498d71b542ab4c65a9261a2c2ab4c61ac6a29fa627c54b04c130ae7c083e71f0d1d9e3b384be9847394c24f8bf3895612f25f8c35905010abe27c82ae88ab18e4454845502592fa6462849e978b53cc9974b69a6da50ec0fb4b61802224ca507c6d90aad0ace50782b3050a2d8494842b39fda402c1598eca96c3451493882b31ec12c567fb8fed07d23b2a57dcf2523fe48249038fc7005633da570c92118c12a96454938e94cb1c0c39c4a63a57641da52ecf6b1ee2104c7b74a1d9ece0a1482a4a0fa28a0a147cc4a0d82fa072a505ca0b08fa11fc9054a0ba40a12049134a0988f64142503cfc704d6456a502d15d04d63f3a501c92907c5280650090691dae0fa48374a0194020fb41f38ed49403)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202e405839e9ddb133428741eb997607aa775c1f9041a228603c88a083d707ac4714ecb828630fa744d63518e53a1668f8e2ba9ae37ca5fcd39317f259145674e03a7262b3c0398bb6936b26d41cc4cab8362060c08c84dd17f34e4c4578ace97b30b8419a4bd7803a061c0c4803d122113560a984d49733068c05088d696b30df41c28b6a964f006c04e89bc9647138427d8b26928f13e44a3437186e20e0c5ac4ab78746235c01281b101de0cc24e6c2c703610e365908ab717f22f541c68bf480b3016406a49bd809e2732279c4fb09e62c8a4dccc0709de2ca24adc33f2a2d251e2828b2892032f4c5eb8bdb177e51445ec484d80723d8a343c6870f091a2e345859489b3136426d848b271d1eee4808025115223aa389c3a103611a4600e80110e1111f623e89bc89bf137c5cc468d826e12f2307c1f103de14e430745a3813a054c207452191aa235c34844d3962600921f1c5d704b90cde1d185570d1a18c4b7b42c182862fd2096cd012ea632aa03bc2c113720cdc03b830d0eaa1a4c21d812d011209943028619229e3e844a38e030e2614840f780090016535477c8bdf0b46211c06c92d31d0a3cbc7158f8c85830b0409682651a550a268c090a50512463a03bc3370d2610ec096808904ca181406184d31372251c74481f103de14e42ac85730012009c020821107c634ac3dd8521229e50f477c85a3109a1dac3fb80770442440c882895b2041361e6c38f3e9d13134c4dc8e03928e04b413283370eaa022430c8f0b258200240f74947866e1d540968265128e1864b4d8932937304b4132811709a73e84160c9b91c06076419b875504ca07846fa86190bf2134c4b396fb03920b041cf4e03866e09940f082b11b86185447049c1a832304a02ec05d138206c24dccdc303c20cdc3aa812d04ca0ac4a7584c91371370e0448dc31c820a2c7014e09867e27d26c3c41b24612da649d851483e7101c0f9840893032a74b298b2883e714ec00581f285870acc1d182b106ae0b0a159c3a304ba121c2eb82b28fbb0e8c3ee494f97b6594c55a47dd8256253c97e478fa3323c1c1f69192866f2da44c09529025a1e3c3ee82651bea0cdc0f881ef0a72002410790f8866f0cdc7764b698fba37d421d92dd130254a409682650f1e07c40f7853900120f8cb55887a96033eac8c7828d230126063c7812d1d1109d613a8089281a4dea437d529099222b240fcbf918de2fd2348c5850d211f760968265262a1e3e096852d867e2672096c43b025a14b413a92dd0f1d14b6044852c8f1f02243c78fbb08263eca3c7c089051a10548dc452d9f5e0a348d4412d825a022424ad19b232610847d64279a05a0c048ce426f9dbe42ac1f490a884b7022413741e1811209ec8538fad0516466a096c12d04ca096c58087dd04560ccc21d81d50eaa16ec3498605042a27b4b2e952d124e09e41cc839f029a072440f80891e1609941cf81c9073205340618df52c22134c290914f130250f4389852d16d24c8424a884d20661dac0f0878f1f5d09e62fc875503aa249c008965d262213742fc89ed06da030c044960f1c12453c13c81c92c2214340bf881f10de3c2c6c3427981121c4c2908265072e4f541b58e81264250f48198efb03c209e2704d52913da0db404482650e2e3bac2648e0914a2006c9b98f0b28322bf45bd8d0101f640c26c3d3b915fa356c68080ff20611f760ea87550b7654b449389df0bf215cc00887dc960304b412d85bb04ca5a6c34fd58913bd115657b8b0115ca469c583412d84b616ec1328fa12a5a17ec2648013025a0924b5f8242825b096c2dd952d1f4207642e9826512ce5bec264800b058210ec009801b25ba597406984d308aa0ccc1cf812d096e044c6fc850f095a395222ad52d0bf616ec4ef84551d950b062fd965d0eaa004498883931266063c48b88eb05821a7a6b8cd651a724ffc5bd4d559b0e35c46aa94a519c53cde6ac8cc71a8e3caea528d609e3b0c74b4844f7a9e613da780d4ff026e570a77fcd0b291e32ca77ecd73291e33923f0c34d15ed09e67d7827923511c4e2af855b23511486044930484b73bfc12d8fa11dfa0854780822b1f4254a4b078df503aa099419c8331097a12fc7938f2b095214842b987e10c5a3c72290c43b0186022424f84dd0e265844284938b01b23a142908f2f811209e4a4a4e85a2a2106c7cd47138112453c3dd855d08da0994742839f0e4a17e4aee88a3080e011477d8f2f272635843898d589e5f0224497827912553bee77d81e122993cae25f84bd2a525aaca7f92cd2cce3a12793c1d5008251ac0858f1f91ce584278ec753122d3c0612d8eec9dff096c7d082652d6e3bb277ec25b1f420994b4d8eec9df315dc2be857b07c644123ddc0890f753bb60448ed5a292463c13c8faa909700e480745219f76104c7d7425b8a4254a44f68ed504ca10ec15884bd097e0ce40958eeb06a2347c9d793532d56212ca7f825a9dd7097443a83989daf091425e45219daa08f413282b1035e18542904ed584ca117275fc6bf1bad3a2613281168dbb1b7493a84b49c7738ec6944e13801a232a5f4c8c117d114862908add897a09ae347833884b74c441cf408984d6022412d836d2e5e594c56e4d99891e18e2550cf1f23ca0fa48f0456dae6a2a840808ad68acb15a42b6856521f5231e2b786fb118d) (ReplayFast.packedGroup 6 0x36c0a3418f9582310c569406b80ee063c03583a3056a1d4c1e4833308760fe49b08e49028630a464e8c7d18e61d241d78f0b1f0e1faa1fcc75300ee5974a948e49084a3c2c1fc8c72884b0724b07897087f301dc5628c771c9225fa1e4c1f300ee2edc5d3833f2c6a050c342836f024222b45d542b580d601dc15a83c9066610ec44b8a9f132204f45a2963487930ad40f9807721bd0ad6035818f00ee10ec056833304862cec54f813d2c6a0db40ea81c900ee050c724864125520b7c06a89e10082239a09ecc29193e31f461f8647037e14cc22494e70e321facb7f9668815b07cc03b8ab12e522ef2035c339031e01ac0568335048607543a9813d08761d4c03b836d072e0e847248e891e163a04528960f2d2102b60358753031e0cd412181d5067202b409ec9ed2cba54a449388750d2102b60ea843b03921d4c03b836d015a3a22035c18f00d60ce403b8755073e392415a8991168a1e3a035c07700d6063c21d80c303e6001c121833900ee31cc0e481d50eaa02b64938e4900b23c2a035c06b0671024e0e093cd106620bc3c3886d1012024c6178c7918b2329464194431e7a25ea049c1c1279a1d040c2882f101220cc436878718ce311c60f8c5b18ba25eca21406b80ee1d547014007974a246448e8ab117522ef45db8baf175a04743a08517038259bc05a85f7234e13e4ac18555105e20c45d991d100ce01ac404878d100e0fa41e49491291e04f406d8bb507ea024c1fc80070eb21d843b780ad02ba04fca1f86db175502b63b280ad2a66109433d85e90f3d063e069806300ee063c1d1843b01a22cd45fc833319563b6c4ae8c9d18e631f461f81bf0e924c3c98b8c8f167e04ac47b81b09db71d4c03b8e039c92050a655c7531c923dd25fcc1f300ee2edc5e2c6c90242050a59ac3a300c607cc03b8b3506662cec54f87490c46257461f8c9f262e0e0459f96a711ee04640d84623953e1d2459d807d00f6018ca7494a1023203dc0d88399003a245447d81531322188c5e24b3587462e945588bbd175e2edc3a080b50bee560cb3781c109f2528408c811f105e57b40d88bb310120f14a488bb528e2053ca404ac3837e14ce1c08532953f29d465283811e71063e0c78338925f10ac172492b8e9e58d496a8eda919f2b3c5618f50827304e408e8b3518a5225e56787bb953e3d4209cc1390f0e1f9c79e93411e7e0eaa0c7c06300ee1d54771872d0bf217ec090818f0d220db446780110e0e13745fc418f9c06034421d80770e5a225c090873700c6383c03e807b046e24bc49586b7031e1eec00d8cab21e20e7c4c88421205e464c17f91aa99571cb444b81210e6e01f403d8063122226f425b95f51ce20db46554ee3aa5a380a467c943119e5b8c4ae4e0f958a3124b718c729c07018c0f9807715622ea408e9341176d085e10b90a51dc608748454d1d8ea61c32631cc29185a310c60e4979991a280417d801e92b70adc0a1469d828631ca10bc69d042e088c77948c3921e23821d2c35505cd027604e8408856b31e463996dd167107ce15a81f3042a10ec1d28e092d9e50b49a9801312f107ce63188c308764d4c15a83a5042a256ca38868d03e621ea4adc2b5042a256a631c2b5074a085421d94eb11864d4ca1789f98a8625e620589578d1a21ea461c215056a38241d247c786aa232a2a9c51310f50ad61d282b50c2a1f1c3aa82150b5e1a142da81d70f0a0e8ca1680150aa51f1e3e383a5056a1a1435f8df5065d208e4fc86e918d11f1e1d282b50eaa08542d786850b6a1854b06878521320e8c2a9c6bf11965bda15ac3a50d0a1d541d1821500ee208c43a843b0c323924b2e85fb0aa61a44499931106da13747448e030f8e0ad478b88c31dba3b7c18d96e6918707bc4ab8f0a856b034c06895f9056a230c1cb8e0f130a068c78e48c3874614340bb8d1d097121be0e4924301a9208e1d28755074601dc21d88231c9259744618edd26a621ba461c21503de255c4374399873e25e41cc486f9e163dda411c3a50eaa01dc06980d11c921d5410a88232bf21862411c21529d61d5430c965d09924c5410d88231e765642411c39f073257fc18e88aa8aa7230c00843a580ee0e942a9859718c6050c7ba8c53193a31cc03982a4874b0e9403b88230aa618544378c63856e3d8a437ce35028623844ae890e8aa7208c1d2821510de154c4ee486f90460e9403b82151eea050c6298c73023a01cc4578f0529d63d3c631886f29453d8e7cc874f18512cd659a96dd18b13bee5a28efb1e7d0e967ca80771ec60e9415b8f999852307455e8c2100e64b527b1cf6302863ddc0df8c53193e01cc08e94469f2b01dc7ca4f97823a53d27cad635159e314c64f811d0e8651240398c729ea33d449974f9396720dfc61a4f8b83720eba7c3c811078a510a631cc3f06de318a7bec8c12aa93de648786b327492b3636893a4958f050c64e4527957a2b3c5638acd0e9e071c2934acb95962b3a7bbcc73068e31e27bac143159d3dbe08c811d1156587c62c4f63959e4e4c7a8c4f915a93d3e61f837f167d3cee0a18f3a95872b541ba8ac29e7f5cac64f4f3b9e76327a79ec7490e86329279dc381187d2a7e56a8387153d2b2e0e3874f15962af4562880f158d2d161c0837f16893ce6b1a8c9c9e5f1d241d442858e560a1277dcc452dba2cca77cc743262d)) (q (ReplayFast.packedGroup 6 0x1b863a1955326a913165888aa916122a9c262469f8e1e24ec28846238c460cd419c952d0d6e1cb4b8a93a488bf12e4288845f187519ee14a82432086004c184464184ae271c1b3462386720cd4b8a8007053608dc14b823908764b74b2e960f0eaa54b42998607854a21ea299d60f003a07243b484290971149e03e83a118fe38ca253c07d0cde235445484b488bb49d424f44298876583c00380d504ce090c0f381e911ce117c48b4425803a243c35a93a4815b02b476084131d9102b621084151ead01ae056806a87f7026c13143c9a51632dc92f846e85e30e6c8218296856b2d6c1c38d06855f03ec50042a5adde144a0f9c0071bea1cd414a418f852e48fc43d413d915223b2098c4f909f62d544ad8b2e81b33e9c14a40ad81b2104c20d8fae80d70364a4a8fba80cf1d0437793ea800f02b409e80070ea601ac03381310746185467b975102121ce2098c13d015a019c2cb800700ee063c0988109037e04e41b68f392c6a21f462941398ea60f22098c1d5003a250c4b5836d0631019e0568597027a001c03581f300ee2ac45dd874902622ea421d8baf175a019c5db84a72c6a2ecc1b69631026e1624a01870e826301dc0f98ab1027a2eec0df80ad0b2e0474098887d10e221ac3c487d3026a5b241788ba6815b04f4003875300d602b409c95290c32576496084bd1e0212fa056c13d000e01dc0f9806b015a1d4c15281f92ada01e4b2e8ebb05690a9609e8007054a01dc0f9806b015a10ec3a9824700f60aba152c13d00d607cc03b8ab117762ea40df811d0cf210ec0568baf176e4d04b23967107d620bc85d8ba4827b001c03b81f300d6061448d82a5121e04f430a8d16854b01dc0f9806b000e061455881bf0ea62eb45db8ba508761d3ca378baf105e02d42fb880f101210a45d9949107ea45bc5da94290cbe2c5c5d88307174d06162dd92ff0ea627b40c2413d800e07cc03b813d0b76246c5db963506da3de209ec0070ea601ac09c92ff027a07e403c8185aa52249c4ef8875002104f60358077000e1d4c21d824700c601ec1578e0e827301dc003806b03e6246c5db89dd028502b65d68093958a181c6394067a6a6161cb1883de800f10ec03b8b3b015a04f403b8b3b037e02b4212800700ce16dc2c481d70c2e18542cb9635030a2a7a033c42503e601dc5de8bb721be50b46378375039202e402d88ab1755001e00380ad00d627d2003c0ad084a165c03581f300ee030c0c7843b0c2a185c00385b10b6e04e46458f3d037e0fec0338c29193a31cc64f8c5318fa19e4b0d82a510fa14742fb886b07d220fc370920880cf181c03384891746316433884f90f0a024a1fdcf3d07f630a464e8c5318fa586cb36944287f7181ca37806718c620bc24488092886312a09cc06301a6034479e81bf02720fec64e82a518a50fee1fd963488930a7449e418f831e2b3a212c44900ee02b421d842508ba4d4c2938533027b04f464e452780ee10ec9a9963506da3bec346886e889301dc056843b08ba4d4c21281f900f2034c0688527089214ca293d353285e53ac4fc4425acba02b422e843b26a607e403581f300ee030c00384250a4e3cf43118c29193a31cc64f8c5318fa27a433c8e3f2a1a14742fb86e12979188eb1a836d0c0e27a4033848918b2208c37682d91e5a4812033cc2d194a5b74033460798ee12246244527959e1eec4d785272bd612fa212c0c300ee07cc21d80ad00d6001cb2e845d03f201e406980d1084914ce29392bf15951176056806b13ea01ac21d8533048e034406980ad2cba27b403b8425884a112654f862302791096567845d08490abeb2e89ed1c92280c8c240ad83e601dc3aa844903ae02b42dd8589270e16d45de868508762ebc30a8bb711721e144908bab055e2ed2056c44903f201e40eb875500d602b421d93532a5254b449389df0bf2196425c855525fa04ac6f989370c5a324c0ac969d049217a606980d1036115568ac8309096a014c315969d0491112622485bb087614ce0f98077175e01ac5de8743156206fc5d28bad01862edc4078bb32c62001a224c06b015a090434f8246884b1d3c031963506da27ac467892b07f73dbca2c43f99f263a22156cf0b0d39036e632873880d701dc03582ad0466036c3a9823108764d4c1fc82b518e50fe603b806b055a08cc5e280db80d60ab4119823108764d4c03b83f907f60c6c59d8a9f01b604f4b1a836d1e16392477d92a90c810fee19c83f980d60ab4119823108764d4c03b875501b60ad67248f0a81b7036c63942ad83e601dc03581f908762ebc5db8ab12ca651bc41787c110120ab45d242b38eaa249a156c36d055a523ca48824b07ea2ed49bc8bab06ea0dcc5de9429162d036e63c95a118dd01ae03580db0b760ad43a982b3003a04241e4d35b27490ace03580db056a16ec19c861507461d4c2cb807706da3ce41fc81090e7219c4159936124e50ace0358615056a1d4c06d823d03920e4c159960f079258421fcd63512b90f2630a83a30ea616dc08487390d1e023c9c5850b0c0e060a15ac0db00d616ec2db85b10b2e01dc21d86170c2a2a7c59d813d038258d41b6801d030b591c33887850c81051e07b87fc81b710640354067a8de20bc40488330f0e3cf40e0851712d225b462b8c81194a047496a80b5291e524427c81850aaa1e349e3806707f6) (q (ReplayFast.packedGroup 6 0x9f447345338aaa1e3c003829706da0eb405a815b0f7608bc25e84bf0c2e10ec0d786150b6e16c410a80770c0a030c42c8739095e0bc43f096350a66207e4fb9423084211268ad91ff089244523f0d6112bd64e2a3ddc15b0aaa1e3c21d8df5035e583c05a8c8b0b6e16c4003823f052a4b7410988b713b221ea3c7c15b0aaa02d400386f384761e3a369d57f21dd1556b2e952902b610ec1d680b5000e155412382492c1e37d49a984bf097a5aac25a848f26424b3436986dd851e55ca2aac0b5000e1554369c34d052d15561d680b5000e056c21d89ed00c601f406980d10f7612f425f92ff06da0a3c36981b100ba046446a80a10aaa0e3c9b096350a6646140a486190e7651245788b0f16222bdc33c88728aab0db4b2e839b2bd6584c30c873b2c6a51242aa8af08da723dc47d839a8aab2c3c57c87e116210efe12a836a875b056c05a8185016a056c2dd92ff075a210421d87552a5a249c2fc8659077e091c9a9855509710efe0ad80b50b764bfc1d6952d1f7e21042fc8755124e196425c807b04260904b4e862b077e57dc92b884e877f001c05a815b0b764bfc1d6952d0bf221043aa89270cb23efc03d82130972090421489ed01a2034c253808b2d3a186c315807d0036044c25a8119077e018cb2e863b0876137428a850f1cc20e3c72a836d051e0fd436991850dba35f437983c122291b763a186dd28921b1c57c46f39afa33941e0829d22b51b763a194490de6336463546d39a02351c6b38afd0d8e59a21dfc0d30da637e4afb94ed24ae488c7e79119240a48649088989244a156c1d98035077d1b4eb8a8e6085e344748af92150892463a0adc81f0dba056cb678615035e0bc43a9843b016a20fc39c86cf0da520fe25e96cf000e2e1448f85710f1d20c61c88262903f1b740ad8615035e001c1788b851185056e1788753000e18642fd85f92cba54a421d80b5170a2d840ad8df50c824b040098bdf109d190625e84bf2d5612d4246931082b702d41788753000e18642fc85fb170a2d84b2e952913da034c3208391072a5bac0ad4641a74a54e414d4457803a19041b440618b0a161c25f84bd11aa12d422b8060900f03bc0d8445f80f238d410e8d9e85e30bc4403881f2d9e001c5c286170876185405a87bb0ae2170c2c38585109e37d40d78407264a117a411c5d72ac1207e17885b5100e10ec2d78615035e238442c80b5109d203e407841d083e37aa407cea30842378a406ce3d1c81201e17893f90f751ff67318441084237223ddc0b5000e1e3e14a834d90a6213a178c007016a10ec178834c885354a43aa89270d821964316969c85e310a400380b50c0a030c1b682f1051e4f6422a881f13c653842fb8f5507da456c88a826d24110bc61788007071e10ec3c7478d937e07d2214c007016a10ec214834c8cf754a4a9c878c885310a4178965d0876001c05a828f281e14ec29e867b0f3f006c0aa95a68f1b1d543604429800e0bc421d829b052a4b741c784288f132f5459096d717e91d868fc918104523c8a178c0b5000e10ec178834d9e520a5a178c7610dba02d4178836d27b211541a647618dba0bc405a80070536545c1b6834c8dbb02d4003843b0c46503c29d94eb0cf7102c42746239e520a521a6d635069909b6024857d04d917de79284211e61056ea759099010a12f4027962924ea056a22fc4bd01b61cac36e4455acb25442178c0b50eaa18642fd85f92a521b04b2e843b000e2e1432c84550ae607d49f3969d281e002c315960f05e2102c72a850f25991156003829b052a0e6c82181c929d607ca1a2ccef14ea4ffc5b2426784ce572c1bf8cf884cf572c5b940b5866a001c13387532aae186405a839107160a6c69f862d046e583c9c840b5800e099c5c283350ea610ec31189ed2a52597430c88750bf617dc33d81e911c60ce435b86910e0e0e5426e93d508be12dc4518e0508aa0d143c48761055e02d23b0ccc71e5635622fbc267000e1d4c30c8b8501a6034411b8339052a1adc3dd8734816b2db45c180b5169e17dc5c846ef8a0214146be45338a6634021a6cbe518262f6c608834d17d514ce6b38d391aca2dec33c81b910e5149e20d90ec868b1d846804267800e0cd41338345067216ec21d829b052e54b4b2e823725ba583c152818e868b099c19a800706721d542dd829b2a5a08dc29942678a4e10ec6fa960f066a188c003826706720e6c3aa85bb0d5654b4447965d0f3e0a3c377836b26420d1425b84b50a2a5774a9280130bdf103443d43458bde381422a83450ec20abc3c643459ace33cc5bd8d010e860d123cfc39b0f1f0a5496e84299a8a21ea133c007170a149c21d8df52c1e06bc19a82150c46181406181c9071e584445b8339016e1d542dd952d17be10a413395dd0e6a1e3c4f48c2b0c7a3c2c376c8b5053a017a293c335047a10ec0038237052a4b7406880d313da2e14031862306721adca9685ef0bf21d940d881190f760e3c293879f08aa1e343b083450e861bb23ddc92f20860b1c256857511d51e7e6b38afd16f63be4680478f9a8e4f446b38d391abe54bc680478d96da2e0c05a880d17211e266a38d4b1a6a33048d38d4e88ab115457e476f969e0adc59440b5969e02d45c1476591f60fea3b0cd0b19de32cc8d38d1a8ddf0a3ca35836a8bef17dc40646ed9a8635cc67291a71b09) (ReplayFast.packedGroup 6 0x190600380868c7b06740c043d38eaa0f4a272c8cd1359131e27284c6800b0bcc0024271837e115a101c271040518d600e89148c47179cb274607847a10621b8cb3706fa0dc22fdc0390f010b3e04482ce874b18d41d245ad8bfe1b5a2aac0891079148e0fc88a0898b1d14a8a44578be65cfa21dc3850ded10ae0df95a4875b001c21e438d84421c421c5c1db11f90486044812085e31bbc27f8b9e855f53b43778b8a82b70bec17e905682af42a48d4828b1f5d0546044900f206e0a2c7b24131804a04b60a88456824f4de49a340778592266202cd673156d001e003805900ee04b40ab8685024e0e8c43a875502b6597430c85fb0d220e44157839506da10ec6fa833126a6083c0098bdf2c6a01ac0988789056e331a157d6732dd602120f9c2f107020e1c5b2412782b601640ab812d0eaa01dc003843b2cba18642fc81f3024e37d40d1808529d6333cb758bdf071e181a0f9c685066257e4a6a801300ae58445ef960f0c0d056e02c815b02ae1d540938615117201dc0038df529d65bf414a815f9f4e0a6a0adc15700b204b475f4157825a01dc02c833f13fd04c661589e90842106c7a092590d764922096c05902b6148c03b81570eaa18642fc80072cba10acb07843b03b6249c061860503e60b8416f891703da15cc473838b2c22043c098923f052e0db40964131ac1e239cb088606825b0fd46ef812d0262057c615842313d1057e5bd85051acd04b6b1a812d071a2f6c4c082af157104b60968f0b1856280415b876f02be2b946728793196504b66b38743025907ce0f9829704c6002c00d83ac83e74c041d184c5001a006c00a80e703ea2f7c501820f0ae607ca262d30107460bacab5853d126607d49a5831b0012002c5018bdf03e737cc26d84b9093e1374147836d00d6131441a8c2b13d21bb431e415782b61d5429186190bf2001c02c965d085610ec0ed892700ee0e8c14a829b085207cc299957f12e6072400580130036055c0878a03041e55ac76e8901106a3234500830102dd148e02c815b0d0a1d540ed80770746001c30a87390c620f4c48185d7052a384c9b5442b82b61d540ed892700b21a1403b83a3000e034406985230c3250bc2fc842b29d614cca07867b0a7a0c74175898524da0a5a299c2950852098a291c75503b6249c00386150b6a1ce431885570bae4882096c12d1ab2331c5bd948f1922325a262c06b098a30ac4f48421116a106c10f9258898b4cbc79b44738082220a1d6d30703e909f62398cbd24c9056e21d807700b2001c0ad83ad1c124ed42b8842904f90eb60ad83ad00b254a46fa832f26a601dca388957080e10242a1852288530a541a8829a875b056c03b8059000e0e8c70483272b1e17a401f89a104f90d26a07909905220d7446542f1973e0dfc696415b80ee0cfa09cc6372d864c0203bc05900ee0ccc1d18007170a0bc4a948139046208dc03d807d01a6034414a8ab70136201209cc00705e2016403b833306924ac412181e703d2583c21d965d170a12f425f8f2702b60a3c96e81391ce256d4152849f09524c0458988fc82b70bc402c807706660d249588243097e3c9c25e800703d20774b07843b2cba2e1414b815b09520eb4ada849f09ba1314299838f0fc257ac6aa816f0aaa191c21445559b1235cc67294a51aad14ce26e836d05a259749b0839b054a0b841fa89170e760eac3f387eb0fa2204477e8c6b1dfe0c145a18647173913de210906c898b0bc402c807706660d249588243097e3c9c25e815b0952001c0f48297075a56d4b85849e875b001c0f48b850ea6186448b814922260d3692b806a82b7001c14b836d05e2016403b833306924ac412184bf1e4e12f425081e91bea583cb2e9529170a085406186410d1a51c4a5b8df3259a245c223873b02b613dcb1a84c516f62d0c68043499bea0bc421d952900b201dc199833104564d4c1a484bd097e53fc2ba434985e210ec003807700b254a46fa8331040e08241998b850692001c02c807706662e141789529087637d41988209040e4d4c94d822b052a0d34b0783a310ea095c1d6839a885334846858cb3294a33e21d6c4bf0d1a0434966434d869a0d262ab84bd069212fa1a6c259004a0c4e25e931b1be50bc60038b8500b201dc19983a30b6216dc11982390c2a0a5430b8891063e18c42d6873884fb24dc25e40b5aea2242a03bc059000e2e1403b807b00fa09f42dd87552a5a249c4ef85f90cb202d425c427d80ee01f403d8059097a02d60038b8525fa58c438a8295087623f449b4077800e2e1402c8df500ee16ec6eb81852a5a09242fc842880ef016421d84bd097e58c49a994ff00ee37d434796ab2c1e37cc24792cd28e208240038b85126e02d413e828589ee3f3c9128421240909f6a1189e913c628042108afa82b727a45008c2b006210842118f4524ce0c4c92640b58c2a16dc30b878480ef001c1c5893680b309f405a815b1916001c02c875308760eb403b8605018606bc6fa82850b2e18540848739097a04e4257836d072a0d34178822f0c450bc610a823f051e207c178434dac6a35c2142c7530c3254a4b2e8247103a190213ec15b000e01643a983ad016a1bcc30c81492675016605a834d000e056c3dd81e7075a155425e84bf0f1e185c21d8df50c2a02d464585b70b620a5c29982850f0a0e6c0e4961100b2)))) (q (q (ReplayFast.packedGroup 6 0x23044aa46298c521be44aa46618be64ef2320c9c9218918f602c82ea8513022414445c1a54646022ccc4970a2913d699883af0e92362a26fc37709ea137a271d503182112161c0837f170111bea988a1f1a0d0c3e1878b8a87934e4c6434219843225121dec1a30c790d260be817703610a4607d876e84fb054c26d42538df622ca10dc0070dc9056649084d6811f1cc404741398a724f7a075c8eb201d02d65f382cb056e2b9a042c02500b303ac40340518c82216405a803d010e0344069805927f253ac84c80850b32014437288ab107e50c202cc0b5007a056409c808701a6034405a803d10b21904a7590992b1e02142cc80510dca22ac02c8525093654ec2f481730ede5374a0782970a76098a02cc859178204e405a803d010a014404380d101a642642cc88ab0c821b94a758335074601642f48173029e20141484139816a00f409c8159a132044a09cc08701a6034405a803d10b2190484c80850b321b9402888ab0272503c29d848f097a58a439985e919c20fec3ee4139816a42642cc808701a2034c01e808500a222acac7833f00c6086c24d848f097a3824b148253297e1ccc95081730bd104ce1e4846f08fe09f205ac0b5010e21645e086410972426425f813927f2181c35987db02660ba441a876f17ee0f043fd413382664bf209cc0b5097e12e40438859178219040ac95390d6e04e441a876f17ee54d410d8be701fe138a129cbd117b65b8c55a4159816a12fc84c94eb2c1a394c25c808710b22f0432086e517ee056401f940f00b2235429d853d066a12d4360834908d21d442f4814f2d860e6c82341598c8221643b780b5106a021c5e083bd02660cd4990904e82670e8c09589371be502d637688590c8204cca9c8661016a1ab435090e729d61b9424283a1052a20f414d40b58dda04cca9c80b502b2216432080632a6a3384129874f17ce12dc37945aba3fe456c53c9114826704cc3768859016a4fe40438641096e1b9484c94eb01a6034424283a1134226f2242c83f27f250c2099c6ed02b2426405a864110b2021c0688bc112661b945fb876f0266503c29e82e90dca12143f08296890b5c5467043498e661ca43604133877a10a417240b58c822164376808702b2034c06883a311b6121433080b50d5a16ac2e090e7065622ccab583490dc902d63768485010e190442c815900b21a140318ce10ede1d3c24b80b504a60cbc5f381192bc204cc07d86d6816b190442c808700b21b9434280b5074657e4a1785430da6140a1a4c35506911b4eb75829b06b20a52242c64110b2021c376815929d60164242883f0fbe0cac29986e4890b190442c80870dda056402c868500c61b0439d848504a60cbc5f3811928b23382242c64110b2021c3768159087a03445e0893308721a14a7584b71f0602d400480591d420d4c3728bf70ede1b4c21483bc86a7053c4b94159a13253ac37686bf096e1adc04388590c820cd40ac8059a13253acb06803f262a503cac7805882b30e8c5e086e517ee1dbc1de831d02b217a424f829b06a605dc242835302ee0e6a02cc8d70a7a01623b7c8cf23b11bb6a75833f0c82171404380d310b22f043b79315281e14ec5fb8ce109c61f7414782630dda39dc36b81612c591f76b8a82968edf21645e08087067e12f44b887dd0c8217144bd881b0ede54d41298be723b2138c17d80fb0dda0e5436b44e389c6414a3b7c33f0c82171442c8bc1010e25c44bd881b097a1f74031953504a647643b782fb0e211f7606980d107464bf40958df30fba18dc2f48ecf052125ee3208bf710b125ce28492cc8fbb1f7483e49718c821b9442c4159863a4c049a381590bd125b652e8a630836108483147f9ab3a08943fc4859a9d621624b5c90b080d25a60a18bda92b7050c6804139874604acb1892fd0bd204e47154937827217a202cc0d301a20e8c34280590bd23b3c175835b052d216642c83352675216649b8641010e034442c933b087a1af403581b7085e256a42cc85900d5256ea7787bd1171255e95a862d0e2703bc075871305cd24de49b833b2675250e21091c4927b42948158301232124de03581b710b21a32497c90b081924ae815919105f245da493d02f1eca108481b41b7924e3ebc0db91a4924f249c20e841f1f75249e8e084211f6d247696e806a92373e841a881e0919f0b2c4674919ac6a2ae248ac7510d81242e2e889d692070f4484448fd91fa40d23c7c2650f1d21365ef884c9203264caef88b891fb132c81948eb85fe42d2471c1c91ced233e15b8cb4919b345c19a48c39172337a13cc279214d22d632e8894914310a417541fb8bae174c4e14147828e07ea447cdc90842398a441c2bd1785207601d881c90e313ec5c04859885a55e434a485387463732426c8590e711b5e36b82cb163121062858188907f150c29d85c0816b53acac780b48f271e4c14b483d9f4e1ce241ad595178d207e01a884c903b00cc01b8f6a90232e6c2cf8b28900b10f474e904308711e4e3c9957e8fc310f421c87c59d3a5c8cabf47bb8e621cb431c88ee8f275c8cab7478f8e2e3e823c4c75726491e062a287c48edf33843a794a117cd1c46b1a8be518263e5c55c46f7857a2f3a379d45925aa2f8a0d0c1a10301130e2618ba10b422caa377c54508d51bb68fb91f907ce47d236bcb19056e2d4233dc00d272d) (ReplayFast.packedGroup 6 0xe0c77d4b0986fe0df459f4b0189de2cfa077c2e905ce03bc9c14afb811258ca57ccabf12fe30fa320c1431b15056e320815b219e0bfc80947338e461cca574c523065d085ea8b93ad042d2b9e104832e95cb46048c882ff20552b2e02c82e494bb141452e471b8e36040a562c14b01412b0627084fb16c5116e82f839a86130ccc184824281eb006c07a845b08192ade9558024956b00346ff85451c612ace247919e809f05e40b9804e95631cd421c4aad801a5aca1aac31f06aa1ce246fc3a105c9060646f8180954f12c425e4a9fa3662ab478b4a9784860cfa53cc2bd1959298e6748a9694bb13bc6c44a51ad4a127a51bc2e1135904c600e957f013e04c251acf4b018a3fb234cc7470d3128a66b482bd1999286e58282cd1435288e3a68b4291af583c46b8e70943f090c199956c94170c6c74b44e799ea0dcc5ad430f9712139c18748838dae0dcc4419455056e330a441c2cb11052826656836f197d280e1b78b1e93ff409c82c905b1da23bdc81149fb89c213ec5bc49f986460ce2192c325143927d60a3895a93db01049494245848a12ea4f1c6bd0ead26b668289ac93bf5b5c51440e3a8d64dcc071833093af084c199820e939706940cf81809393090c19988bc91af042c0868f1e822726bc08988d701ce0cc21afc31d063e0d7c0d481b084171c8c5854057a9ae082c77880570871180e3018738938f0dbc5b8456b9b6215ac0f295430a8126e659189b88c23050c694861119651a2e1eb868a8d77571435d49bf8be6040a4d7c00b2ab1180e291860284e332cc57882711a510d7e0d8835f0c7926b646b833093271c743694633802a38c21b2c8c508cd0c3e5c4830e86c74de4649836506c618ccb6146118be61842273c4e70a022e5a4c2c0211a5913a65cf84e9172d251677782f31dc1032605380c887a3425c1e890ea8e671cac398873301b51c4e38982e886bb027c1ae8262927f4d747a484231d79247e5e9837316351d7e3af927d24a60fac93744db9242136a469c17f275122967fe84131fd102ce059917e8c9f2294469864e84a7094ca01491987d23db2489cfb107d23ada484c8d90e1121a6044886890fb1d4c43e48eb812e24fa327c8a50c9d225607388ca87c327a461584230842446a1efc3df07c2150c6d940af815e2424489434b93960d2a43ec007002e27ea084c109262120f60628f4490474b7414b4311aafe0a5a049c3110126206e3aa87df800e1c46b7c86188d7710c40d845f78df6140a2d7c11d057114961c08c1288df2614b11445f87ae12e222ac143193d0f4e0a18bb68623024c18883a30656149434281230c2a1d54003801707a6232a188c0930b76001c188845f0d6638d473485f722ae0bcc17e8e452a82381a188c615012616ec353933b06220db42da85af000e005c44a84550b56352435d891888ab206c41e842108a90c4604985bb0d661d5400380170d4e11bc044861507a61ce447a87df0622455c38892a08fbf16d400380170eaa16ec353873907a6085c0f88711a6d6208c14b446f8b761a9c35985b50b5e1d540038017231e460478291910dd218541e9889511ea11bc8bb82f32dbe2f822fbc45f1c6a367c03b88eb0b5504a68ce919b0dce465a05fc129017d121625b8be92975115675c821d1f1d024e0038093048e115425e8485087e58c42fe861900ee1d4c2fb836d0b5622ac35dc06f0e2117de1238455090a01dc85084bd2c6202244c9884f1eaa278c14b95670bee108435d91fe8b5758d451c4485a9c20b02224ca39144628fa049c0070126099448f836d097a1284242828f087e1f7c10a884f267610b4224961d137e16ac2108f8f1f9229e47ce4449a676001c3028c61089227dc210827e8fbf247c0498485051e15c413286050b86161c99d87df13ee09fc2fb8421018a1122242c91f012612f4b18836d0b2e001c10b823f10fa352421f84851156251403789c690fb1f5c51e887d1469247e0498007002e0a5c14d85710c2e185425e884f0bb23a74abf891f26491f7e0038076817f02fc5744485a84610b48c342b5890a0ad2224c81b0891031e505904b1412415a049c597000e024c1b687df135a3a2425e9631135e10fc427933b085a031c4e3c5f713ed031e063806f158221f456947df81124cea049c0070fbe26b421f84bd2c62024c4d7884f267610b44dfc9f7018a17da4d7ca1314a6326452749ad800e28bcb69406789f2019a4d0c143149d02be90380af1e49266617c91ca932728bca834991884247fa4c4c1ab173126161c2837d17c1233e46789819302107c210922493033f4c20e8fce92f71b441cb409da7064de404e49739fb63f5c91b8423246525c617982ff20752556a0c8bb68d0f001c00b957f0d0e4e7a054c0a928ed25164279567052924de32d86630aad233e904920508463f1a03bc077119d23ae03788aa91a7095c2ab40c188620302467ce99146d22ae15d8ab290b30aec5e6483f9e4a03147e3483d9e62447410e918e9037460c792821d2229201eaad92ae8c5312743148892900b10448dc42278152089a3efc08916010c465d48ba706222eaa3eed33708711bb60ec86ec8de7001c21f4227844e3ae2376c8d30d59089e7e882271ef51b9605f942c8cab22cc2ab464fa906155a298c6550a62193a369c1bf26611b06a16801522e11ab635686a1112a)) (q (ReplayFast.packedGroup 6 0x4c66fa81e903ce0a5c0c787c525ba559c1ae80f3131602ec09841078112001c86c40ad85b60d840568161042a08ac061846d150e075446b876906821c5c13a81068683001c5e84161815a0b6c1b0829700d64b740b08e9c815b0b6c0ea836111ae08ac056808909ba001c06189b117a2041c38b8769112e27fc07d932f167d041e0ea88d72c1e001c2838e9d2706041c2168bb507f1041e2048e67080d02b61b0829705b6075446b8007087a02b4289810702c30d04217956705060a0434641079a8a2e82056c1d5052e122c46b846d0a0e3a7436f822b000e10f414b81e703d237d40ea8bb3172e02b44b6816f1a0600ac5c483ed0c361a4c19989d50a621b2c368886705ce31443bf96490c12041c0b08fea8c37001c25e833914ea02fc68f8bc50b360b7c628436197a60d822aec6dd073d0d8616d8df52c1e0d8430d81b7093e08ac1cf828f0736205c25b8333264217b46c880f90aba11aa40bc39b000e0ce43ab8149184638e44c6461b84560d841cf839b03d20754003861b0d561af440b843d085a351240bc0070a2610f46a2842f168919360038d368c3708ac1b0839b1bea001c19c8757097a38e434684af12521ce4219933d0bdf0524035436186da0b6c1b083970da217bc518849f097a12a40db8007011234dc5e389e9185618245c745ef872e1b442838bdf050204841a6436185b6075413281e9051e294434986ab0d7a228c1b08a312b861b34242855d803617ba1b0c6df08da001c532843d24ae10cc47784270c3601ac0b780ad17121574326886110ce218c3ad87f710a2390c43b9251102e0d82528c39105b637d4b07822b06722f7c3f08a5097bf0ce400384bd087a1a34257843314c92f4e0e485a085b72f4c16d4bd5a5ea35ea5e9d60f1bea0724ae883ac975302245d44bc58e12242436686cb0da23e94a8f4131a45610e42ca81308fc31cac18f93a90db90b6e25f86bd0d560ccc16d8b690e1e1f844b9c76912e51f865b48007097210f43f0842d10f51f8600385a1033e0a5c6fa84b52642063c3f04101800e040216dc36d097e001c16d839f072e1b441408a3109ba10f42178bc485b712fc1998df52c1e08ac0ea81e9051e1aac16d8007097210f405f868b13e20e6c5079321074a12d4960828085b7001c21e84b90a22145405f8a6525820b6c4774bd1976626c40354bc7800e58aa5b4cb690a2116a69c685a8978b001c4b6806b02034cbc080459d8f025552271c8e328610b062ce84e305812f0e1a88aca976705bc5cb82ff12d926c604489b0938f24a41f240d9816e0362273c4e706fe271a4d2d64d2aa923e600e9723134a136a2ebc01d2722269448440ad815a40921b0d24f2ac64942080cb871766040447c41a9813606a42eb836089c716742714bbda4e23d841f4927e976b3c2c500801f0ebe30ac0b08c5105fe0af45a34a7994f234525d9d2f51ebd0ede5c08609076d2ebe2cd869a975b001c2e24baba2722d025d4d68f19110aa615491f321f60bd484345658aca4d224bdc70712f61c3a3cac5390f292e96a0c8c869747326c2cd8c9c96171da461f8b0b27712d3e04d835b189e18f2399c733096925e64bc8c2118ea31cc15e814292f33c2c4bc89b084db09b491b4a879e0e440402491931e0e2a1c8cc4945a38a3d7410e914084db48d479a911f04da4582177c94505de0bf47904b3986fa0dfc59c4ad9969e2b625d0cb77172d15ae17b856a973f1c8c3959479093a1c225cdcc3f17330e0c5b24b979b0e42525c7c4230842499a5c4d5c1114b229420d8f1a8b43001c2d049f59e1627d25c1c01f07f122c6a9288b0960332e415e8d3095b32dac27d8d2c95832c0464a44ef958213ba2cec1430b3919062cd871c8b432b6406a459d8b3a2e0c320459d8b4216746b144e38286138a5c1c59f1ac913be5b284ef1a412e0687a907f05ea47ba2fdd1a9238e45f42fd903696f3303c2f18c1296e71e1444a4a91a7722f6a12cc25904ae2c441cd4a579522295a5b8cdc3090d2db65228a530cf2284c527958514a52476044891d1f412d8e20e841320e92d8664d8ca115a24a0c62a4ae381122b8a5acc22b2562051a4cbc1b303064d8246fc8df132d2d5661b8c1b187a52946194b51811238424afc08912bd2ade9c98c3e951f4e4c538494b86fa252a52ec173021d261675b82211f1900860108984945b4db41cd4a2b945613e451649cd8a46084a488c911194d008601084e11a4d14962928bda928f251c55b8b2e87f71c84a798b9f09da2e5a04bc26307f6025c4e642f194ba2a3c2768a94855f0abca7682f0969f13e42828b64968b1ce42ca8920956f13ec6094a918592455a52bca33056e295a52ec4f909c22a42440c2bb19710b7e16f8ab682af02240ab426d843a09b2390c4fb14b9027696e809c8d23053c44042778e421a42002c27700091a2e300868a86bb17641ae4b3b893a31b259bc1a51ba50ace2a482b2936f076c4db4963802e001c4b14935802e001c49a40618a9201824c5c723131527be03e89ee8f1b55043c6426d8c1209b2463c01d1ef11f1e38088c68cfb00a433e46f187021bc2348c72d0f8d13a63a8869089bf2e3c26f84e8966b3f64651483d907a3f9a58fc14319352c660a18c28962f24440c34b0b988a2ccc27e8c3e8ed33bec5858b58829726bc0a587689623043408580249617) (q (ReplayFast.packedGroup 6 0x14411e823b07ca034c03180070dda4cec4278295119e151c08387f30d72242a376c6a707c90b8e0ec97070dda027c2ec939f2afe3a74012890d0daa0b8c90d48519d96205e00389b090171a0c4d54521803a242221ec2951b4e0a6a1f2c051000e10f406980d1101639ecb26807b047601f411e829b052a205c428842f013e3a74ac08025296a14841f24851ae0e05248c3481780a208f4735884e9017014411e933b00a2001c21e80d31c4e08f40318547020e1ff446787f3838213749e688330f0e213ca7e81190d751f8630a88931ef916ae00386eb0c321d4c51f85ab070228ca379c7550e211bae00396f88c23161cba0458d8e720c7c47a44db845e08ec04944c980664aba239c6f308790be617c962087fb2b8c41483fd250654aa1fecc1d0a9a29121accadb0576286218cca4514a60c6450942838fe6251206cd12b2aba45b2056c0d90d7e2f4c056828306b24f54387897286b302b406c8283073e0e5c3a886d107f90a0e0568283052e0a6ca3587c527aa21ea141c0d9015a583c141824326e603a4ba493d50d7a1aac458892f10f50a0e06c80ad0c925d24199822b052a3e9c184828284b31d1c2c64103800e1844071c1c7037e2bc206ccbd3067202b406c824d0466038cba4960f000e5934713825f1f420964448958b27061bac08142598dd60916b5c81b6831b048403540e3815a5d2419c80d9049a08cc0038e270a66224206cc0ad01b22f4c08840d981c60074056833901b208ac46b946b1121040e0c6800702062b1c22a8b1f16322534323820b8be6215a06cc0e3003a078446b8243015a038c06c83f904164f54387420b8ed2007c0ff8b9681c702b4b078df501c607541ac80d9015a038c02092d10a765d2412f80ad01c651ac06c960f1015038e6fa960f015a090c0eb835904860364056974901c6082c264833906461c5c739420b81b2090cb0783390636202a071c39f01b337d4b0780ad01b20a6c94d8297008207a40718111135e551c94981c9030e1f1447c850f0416175a071cb8511ae4dcca3580e3173e2142071c2970f8a03a45c288d71bea583c19c951f09b6154a06cc0ad000e038c08889af035a0e54b08838f0eae0364115847304890366121829501b2410c40b40e3970a37d4b0780ad06b20964115833901c65ae43f04359916e584405b8b1084b30a5412180ad000e5d2412c83910672410c19183e51ce5096614a8b85172602b4324824306724ac412c839b064608241ac8d990aad21460718338902f1ce419189ba817f001c1a080fb020d02b605686bf017d0e960038b7b170e2aa45ce939b172102fe05680bf13c208e414d83390dd6078414d83a50ebf1a340db46eb800e26c436ec5472dae0d02326c41b232916363a58ca08a8f0224b668c9a86c30af44b140bf8dba1934056823304721afc2d081c9072e0ce405f8351112102fe19c80071cf616840e483970da2583c1b68fa11016151c18f8043097a001c21e85a10392067cb0780bf004a0284216842f080204dc39c81b70e760d0408389b106c203ecba5858c8dbb19341c880ad1bea08e41198007052a55fc21e86bf052a001cb268e270672098c009801b1142347c198954b0e625c1a326cdf50c9a0e640cf85a08c9b02b46fa8239000e0a5432681c92c22238c05b80d904c61cd444d8e268c9b02b411c8233073610a476b86bf0159186e8019263082a4a022c5cb091732162a2c6c007159e288c64d458b96662adc27d8c3e8a6327ec9c944e3a65e31ca21bc58b086d0e9676583ad085a2eca081cb19163e17cc22a85e302050c963a6842a861f30fc1a38c44859f347c0958b4f0361063657c8a74820330bc15e8ca2815b02b408081e104864a6c0c68a1f000e25e20c6c243000e4ac410c8a7513622be2098c609059d0406056824302024ac418d83a50262282c50f891b031a583c35e8e3703923c2c1fc418d82420a02098c243256204c4214839b2de656ac3a883090c6104061928333020202b41218a1f253206340a38df5000e3b2c7d0878f05622cdc1cc87511376004c264830e864b04041b680ad064a090a0c6c007018602240c689b0864b001c1928b5914ea2be4858895b0b3634a44bf8af2864b001c04489b1178e081e80d8609055104060808207015a287c4fa8215143e0c920c6c18d203641049868da51bcd0c96132832488134cbc69443258d2611b400380c3064a340c6468c2b13d228043af88bb00010f96abf8e9d07221e22103c0ad0486040409882952c1e001c10385d302924fec4fa4207815a15d419c83230412081c0eb84e32ace0f942548409093d138e003843d2e0e51c474e440994ca2762080c0ad02620402187d707087904c614a8df52c1e090c00381c92c220e5447180b701b21cd42718543117a272419187570e710406056824302620ccc2ba829506da075cab684090e6216342e9855709722b844fa830f0c9a04045004409852a2fc4ab68295073655fcb838e59050104c605682950486001c09895130292101e217806a826302b4121833906460a54203857503ae0e4412b83590261101e1cd957f1ce50d8627d8ac0868302245d542db9c962da2136c4ad1549063e37588c9238d05868e086e9238504c6003828106721d5c42940ad815a06dc16d80ad093e0d8438781d511ae08ac43d80c302621da438b8fdb04d9) (ReplayFast.packedGroup 6 0xecc1d186290ae20934a45934b27f20a3c26d8a5914e6372473180791c8a389416a8d9e8c5319f422083a10c522d44407c2952afe0eb2314c629105611044078421143e3ab417b8e16943f20ac727480f9b8a36dc17b8dee8cfb0b8c0d7462988821cdc314880e85ab0b5433e45a9809200bc2af857d07da16a250cc74d1f15225e83881631fe921fe0b18f5a8f33125c44b46f5897a04dc19d461f847210621bdc6170c2a34920ccc0071575011e09f86f50f320dec43f9093008e0662082c1050899093e240824e8ad300c401580391d79093e2b480dd0c3e093a444c93f031e3d142108ec48f5f123425f43e38e2e121c1f189670e5e1ce22f5c13f1112108c0b4456781f60dfc185452187461a3c43a443f90fa16dc21f852083cb159c40c88130f5e21842f581e48d631ac43ab4a13895a12e22f5c5eb28bd282e286850b192524ee0d3844490cb166428a8511097e394c3a88a651275166624b85990dfe1be472987388fbb0c042b1861d08f2219429747a187423322314c7a10c51173e39885ce8e5f1cc43ee43bf8666014205ec0bd147505560aa83be8d230e5434842778e5e09da4e4c9c904910c26184824889eb4cb427a46ad8ade1ab2360c6c1270d262e398898a842f085410b49fd8ba2474a4d6c01d146d25f600e89ac84a71c04129464f803a193a434c01d162d1d960ec87648c5318a459d482d8da214341c9882c869f197c518407780ee001c4be834f00ee001c04494b317ee277c5be84fb10d1277e0e486a1072a0a6c11b85a090d301dc00396d51a051e4647b960e869f01dc003897d14520d3cb898d0286b35764012434f95b60af457f40778f2227f403b8ccb14160d3c1ac8a84869f282c434834f0fbe277a505c869069e0aec5058ccd0fbe5b5c5a54a0b862e1fac41b8ce680ef0d3c03b89ff8dd654b24fecaaf14d90d664fe835914d927f655783598702594c1ac47df80221d4c3ef49fb91d6097a48bd65d000e005c3a987070cb6245a4fac2e311692786056833485830b048c649d9a77234023f0c7e117c20dfc59744d583b25494abf84d493975d244db49bb8e921d3c6b24831853620c414a4695885a1a5227bc4f7210d26c621684728c1b00ec2b08089044a565ca44860c89ef13dc7b949af842a0142438c8710a0a13e45bd487190e2359a4d5caeb057628822a6cc2f0a9a29524d4c68d06710dd61ba89a89103220453b49a999520aec53540f581e603d24d2c5bb097d263e0c48852931b1acc69247bb89362582136c62b04d9063e9348f5b07d249e20b0c7bb087104a6094818f02c1201620e88049313466c8cb841d2325156e359866882270ce419f822b02250e3603c8a73071a0a747178e231c5a182415d8a7a871b0e8c52c807912f20b4c6ce8e4f1c9a156c304838c92f30e8452d8cc289d713ac2ab49739bea0cc24b8cd29000e29c24a0c48b097d138627084ed18251df6056833e8c6302b4124435f8c620d7a234c15308d102160ed9581013e0212328c1d700b20c9c4d48024858f0b1c47545cf8e460c7c46f408f9312023c197453f89022502102c56f0b9d046e08d8204820b187406f877d1086517c08286510e7a14fa4b1c685122925168f980011f85243e2658e9c921308dc02848ed84620142437c2370159210610d8a408fc30e1c1c08b1a84f31d4c92040eb84f2263c07545af986230d46228c3f148616bc55f46658ade1acc24b843f0cc91f6e30e861f23d51e06497801b11d91a861ca801d0d42233c427850d0a161be437f95c924ae0a642b987fd03171ce42818d3303151a860088395077a24540e9465596fe25c468790568b7f10847374587845a0a6a0d3d74d0d9100461ca8011034e161c2cec01d0ea216cc2dc89088b0f0e540d381d3acbe12fa0d3c6b303a60e540d385870a1a26922c3c2e310dd0ef6391954e834f074c2224011872a00440d0c5710535004600883952cc2074c2e240119d1a4ddc0e9936b001a0044b2583bc80230e5400881a7034100460e9859d0d420e540c486f90dfe007439c88b32abe00421dec3950b0e1d44aa78395077a21040e987db2ced161e1ca83bd1082074c2df87810b0a11a4883443f8dfe1be4460865483a7001c21f8945072a3a3426d89cb03a510961ea804b009a3bd20e9c395128a17f4496850d1d1a074c2b885c30b0e10e4ae4829683a715c43a9801d2a5a243c21289d50fc2503c0e98092928b0e5414d937709b708e426d4929800e4ed4043809291f3243cb2e48d7945e3c12403c567100d105eb628b6320ce105c83148c9ad7a06da45dcaad2be922d61208050913708540289516912f1adca694071948630d40388ba68fbb06ac3ee489191ee01421afc35f0e2518ce29e85390c6637fa433d3212a4a531a431c12113f9215e0fc807903ae22d2153c1f9054d0ae63a082b9032e513a429c853167e51bc41d87ed0e9e28943d18b3090a72cfc0038b412cfe001c1a0481f837e34f2066c1bd00de1d24a3e80cc8fe71d1c3a08ca48f87123c0884325864a58aa172cfa112361f0c17246ed9092297447443e5903a207a1d6ce471c1a376a171c05107ca16e42d9807b00fa08f41d686ed0fe6213c308923f05c51fce2208dc92b02105472e46ed80a201ec11d823d042a1bb403c84411b92381c7128e35053a10541018e5d009a184472d46ed875a))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc26684bf0502108472b496f806a259620d84211cf1252621180359d0e00d474a841513623a6a01ac9651d5200d41f48daf0c0e399201ac035121610549f68e9b1d3e25244b5c41f1d49252628c85171291259601a890b0a32145c1f38019082a4fb423d8e9b1d3e3a944a4c4cb1ac1250e28c851719290f36254822880330f9c00c930b0799242e4858eae925f147428d804b07d20f3a485cdf108423a2a1e4c95f07912426a0c95048c47188c4b28c40920f0d0c00048eba18e108486648e9acae438a41ac1c3290d06f60cb81bc8fbf334c3ef82bf14be050a3efccd32c6a1f7c4758c248fbf1f7c4848b4c8fbf1f7c49742bf800e0afc56f8cd5106a23a436948f596065cc45c541c7838e06fc581418183920602348c059004906063c88180857f334c483800711ea2ea456f81bf19aa32b45ae87eb106e5b5c4a482bf169a1a44aba490791ea0db40038ba9195a28241bf8381169a55d40e493db262627b414d48f5920e23d4612890b169a277c497ccad0702335a485c90712130dfc656490791ea309456f81bf000e3354a0e87eb106e334ca0f8949057e2d3466b86918d22334247ac8eb2832334a475c37d195923a63f5883728de334a3fec7390ff9239633d803d01a9238600382e3015a17122eec5dd26390bd63a9888e83bf0bd40ef4897912e49e203fcd5300fe13dc17a894480ff0bdc03f487f9db221fc764428385063c4246ec06f17e9001600289e08b3300142cc4865800a21921f1c00507c50dee002837a84db001413648cb800a5b82462c00513190b1e00282c68ca3001432848c3800a2c9a318c0050c611df6002877c809f001402748c1800a23aa0c5c005031521be002886e8ddb00143764665800a19923c0c0050f0102b600280ac8b1b00142c648bd800a271a1afc00506bd0b3e00282ce916f00145e148b3800a27c2454c00515950d560028354914f00145b94097800a025a0c0c00503010d9600283648c07001430146bb800a1aea44ac0051391224e00288948bef00142fb4485800a1212447c0051ef9094e00282528d5b0014356463d800a18f243cc005125d01660028058869300141a441fb800a07ea426c005109921d6002890a90ab00144b54849800a230a09ec0050279129e00284a68bd300142f440db800a036a423c00513790176002805c9057001453247c7800a1f1a407c0051a4910d60028434901b00144c542c5800a0b123fec00519bd1efe00289c28ef300144e24739800a25ba238c00508e11cde00288548e5300144834503800a140a37bc00511e91b0e00288788cfb0014474467b800a2392243c005090d0bb600282ec81af001406b4629800a232a305c005118916fe00288c08b4b001445e455f800a52d22aac005116d14a600288b289fb001445444df800a229a22bc005254d110600288dc887f00144494419800a21221efc0050e7106c600281b086ef137ca8783771af213f46bb41bd837a51821d6c005046a19ecafc88ca874706fca5542cb85961bda1d0cd4112e10e3674785a4870f00144704383872a597a19ec1392e710a0600282808623106430c42d7800a16c400380170ea621d421f42d583c205944c742d3800a22cc291824685073c5c23d8f08845310b41ef421faafe2ac210ec21500a20b4c10e82d508420a0a10ec2d3043e08a410e912c843f0b4c7a3821f1de90b5616a82d305ae087c75a42d79d8e0b569b882d385a63ee416982d512864dba169c2d526de0884169910885ab3c4c7848f1505a710844c2428783b2009412a92d0840708ac31981f483fb2b344e841f3a0ba3da42109058835f10bc239411b967230d41c18b5a812300144fd407980f231ec1c38aa3037e001c5b385e308ad01e60038b0116d606e40038b6726621fac41b81f315b214a2026c1bd179635aa024c00510de091a022c6eb0889001631483a1000a55fc1d68440800b00142cb807903f20e8c0228049009a090c19a404d808a01e40268db71c02024442387b92aba385a048c079008a0134700829d00c60124002821f011215f4220855f07460ce434985a50c0a182c14a8abd183a4b542a3404d80920e8c19c8079000a15f422085550f4e1d743d292d300c6011410f855f0d261694302860b052a5af408385471f964b5408d4049808a001403c821f0b2e07e412080491c4a37247038bc1053a080c0268e5a808b02440618045000a01e410f8e251b921b0c7314091808a0124002844100ee0f9c002859700f207e414380551cb50126002859700f207e41238093035e0b72022c005088224240228d9b07da01da022c9090e6e1ca400285970c3201e414e857d0882157c1d983a1074606bc539897914b20b4c0228d951b5a36746fb87be808b1cdc39480050b2e186422080791f220fb4062809107190016002804508820e8418883ac800b011422080050b7e373a002c441074220343bc83ad0cfa55fc3fe8077078201240488dc51bd636fc16b80051bdd012603c8841042a0e841d6957f084238bc70b829d111e080c11e80491b59011631482d51b52110403c83a1067a07f4210880f108208541d68e172afe155471787a5053a4b4c10192ed008a1844749480f88820e84407433d867a36a23fec84109b65af219ec7fd04720cf216acda905aa39042208da905aa38f2314c80d08810b5633e882b0882) (ReplayFast.packedGroup 6 0xcc2091c12305ca09d40c382b10e0d048e02882e502ee0a64044827507260db40c3813d09ba05f45b889670356048c1618629044d0b967d0829882ef0d7c396829904ea0db40c395c309ba05f428581770ffa08740448a91068602240a38fa10ba60b921afc29904ea0d7c37e8361811206da1afc18704ea0e4c14c80890dee1c1c1ef84dd02fa142c0bb835f0b221ce4108435f86da08745488147068707bc0f8800b0a760c96206806a8533061c14c813d04ea0db4192433b91f20e1a192d635149e0b245db42fd91f222e214cc27506da061c14c82fd12aa051c08b860f04390bf613a8393260240cc09e818704ea0db41c982d12602147c17e81c3074e1f8c3ec88ff05e50bf65278a47149a407ca0842f38726317c1b682d126024cac28f8c84853309d41b68187187e50443f5883728de30fa13ac1870e1e137409e8a41053209d455b80eb022e183c10e83d2853334ac0f0828d81d62ada0c3c3950022069c0b9c445027b07242d0813d02e605fc00e850d00a203440c04173839205cc00e9243030e2244b084173836e04f407b836d072a05cc23988cb023202240038325020d0a2e25b86ec827b04f4966892d2c1e22440ec81d51f420936126814312b90936385808906c104f6286850b0392168423982e300a201f403d80d10c6a0db41ca839306921c14381813d003609341459033095a1192145cba507c63e844378766827b1c0c382836d027a09360908e53105504f623983e300d606bc206813d0a7640cc9688fa1174908be5059032844f01fc5478ab7044e2a42116c33311bd08661af8218822b15bc2df855681d331e452a806f15a9038662c8c79193e29546528ad50fe64ba206bc6170c2210b4009973b095e0a3201ac4af045100662b79674800311cc14580190002035c217859880330a2c23980e90a12142c01a80e10032000428b841508423a6c6fe842d09963a54b908d5b07ce156c75440e981c2000428c85171ac20f04b964035806a035e00c80e1082a108474d403585160004239849d207e10b4217949901d2038400c851708423a5474f8e5101ae20543e7892f12f236bc70f8051045a161c01a81e10782321a074c001257208bc08a80e883cb140c334411588e60004a4c851b0a2e10b46f98d5e81d3000495c958d045e146428d81152a4a07940748d5c822b00041268114851b21d4205428b81c20064210896a849b126c000422f8002126c117800101c2563431692b925260024005803d049a1a14145866d0da21d4468b8875085e102a145c0010ade3aa41f68dae849b18b4aaa87952e8227a2117c0e1084200620f2c51d0a32145c6b74115a58e18b407392b908ce1a3c239842f0d861abc93a40e9885a37ca070c01901c23a1c239801912ca0004217849705b2140c37c8eec81c339fc2118e8681af18940708450806b000428c85171ac22bb426685028033000400c8db50f76372a00ccdd501ae006424b8000803300646f28ded083a375200ccdd5003211dc6f080010c5637b42098ddd0922132c231801b0a1e12ac37f8878803337546f684131bba000428c851708e635dc26682d9085e140a000c019006a000406bcded083a379201ac0011ba900ce0038bd4803300046ea80331b6a00046f68039121612042098ddd0a3226c46ec80191bd20a2c6f0852f27da20543ee83e90f9e36e46cb897905c64e746de4033800237b40198db9006a378406b84131bb9035e24984cb2b3603a201ac03b000237b448584750896079417e8034806700040198de1000200d448584750896204c43087630fea00046f685630dd2517c1798dcb1b8e09340738de910ee17c46cb40338002124c01980e901ae3772074c0011ba2124c28c85170996243c3e48dc106c6371c1a18d5081af00042098dec806b5ae46e8403381d20452000c0350842035c000890b006a158c28c851b0a2e39e401982991cfa0ee430e844b102a1d8c3e78473085a39d44bc8e1b051a3a744f98d811c5237cc2e685370aee15ec106822f1d050a3606b8e79121600d414c8473085a10bc2188001084639fc01984cf0b5a100419d850705190cee2118e7f0a36145c23c8509067636145c885e3014e360c0038a8a867739d473e844b102a1f3c0ea851b1be612dc26f819d0e6615c4741954d1cae368c11b833a89bf25e470d81d50a361ce40d885e511aa3a0c01f954d1b4511e673e844b102a1f3c73a89791c361d8c30e83b90ac6146c28b851513ca35d46be8df30dd2177c736853702fa15dc2d24299806a0a642118e7e8533035c73c80010517146428b84cb091635da019c90b1c1600d400080d71cf200cc73e84231cfe0a2c265890f052a250a019c4231cfe00cc28c844b0fba07946fd82fd2d7239b206bc41b00690006236890b006a25bc4a48473130a000473e847901ae37ea146c51f10c9035e01a84730002145c4b289b1085e5d5c25c8aed1ca6219425a817f02f6049400e80d7013e572426f87bd1ace0a041c380ae81af05fc736828d003a37cc4b285190a2e38a406b8d89193e100414c80411015035e28c85170ea2142ca5182ed120e3542000c5190a2e259426587c9121e10c4287851100024c4c71480d71aa205f41a18e6c930b108401a49798a3a146c6134949929225e401a496f929200d44b78979884239fa4b7c0350dbe11b4239850f12de)) (q (ReplayFast.packedGroup 6 0x1e94409830103c614bc27892f68437037c30e96ad0899084617895e7145613ec2828a9483f70db4374829b14a907de38b939f0bb214cc31c41f183ee08f40f8933a83ef08f42dd823b052a12f430a86170b6e16c4343884e83e308f411a85bb00c6022400384bd2c620ff20f7c6150936067e2dd819e83b716ec2db96a315da233a0e9c499119d06f615d8a92835b0a540d3c5b10ade06dc43d81490c2e16fc9cf4095812a125c30388ce833f0bd4334419b8d66227c713964d0cc9027616488588123247c1bf8a0280330064331896080c3076c2f480d101a623ec31e401982e618b40ed8091033606740cf80190da22364175800d003652142f4829725a21adc03081a6803305cc00c809d0359069e9588a96813b1d4404e4019803218b417582e700360c7c821957f01df069c1ef40198122066c0ce85e902e6001c31680ef06d20a5c18f831b05d61adc006833f25a2090c00c89e6835b1e6438640918c5a05cc04889570c7a0c7436881b106b6583c4f580508123024405c817305360a5c0d686b706720cfc0f3838a835b05cc0488297016e410ca42957f0b1a069e37f887a812306940b9809127064c0405d80b7034a1e6470a40918356024424381fb013b18b4335833902e61e6443d809d085a5a820c3d06720d6108c7b5417b8cba198c25f417382f61c14380818710f605cc1c8812106aa233a0b9c17b0c5a3b3c38281db26020bac808801b127205cc2168312830f1c140db418590f221ea0bdc17b0cbe18b4174800d1c320e440fb801b26423b3c38287010df606141748015222217a419c933b139a08fc10d417b8c5a0ba40068e19072207dc00d83930e0a219c95c87010df6076c48d8c7102f6105a0c2ce150e0a00440c281cb12ad0616218887a82f7103492b853b031505d6291820e82e71c0437d88b9120a240209ec3290b22084400a82ec821702c441a404d801647c2008c173009a0044085813d002e4d8c0ba836d072605ec0c2818708860b0448285f6830f0144a8b86c912ce17d44aa418582160134129817482f7005c920825313b905d6085804d26c6004409e801702ea49044ee88c70ade24a20bac10b009a4d8c0288173002204f414488d682e701340088d2f0215011e120824900a62732000c001008d052e0009532809b01340c28142809b06140bd810b02e6197c0a58175027a1f5c008863b09ea1fac3bb81872a7e06240c686711b2635946c58a93161e06f40264187821605cc32f818702ea07844ce84bd04d6063638086fb07bd061e0c2817b021605cc32f813d0fae004427a87eb106e51bc5638c9b0c8231ca0c2c01102f604f4b5e417b821605cc32f865b0cc6052c0ba813d0fae004400b86c910fa165c2d8836d0e5219c40bd808924e63ce20bdc13d021605cc32f81750d92052c43e836d002205ec7ba89a11d120334563417b82ea1b2426d81750ea6042c36485b1027a005c08a81730cbe267419c8521097905ce0ba810b02e61d4ca96888f0d9105ce25f81730296042c0bd86fb031105ee08581750a0505ce0b987bb021505ce008810b2a7e05d409e81ad002e5314124823f0b121ab4b9c414b82ea042c37c86ff0a1a052c364817282ef092412187bf13f105d6085813d002e05d430085ff126e00440908961267505d60088121036e142c398872510aa00440c6416b82d6212c854416b807600dc817414b887e223a008c011027a1c7c0b94113987e306c521885d1881042e0b98113021606140a5850d097d052e09e80170216570c38793a902d61112091cb110975045e120863f0491044e09e84450ea6052c1c9839506da045c089813d02461cac39893a90b1a1374286817d08e60f8c7d083c909c60f043fd8b51156d048e0a58393072a045c089810b027a005c0b581212b8617f426e850b0a1a259c7d08b550792048c0a3416b90560424364414b82165d341de814b05ae069a0a5c13d0226045c14d81e12d7a062426e828c824708bc81a411782e61d4c0858239034e18641ca81212b8617f4285961300d5030606087390485030619081b101320302089c123021604f400b8117072a00445c9829b052e1c3cb2f804102f605d44f6814b02261d442eb412391a60ef208bc10b027a005c091816b022e24ea0b5c59d0b7216cc354817f1165048e0e98117821604f400b817f0246042408b412382fe570c3648117827a05fc464410b830e045cb0a812302ee05fcae1810b1f420cd419f82b11a2d042e08b817702fe570c0918051030e585409e801702d611b40858335067e345c349875105fa09dc51792411e2e3b7c78189951d6d05ae08b817702fe570c0918187027a05ac9208279062105ae0f7811702ee0db402881872c2a04f40f88bb1190e292ca0887e30fb20bcc0b5806d159107c608b805102ee05fc0c38283027a28ba0f7c187027a07ba0bbc123067e04f400b89d511f21112091c117030e585409e812303c21c3cb2f974d077a1374b0a817707be1b2c368958b254207be61f910d00d230e20bbc2790b822ada091c11702fe233a08bc1870246045c14c808904ea0e4c7d0937f00d5048e13a81230532061c1c987510a5a02240f781f1001614ec130833f1da9048e14c8089030e048c0f781f1001614ec0bb850b064905de0c3812303de003413a839303e214f41758539001205dcaf093a908ae) (q (ReplayFast.packedGroup 6 0x67a001c1ef0003000401583608003136c01680010006107420f8f88800700b426d8001005643d42108f8480030004016841d005600b400080030842401a001c02b042a00b40008413000e005c08485bb0842000c322908e800707c4015802d00063fc41f48888800700ac2db85b11ff6185c0174001805a00ac0f885b70b7616c410a8001000641fc9478037251211d4847818f0c2e21ec017c611045210b4009802e8007000410a802d10021eac42187a5102607c4001841f1ee2076c01c809301ce173c2db85b1000e005c30b8615114d00e6016847b0b7600e401b900280733f0471084ed0a8100de24784be800700b420f900c8003085401688010f56210c3d6877f0056136c0f8847d211e000c0008411006e1044113803923d247ac1e68aa0807320e42828540800303dc40087ab10861eb43bf87a50f9a00ec1d98f5b251e2e048f7824f10720eec2a0888d05f203740ef81b50e7a047400040038b76000c25f4037977a26c4943402f895e2132001c0f7005a00ac2db85b1042a11b424f908f01e64f9431b85f9005e000c18082fb26020ba4923922d0c2e0d52017c02d005607c42dd84bd0952063c2088007002e00ac08481f10b7649d461182f100de185c43a8f56800700b410a846d211e00ac07b849f10021eb43bf8007002e04240f88003005e12a42298721031d00be2dd84bc805b00ac0db808d005a07c42b480370056136c2db85bb0b62085400380170c0a052443d861700be04242b2802f127e108c0418f7f1fda04ec23f8301045e1b9c3d5856b108600e2017c4db00be159400380170056042430b85bb10f605240468037005a07c42db85b1042a4374935883d027607ec3d292330f72233c119802f013e4e7c74e8fa70c164b1202fc02b0c2e21ec2dd8149011a00b40f88569006e136c2d88215000e005c30285970c76069c08a82950b9221d433880c521ba3f9c41e916d100e36ac529805f0f4a1cf434b829f0f7221ac0a59004818b16c42dd8149000e005c30b81150b92023401681f10ad200dc26d82150c0a108c7bf88070dbe0dea046c037005a00ac26d81f10b6e16ec2d88007002e46a49348f491fd6052443d80c502c6185c0418011021206b44294083800e08e49cf860b042101d600380170c0a1b7c49b85c9100d00e640385350b92194c9f28944806f00ac26d8265011209cc8d491a50e2e45aa016c4db006e055c01640378056136c86e90e108463dfa017d1a501b23f9a016c02b036e07c46d8802b09b616dc2dd85b1042a001c00b8597029221ec0c3861708e6035c0ed81ef084e12f425f81090aca12843438ab3255e0a543d280e10eb6575c2128581225644bc37391308057136c0f885b70b7616c410a8007134a11b424c848b092e159430b8615005600bc01b902f20ca3b4c27b906b02a2187401692af0f56210c442896d1ed626c406284bd0d1a1a1c14a8318806f136c0178157134a125c041816f005e269424584970106499406f83b9042a11b401585bb03e2136c24c80370aca4abc01c87a51026086c3d6876b039a185430b84dd1362494c025875901161ef41ef8671006e001c51a8fed00ea3a9c0978ced265e2a4a041c215134a11b42458497005600bc2cb85bb03e2136c24c80370aca4abc01c87a51026086c3d6877f0c2a185c26e85b70b62001c041808d13623f9406284bd0d1a1a1c14a8b6c811b00bc4d2848b24c6495420d8fe480731eb43bf87a5102600dc8d58083234500be015821509b6269424c802f02a211b484781f1007226c4503842112323ac201cc9a5093225b4017c9a5092e00e40b781f1134a11b42458497005608542cb84db005e0224847803913622ef42108b14807300ac10a859703e2136c4d2846d0916125c017808910021eb43bf87a5102611cc01d8083007210b430d841308423fe201cc03b10021e9440987ad0efe020c847803907d249dc2108fee807300ec40087a510261eb43bf80831eb21084761402f8076159401787a50f5a1eac409877f0fee0f0c2398039085a2a7c04191ad07d23c3a041c3010c3a113c0f192f7098255a201cc03b078600e41808083082650548de83c50209020e78691b507d2041201cd1c7082646ea017c801133e1392015c4db134a125c2b2849908da07c4015816b215242cc0178413215900be85489b108e609bc855842707861fc4852875b0466240a015c4db134a125c2b2849908da07c42dd8597047626c42398427005600e480c8ecd009600bc04640398b2e16ec2db81f109b6269411d802b08e6109c4d884970aca122c2368039047a020c8728ee9009602361f483c30fe21d6cb5683ce81070234041423d807223a41e187f10eb60f44b5190ce81075ab4041408d807226c42b287630fea0f0c4e984211f020fa4759402b88e6109c4d88089092e1594245849908da08540038ee5202e436c87190e121ae00ac06f804b1efe03146dd808d1032205411e87cf094615fc1ea408d9efe18741dc90e104a211342608e9d052a427c52488990b9a02341e59326847b00ac003876d00ea473cb1a8a928477136c67f41058c3a037c082421b9da63d0c10d8f4a844f00dc1134239852a3e8452a84f9149d084600380171d3a2484108422f844e08bc0628423237908be4cf87ab10860c047da90030dce221c29a8089100d089e4cf87ad0efe) (ReplayFast.packedGroup 6 0x1d5415988b90c2a045a080c33f01c100c601880e1001e010414a829b01d200f4006800b001203dc7d38115020204d40ba94d5034e278a09ac0e101d203dc005803d0082003c018800d053604540808323052a3e9c119811d8412045e070804100161eec3e193d50aea07dc43d41019a3e04046fa89730d0a0cfc0278242822b22842a5853282030b7419982430b2e084441889b311a22a345088a630e7a2562074c0e906720402074c1010d7e003c0208295007a03a40208101001e002c004830902be0a02080c0e9008200f4004823f0492162410940e9866a03860078041005a074c0884031801e0104016400f908200c400096bd108200c4007803d1bea013c0e9408d81120402027c233015a1ad4075833902720064a8f40319082010401e824900621eec05640318112003c0868853024200c4b5e86c915c62d440b58089047203a43a49316806300f402088410486003c0868499096e4bcc01881152d7900c6044839f044d003e0908841008200f400680f7001e00c43dd81110022013c04680e12a5a06d2070c12110821af41168333048607e404481bf01c208e462c811d026a03a43c182ef0fa65a2421540e190820ccc04485ae811b05ac5a8895f15c600440448bb8809f21040008afb0472051a018c00f1082010401e960f015a04440e4801106f219a435a8894801f00c401e80411082092411f85890002048400780091bea084c25f8e53065a063c0704031807a0104420824910820004b5e402785c600040434023804e008c01894c500a22ab42c795f5009e126c046859700020a6c0f088630b82044a046c031004e01440118116804f00c405d80d30832008c4fa81d7004e014403d802505c6093c030849b096e0a5449992f3013e5c1a011c031077e009c0118b85053602340278179010202ec145824e811b01440879749155a02ec06980d4804700c4303808d0de60efc03180f711765af4a628649009e12dc00881e108aa3dd44d0869d057253e40118c9a84a316cc356424f8222072433d403187ca20747bf8031202d09364cc920a847b0224414423b8112589c6504239a93e08d60448829045f001c2a342278ed22e0a112c38114e9081e9d88698836b0224b1e8ad0831310b442740398ea24bcc01c885722dd035620c866f01a9051e0448b3482774b742ec86ba81d715bc0cf404581ba0112030c061011203ac99d40d9aa0a5b04311406180a20b8c07592ff028e03640c4881728320db40c080eb027601440a380d90312018ca3788330f0e0e8c618881728320db434282e325fe01ec03e876906e2258c7c189872722195c09580608313014417192ff00c61d3c10340d9957e51bc41d87ed01b20c5c56a414781d630fc567800719361d3402882e325fe018c98b8853002223dc64f8381289204642f4413b81d60b8c0318007027630fc5678c73193a326c2cd874524524d34008931710a504ee003805105c603ac97f806304b212fc11381c128b252842958119106620ec40187ed0276051c0c4822514e904ee0038b61178e31041b6838109ea02fc09d8ca28313018c2cd83f12c8e0fcc1e286712d562602075c08d01d6001c0c4805110a209340da822704b20892113c1071ee908960318207a8b2528408c80fb0bd223dc42941b5800e2e8c5678547193a264c64d418981d6051e74483f9020700444a640eb811a23b4b4d80d101a63e8419c82cf0979036600896d710a502360da80d301a20efcb4d80070d6e023404481e104f613947d08909116e42cc08182f722f9023602880d101a611cc0da86b701d60efcb4d807b05c601f40038851049a23dc2f4818106da58ac04684b70dda269c1038146811b014403d807d000e036425c8189088212c404680bd0a1d060647b80d10f3a0602075d69b08e21da41cf81f303c2214405f80ea836b034c06884732d36001c008875108e21aac35b897b04362144046882b0369023609086010119086e044878f00d506760ce82bd160908660618444833b0afc50d405b80b650b40ce81ab046a035400084448423150c29d819e841b07043a3852b10662084a9387870cee50ac1f59646840b0e1c294819e83f71d444514189936a06220f8c7490e86363a0f7c6bf00020cfa0f1cb0115de2bcc80e8af083b70e1c0cf408389c2020c60641cd914a4a320dac21902b506b66018c1309fe2ff20d3c8cd067d067e2e180010b79063e5028386830f4c4443d86cf1d3905ce1128561071905ae044952a82a3054482a4157840a0004a014151a09610847b3406780ce1c642a7414b80a2584209dc50d027651e4aec413b839206240868868825f06d4b74411580021b2465d8916821713443c04109a5b246a2082c2a3134628e2073c00104850386449958b0d72593206ec00701ba17140a4840717290376239842f0d7e213a06cc1110392239206bc2a110f503162018472811b27f4035408389f2301a03ac6e50871017e10686c1066d00e63958683117900d6663810b14fd00be074854c805b0a6c14a838f02fe00aeabf887a80070e6c214839e800300ac1b08001005616ec001802f036d000e0008003005a00ac26d81f10b7616c410a8007002e06dc0d3887b0292185c14a811510ea00d41bd846d07ca001c00888530072225c43f83e9211e0d2c7c44039883a108403a8f84806f05ccada402f8292)))) (q (q (ReplayFast.packedGroup 6 0x1c0c1c38205016a01d4af740dba40611cc02289b10a26130426685ad0fba0e1c86385c50eae12f40f480da81fb1dbc0038a5680e3116407e80ff16c9013e038814d0d66001c2e282e31bea013a0a6c6b302ae160c2a482110a8a19944674071888a07bc0ab858900e1029615e80a480eb162403a819e827b01dc49e89d880eb01d4119813d0b6a0cfa09ed08300eb01d42b882952afe213a04ac0dd070d01d61c881a080e30254049405780ae000402881ef0125015e03a801d0b12055c0c78007002e000430a817900ae01c409e81fd159a3d3209ec351027901c60008841031e4ed42b880110c2a1d4c0038fa1270e0ca44568893075a24f451380711d6d015e03a801d000221040c793b50ae216240ab80110c2a1d4c00380cf144e3eec7d7841d1f6e11cc02b80110e1205347d64057908220ac02b842d00a2244a09ec13d1056061a03ac18f00024ed42b8829b052a16240ab8615002211cc0c3882b00ae3a74283886480af015c03a868f25e5063e30a8007002e0cea0bcc5450a9614f43bc935882eb35fc0088b8d1a2a5b5c6bd402f8112527c017416f8286331a02ac055117905361b886d10ed105163a8859d2ac9049e1c89390821b1adc0564109a6424c04b188126814f46dc4028108810711146078083014e2cac3a781790331029e00880a717da24d40ba8bff028a04320a5c1c9034a052a086c1c929860144b07961103060434473414b816e02e45888182828b305c363874302ea2ffc0cc81bf0a12303c60481451a1a2fec05d814a814f05d45ff816f013a20b460780a70932238c420846f2831029e0a680a7031e21041c7973c831f5064607416f82de06645ee838129ce1f9c3f2886d108a020c0b6417582ea303a0bccb4317b905d60cc8bdd060e120c595816f8022305a01dc03b21f6014411b922c82d323ec3d0884680bb06c427e8468807726bc938803b010e40348e3805d24fe111430280010c1a4a4202ec9b1082a4a1a01dd00d24e205a4171929100a20344069807d238e56743d687a70fee1d7401d83e724fe05bc34a842d0a8615242d1805c807749c401d81dd0aca0f0c236816f136212fc9ba927e82d326bc938922d201a015493f81dd0c0e4a448e384e507ce1fe484786932e3902d600380b505221b5a0afc5f307ed053e1018009156904be64d812f029e13ec429414f802213e4651412f98824cbc891932f0022019208fcd1116be344c68c86c50e82131a052c56d0fbd020e0528011035a020c08f84f90e8628e40e18bdb0a4a057c38c812f029d057e08f84f90a4a020c3a1812f023e020c27c852517b61d0c51c81c3078e1b8421194391791053e439809c825f28e425b8bf5157230140379640823f020c51f8c13038a1d3c295883b0fda1e8c5e74083814a1374041814f023e001c60b80a70596270208fc083014a137427c811f029e029a08fc007181e2de40748bc8814f0db4b9e40a5928e13740af81690a0226e45fe812f157205d451c80a7014a303c16694210fd61ddc46e80c8814b2ae4367811f023a347404e839117b61d245f580fb0149047e367811d1a3a2f6c1cb811f2a4904be1bf8bda823f2ae42298c05023e02740bc88250f1604ba0bac11d02e905e62238453235e30120bac09d000e303c55c8bf50b3633844c9416b8eb2222a0b4cb2902bf137427d8b2309e61b3c54e81c1069e02743a38169165642f4419880310da2c84261815f041a586c20e8b25163a0fbc2298d3a82d30d3c04e88f3262234740f5863b031a19c4103967082bf2cac04e84c30989051e50985e88283266c74e41138af615f4899406586fe0df4429401d83de1afc00e81130f8e0cf200ec1ef003a050435f801d00ca2384b5e4065803a019435f821104ba5af400c937c803b0074b5b81470f76066c16a41478d7e044e470844480cb044c03281470226420c35f85c50c0e5ad40568019097a347caa84147ad6e096c089801110a61afc2e286070b2e328458f87492d7a06e405680190c764edc34d8b752b31044eb5b825b02262c7c0a0c6bf0b8a181c0a041138d7e17143038113028304843ab96bd118a02b2089d6b704b61afc2cb8113194a1cfc61685f30c26217c3f686d315a5044eb5b825b0d7e165c58c84550d3a082c31d864711c2044a032d6b704b6165c35f801110a62c7c50c81b90e3a01942f98c2c820f041c0da413f8db2172a09ec723027904e611085a8826b1d340f8411d8cbe07ea065c48d0195045e04483fc82030e041ba40f9803a0b7a04cc099118503a615e89be81c31a244d640cb835609b204ec09d1821029609f8168813b038404e8c15014a0af45e640a5813a03a459681bb09ea1fac41b946e813b03a45968007147a1d3c065809d014a1d3c0038a3d01d22cb436883911a3a29d4283837f1816050459e409d81d22cb46008007147a29d41bf809d2789032e5f783730fa902960748b2d177603e40038a3d177603a459684fb014a21040dd810128f6032a080c0e9165a0654a2940f9871229d2074c01101c33064637822518310106324800f139500f65ec80f8806317b46c8840c801f003c02082450535003e01880e101d2003c020800b00120a6c14a803d0646045c0168fa70202000408e41178566275a01ec041001e00b4018803d0082039c070833f0082003c14d829500163e9c01880e90d0a) (q (ReplayFast.packedGroup 6 0x1d44031839b11f617a408c803326750086003802115e60144042802300560b8c56b82bd25fe038c57894190cc20db494b8181052e0514585402180c2021401080c5004600ac1718933139e014497f8063000e030c07180cb00221d4448a80470ece19fc1de868103d20db42ab88a30bb613bc1fa80bf12e233bc65982bd032502fe9e6882f1076209c3f680bf0e960eaa065c0cb01861d3c3a68970819701440428021018a008c17192ff01aa17a43c880ca81ab021401080c500460b8c02892ff00c604640658f530301032e1cd8296818b0344011802b05c624cc4e7805125fe01f406988fb06d61e840b4808f0bd21c4c46f9321255a12dc1fa853d0ea222d412795871cee5c9428a8133023d008603080850042026e02882e325fe034c06888db0cde00ac4e78933004623ec1b5808f0bd20b8419380c5025622d41ce81e909d50086042809706da014401582e3139e24cc45c80e30e764bfc06980d111b619bc68b802301860e6c47b8ac50bd20fd409584b9052a1c5419582d10c7a129404d802112e233e46598d21057a190a010c0e3000e14ac4178827004202fc2f18b01283102fe67d94331a45026e07180070186026ca0c8b0127ae036a04dc97102be32ca047c02300a2034406988fb0f4227ba01dc03b0d390216042871500c2008c14a4085811e0ce4042933a811f01845c280850046014414a823703d258c4011805100fa023c114875e812f008c14b408580c2008c02882e3052a08dc38a8473097a1a2c0428695109d02162508473084e014401182950e2a08dc10a804500961ffc7e48991242901361f383b10842485201dd3310c822b1a011c1d900a201ec03e80d101a6008c04f8e9d247e009406a855f024a12e425e846d06a61a4c02684cd0502018474e805100f6034c068807d010a027c0ec804d099a137406a802509fa559c05f802b05c6001c13287c502820db403f813d230a2c0401d85e3081100ee01d96b10fb61544b32404d81a20764028807d00f6009406984fd09a9008e05f81d900a201ec03e80230f22054c2a94023813611cc05f81d90056014403d807d01a2034c1718063000e17a408c80cb2e221cb413e80d7009a12f4349893300c221bc476872704ca0a6c011867d134e0db404b899707f646dc0e68113024e2c0420481e30bc6560c1384127839a0aa41db8ee702e6149a026c0d7000e032cb8885e9017e0764015805100fa034406982e311aa049c25b8933009a0184437829b18fe0e6a093c051000e032cb8880d7029206da06bc00701965c44396809b017e01441528e5f0f3a025c25b85ee812f11cc2ff802b00a2034c17184bd12660184393838f012d032e2f4809b08e602fc015805100f601f406880d305c65a2c55384b10a72150c2c9845f0196126406b8097058e3514471825e81af1c9c19589cf116a0a9431a828f2df5032e24f867d0e4e0cac45a948b28d60a3c5eb409b83b200ac028807b00fa034406982e3000e13f4337809b1182032c2568847097a1c9c49989cf2e22276c0a340bf83b200ac02880d101a6001c093957f017e13f4337809b1182032cae193fd028e5c4205fc127002202fc7298e4b2afe035c9c081a8817f049cabf80d101a60044028806108e2076401582e31726127c2398157096e1d4405f872f122a21bc14d87270dfa22dc02a8160817f049cabf805100f601f406985e90e6a4c6405f415780560344069805100c211cc1718b93024e55fc0ec84bd02ae17a4460821f11e212bc9d78339109d055e25e8aa7025622a40b0412780c20764028807b00fa034406988fb024e095434841478c9612cc37740df800e2ea2065c48b028d00ce0ce8fcb006500ae01588ed01be233a015c157014a032c06f802b0cd2014403d807d01a607640b5849b0ee505ae03080d101a611c40ec82e302ae22d4065833900561884028807b00fa0a6c21e8003004a1d9427e898282af037c0288237119d05061cd88fb0ab9037e01580cb26bd036e69182bd1961032e02882e30d6e4bfc35186af00c2032c24b848d08e621ec0a0842f085a21d414a86590e2a1652065c06100a20b8c35b92ff0d461abc015807b00fa034c003837901b6054c2f480cb2d16037c0a6c05101a2034c23984b90802129a06fc87b1cbe1cb4b8840db8f663a7492b82950b7e5a7205fc0072c165c42052c29500c100de03b933a805700dc0158051046e004432f80d101a611c4003933b02a20294555403780a200dc11b802b817e1c14030802b052902fe14d8060806f12fc331865b00a20344069807b00fa018401b80bf052e1f143cd40bf8e0a233a015c391005500de01b863d00b20a5c143829a8147001c67e40758da20e444ea405b801e551a025d15b1f3a10848af40459f1e44742109114805300a44fb89b1109d00a60148421256e26c413f40299e4a00a44679183011201144208121000204bc90492b70bc2178c4d891ff009e11cc1da804b24161114218961110ca0d0438b846d0932122c051915b02a2480c0e880bf01be05aa022d183107e3c94022809300b616240008057000e233c95b861508e601d426685d51d3a144c35d817d052d01d64678473256e0e1c0ed82110ae21aec475829b02fa088c2244045a306233c90492b7170a013c022847324161114218961110ca12642458151240636ec8fa80db0dfa) (ReplayFast.packedGroup 6 0x74350801b0cbe04440a880b50057050c033401f8036008464580330cbe00ac00f84b880570374128401f8042322c0158033003e091c01c84b508e6006c32f865d0ea22414b83810b031500e69a9843307b20f5c01c40338036013c00f80210036091c1248573097a00cc0ff935308665734077403380561ebc25a402b804237d200fc01b003a1a84015801f02a21c8c010872b05a6189c3988c8b000e11cc07584bd048e092434785730aae55b4b8880af07fe01dc298973280571a8c00d401f8036007435092e48037006cb8a8011003e0b6c387401f803a0e0c9b0846d00361b7c00e80070e9e00cc1b6870f09ba4e4c9f5802b0076007c62884e7057a2d2402a8a74803f006c239803306da1c3c26e8047003a00ac0039393007612f49b0874f27d60ef423686df00421b44384807700b201940e9815105fe31a4216801e80cb01dc53a8065057a015602a8b4680cb001c579848919e10166aec92fd0536079c07c4055adae20cc43682bd0b362ebc4bb897502e2131433986750ac61772023d393000e1b5cb6b80fc80770db403a8145110500ae1b6870f09ba006c00e8021000e02b43be8075005500ceb1a801a80570244ade8c50803f48b490584132439006e008801d0042001c0198e3b0036007c056877d00ea099c01584732e66037421989e9114a20442cf8bdb01f62ae2015c021015a069c5cb86fd10f5007e427801b806603dc015801b023a141c22e401b806603dc0158011003a008474e9257007602b4002877d034e1d4403a86852cc6099c43c842d0016006cb9984850dfa0a4c9b5801e8077001c71d933b01462e1c07d889c805300a40574033805600cc0e98150806700ac008801d004200143be86850ea20474019807504ce00ec023834d1171011e08e87510e5a1b3437e8047090a127c20b80ed01e203d2023d749030900ee38789d503e65d243de8b9680670084019402b802200ac0108067006702b40038ce080570074008802100ce1df43a8869f07220184088800700ca40dc68981751a9a2e2c3a685ea803b00cc015801d00aa00ec023805900cb00440c880610a2223f481840598076015400381c7190e344c0ba8059057d011e023803b8076126401581b6807700ec0a88055005600740038011231e460c71d85e7083a1d3461f8acf1686214a01dc01d006600843be811d0ea2015425b8473017600ecae1897b093e072439b403b806600843be80050d0a007408e802b0a1a00ec035849524ae20aa02ac02b028500ce015801d000e00cc32f801126c201549c9806909f605d415f885316be01662f385f31295015600e80330022197c08880610076019c0f980190d4a1c141cb818d082e495c91f8d90807701945cd4033806600ac16c9650806711cc19c8059003a006431d802b0286162c03e80331a3e25840bd82d903ae196c477818d131100ce9b0802b028600ec2c5800709ea1fac3cb87e70f0e0e9402a8071103e00cc68d407da6c200ac0a1803b0b16001c27a87eb0f2e1f9c3c386710d1e364c1d2805500e300cc53a406782220544030c07111e9011e023801c80b3004400e403381562a62015c01d000e205c00886dc803b001c00e802b102e188c8c7402b806600748c78007003a54140309182803b007402c802b00fa019c035407d8066205a033c021021a11cc21688410559016600380672a0a022401586930042030c78a8fbb235202ac03e861f00b2471411587b1029e0fb469785fa80fb00846fa81e1123a02ec1cc40678112050a015c021000e1df431d802b01b20224010877d0c76001c033807d070a04d41d487e5108a10ec5868d291586362a03ec089068d019e03e806712a101f60038d8d1a5a0df40748ce480cf02244bf96c115e900ae003812f00fa00ac187845500ce0d1c64e40678de20e0438d402b800e08ec015822f020e0704033407d800e04bc2f1802b08a900ee003812f0a8e00ea03dc4b7268d018620e939280bb24c4134814280b3471478a9109027246a202ad635160e2c3c33b8cec809b0724b0881a50305012e43a80a6808f00440884045891e24cc8b783648057001c046402395ca05940948b6a80430144011802b004221bc0524033800e151ca4f808c8043014403e80d101a600840e9867a80430214068802305c6014497f807b00fa085406980c3006612dc023815d11ee17a40308265004201644d3866f13de0c34328808b13624cec03b8f55008a012c2be829d04021edc3da87710f9604c4b58926124110086239818900560b8c0268020808f021401582e3006612dc01080d10046273c02892ff01a6011c3a8896300aa05a4454804d925601dc0a88f55009a0932023c02b05c612dc4e7805125fe008c03d807d01a2034c04b80590cde017404c8651008e127c980810901360e7a023c48b008e144a02ec0d301a2014401582e3139e025c02c92ff0046023c4f788a90736068c3bd815a808f09f420084728067021401582e300a24bfc3b387510066145425c8e530046014403d807d01a2034c47b81810692110405084b1029a143a019c085004200ac17187670ea212e44e7805125fe01ec03e80d101a61dcc04b805d026600cc023405d895a18dc02e409780a20b8c97f802b0caa050403f404781be0e7c5724033812e001c028807d00f60b8c97f80d30ee605d4042802b0ece))) (q (ReplayFast.packedGroup 6 0x4c0ea800d00161cac391801d0042079c00d80ad00920b4c0168023039258446fa960f016e02e42d28eab12221a3c0914023805a008400d80ad0032001c0118151004a481c12691832412182403c9682805b0084005872b0e46006c05682d3002601241948e9110190096010800b0e561c8c00d80ad05a6004c00e81e90e620064012836d16ee583c327402580360084056801300161cac00c80212c1e15748fd84211f89008e0058013003a079c0f4801b00421cac39180ad05a60064020810f01ca15740968b771f8a47ec21091f48037004c00587310e561c8c00c85030869004e00587310e56008400981770c61004e00587310e56008c00d85030032008c010800b0036189c009889b0fc218ec9b0867119da0272011c00d00161cc43958723003a0084b088df5170a0a6c14a80b701720e3cabf887b02fe010c488858d109d006e2ba800b00320074010800700361a14002889b00ba171c486401ba6c215d40058671003200740108007067e085c00a8083013a1f844a78429019e338418a82ca802b00645bb839b0042001c3be804b2301003600584ab002a0034010877d0976122c46740158036003400e8b850042583c6fa800b0c5e1cac39180190d0a1a0c34080052642008c123863117263aac00a8555271e11ac2ae848b12461e4c26c4023801a006c010800b0d0a001439180450d0618bc011848b08c6213a011c1510042013405a96508037002c3538bf30015003600c800b091a0032009c7310e561a9419f936702ed0036398872b03c9002e0108bd3001600640108007001a06bc28989b1099a0f7c3ab8013070e1af405740138016004c26e801900ee006c493400d80160064006800b0032145200dc2b527725cca006c48b0019004e9ea800a801b144c22d94411741002e43d800d003a2e14010960f1bea006400581c92c22232c0c1973d0aaa02dc0a5840f001e26dc012830300b6118496284bf00325a740108013139e12e400280ad1d09004e492937680170034010960f1bea006400e800b0a7214f400d802d007a15c401182970736015401889cf06d60104009840d10ce0cbca6b8047006d004e00994b10f3d00c6010801b000a583c006800b0a7200b401e8023003a0a5c02a8019073607b45c284731bbe10bc01d840d006222c4079863309a500ee0108df500265d2405e820f00760cc202ac0210efa233a011ce9d004612f425f84531335008e74e80230db655fa011ce9d0042583c26b803d003a0a3c04f800b0ae207b400d802d001a37d40038263199e4c841c58023162610dc02a4023803a010400c831b29ae008c023807680ab0a04197403d8016006c0168019003a0a6c14a843d0aea3e9c04a8bac805b006400e800703d22e4c14d82950b7203741cd87891d39006e005800d0032007401080070ade15cc14d8295087a0e6c7d38e9d0036092412186b1005a4c9200dc01d001615cc14a80190536000c010843d1f4e001c467833f066a1efc4b9842f2a25002e00d800b007a233a025c761006500f600c8545117d002e0058e9d013e00340108019000e233c3be804b04c61b6c01e404b8042002c467877d000a37d4198835d247e0a02023c021140202d4785400b803a006c2a28295052e00641cd80471b225494433800d170a00846fa800b091a19b2005c54500320084003804b03ea002c20588ef264a278c467404b815a2b9a023c01d052a0034010840d001607d402380ad119d011e006840d2e92006400d85450cce006400e8297073600846fa8007009e400435b80471b422ba2023c0190042007c123956d07c20a1200fc151016a4cea00dc00d003a2e14010960f0032155c00d862b02b23a7451682968037003400e8b850aae0084b07801900364ccc74e82970736283c9f28041093d006e00680211bea006400e80070222006c14d8295000610f47d3801f000a1df4198803d93c60a04016c42f0c05007e03f80c7000e29e4b28401b822200745c285570042583c00c801f00360a5c1cd8a0f27ca5c941bb802d2315006e00e8b850aae007c08880212c1e00641478023007a2ddc00d403d8222006436a836727ca5c94016401f8042583c00c801d015a007c147801b16ee1b545ec83668037044400c801b03e5007e14b803d0735003600c8007001a21ec4f18874801b21ec00e800d003e095c14a81e70042583c3d48b85008e1014a92886701e60d62023c54b003a007c12b86d90042583c3d4946d052a480400c800710ea1d5c2e88503007706dc016807b093d00b60038c9302660afc15e8174803f00745c280212c1e37d400c801f052e0e6c0e496111196060c05b814b00b6385200fc5d910f5003629d801d003200349a5802d0b8d003629d8019003a008402685c703ea00341cd887b0bb20a5a006c00d0012152c2a180212c1e37d400e87a929620ba200dc2af008d006600f8055067e0ce400c868f0e4d006600d801d003e015401d833f0032063494d403b80aa12fc00f805500360cfc19c8731003208240eb8725007624dc24b804a8033007c02a833900360064010897280ab006c35b801e8077006c00f86b70075011e99780608077007c19f83390036006400e8021029200ec0c68df525360cc201dcadd003d00e605780768067020c0488b6e803f00cc00f801d0d42006c25f933b016a126c0a84033803e) (q (ReplayFast.packedGroup 6 0x1401b8005000600a2002c4730bfa07bc0e7847303de10b4001800100261bd41f0400380a200060018005001211cc000842d000d0026002806a800f1814785800c800b27fc0018001000a0024003842d001626a41f040078012181400383a1008a58d41b68822800f00040018005001205243649529008e0ce400b8235000e006400a804d003621cca72864703ba08ac38c86770fce59a43e884dd060a0c2c2b382d101ee347c19895e11721005e000800907ea052436480892c6a51bc1b68381105e2024411801680370a6c14a957f071e0d5c19c803b00a9002643d84dd000205243648605008e00241d08007002a4cd43f387e510da21140b680199c3a006a00ac3811c3a0052004c001008e052430c873b0a5620ec3f680090d920224b1a801929ce0dbc00e8c2f057600ba00ec36d105e202441988210012001400083390292186436495292cba0a6c94d81e703d2007c15d8041003a00b466d813f01c203e40158595078a0f741ed9527288635b200fc36d16ae33ac6628cdb027e038407c802b0b2a0f141ee952719b90066002963506da000402381490c321cec29588331042002419c887b09ba1b24a94804514ea012414d929b00a6079c0f4813f12fa038407c802b0b2a0f141ee83db2a4e342465780b30069002600081490d920134b1a804b0702313401840058002000c0028f190071001e02c8ce2800700240038019001627fc004821b0005002600486eb0032010c01e8115046254b476b4017985e523c64140078002001a00ac0330702006a008c33f001e004430a80270b6a0acc3aa86bf0d4e00fc00b80928023005400885aa802b00540c782c9056e016c0129635070203f200ac07705920adc15987552cba186400f805b0bf201cc3a796252c6a528407e802106da0e0407f84b709d2008a008c2bb177e00441c0801480230aec0288011009e1afc03b88ab00ae01bc6098f330e9e548c17f963480230acc3aa88412cba186402d8bcf0bf200442748391012258d200ad63500b5000e0018014802f005c02f405b8006041202cc0030379015600180c080a7000c080404d8006299a025c003135501260018880808f000c3eb404580062d42021c003155901060018b52807f005c3c2403d80063ffa01dc003039500d60018a6e8067000c53840318006285a017c00314a900b60018a7c8057005c2ab4025800629a2011c003151100860018a60803f000c50a401d80062a6a00dc0031529005e00180168033000c842800908890036005800c800f001c0908b51047a1b240174015958e26840668f748027002c03b8003002600645088bf514fe2bf45bd806d002a1dd43f483a706fe340200cc00b00262fd40018a7f15fa01b403b8d010022359cb788381032e22ba00ac07701922dea005c077028627fc4dd8077000e29fc0e183af0fca21143f3886d1aca00540088d6700161374680838102d9002e6b3801513fe26ec03b800714fe070c1d787e70fa2359400581dd00023404a9483810c8e0c2c18280f705a2578400c833104560cb200ccd670032359200acb7b003621c400d84dd13fe26ec03b800714fe070c1d787e70fa2002c0ee8001002a059c0b186c91a021b8cae1401b93fe26ec03b800714fe070c1d787eb1a020dfc4a9401980ee050c4ad88730cf234e2005c00700ee002c0a18a7e801701dc0b7800713fe002c00d801d06da00643f58777015100761b68e88803701dc0a189ff000e002c1b680190fc61f043f5877700ee29fc66380b10fde0a54031824b054e039a005c29b0015006603b8f2f074e070c541400b803a040c003801b04b629240e189ff00ee31dc42d87e30f8230840588001042a1814005801f0ac2006426487a70eba169cba285790555007e86890d28037006c00ec11b0032001c1a5401b8022253438b80770032193403b919a803301dc7d6401580ee00d2009c0770285003e0018444801b08640018a80801748f49224009919e001c043800900c612f4427933b136204dc08b800d000e0004005824100a6531414d836d03f21c4439d82150012018c25e8a0d109e12fc23684dd052a1f5c13289b1027604dc08c961702a24cbc1d594490fce2bdc0ef9500801b0004005829508e654a4b2e800910f612f42168e9d24ea568a005c007000254a4004803f010212f4b148941119d0026013881a800b0004123400380160014353800b000a16142cb87310e561c8c3388019003a0084061880f0efa002410a84bd03b6394c34784af0ab207a4af7846d2c1e0a6c162836d0366072400182130c92287453a9647068900265d6800580161cac00c801d0026008c012801f0036001400a800d02aa003c087934b01ca14ec01540058046002c39587230d0a0014775821c800b008c01280190fc2253c00e8013001207b429d800b0d0a007c012872b00320014ba4810f01ca00ae2ae8cce800b008c010801b000a007c0128151016a24aa004c01b0042002c342800500461a0433f801f004a004c0ea87310e561c8c00c801d000e07d49a585570012583c424855d28da087432a803312d1007e011801300161cc43918019003e10d42b986850f19007e00e80250082008c0058021001a1a14002801e801b0094011800d0032008419f8151016a00aca7091912306462424f853f0fe2204cb7a852e804b072401085a08047) (ReplayFast.packedGroup 0 0x7800500060004008806a800b213c001c473085a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37005 : (runProg 6 (evenMask 217) (s37005,get4 s37005 0) p37005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h70 h76 h87 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7015 u70 70),(R u1 Z3 1)⟩,⟨Z939,(R Z4714 u112 112),(R (R Z7644 u28 28) u98 98),Z939⟩,⟨Z1912,Z5296,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6174,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3879,Z7169,(R (R Z189 u76 76) u100 100)⟩,⟨Z1090,(R Z4865 u100 100),(R Z7806 u118 118),Z1090⟩,⟨Z2156,Z5395,Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R Z6558 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,Z4140,(R Z7309 u88 88),Z478⟩,⟨Z1308,(R (R Z5032 u76 76) u112 112),Z1308,Z1308⟩,⟨(R u38 Z2366 38),(R (R (R Z5547 u90 90) u100 100) u112 112),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3216,Z6790,Z3216,Z3216⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4332 u87 87) u100 100),(R (R Z7501 u28 28) u88 88),(R Z718 u70 70)⟩,⟨(R u32 Z1513 32),(R Z5156 u100 100),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2610 49),(R Z5853 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R Z6908 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7054 u88 88),(R u65 Z31 65)⟩,⟨Z980,(R Z4750 u76 76),(R Z7677 u28 28),Z980⟩,⟨(R u38 Z1943 38),(R (R Z5317 u87 87) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2927 49),(R Z6294 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3994 u90 90),(R Z7200 u118 118),(R Z244 u70 70)⟩,⟨Z1136,(R (R Z4906 u76 76) u87 87),Z1136,Z1136⟩,⟨Z2189,Z5415,Z2189,Z2189⟩,⟨Z3099,Z6670,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),(R Z4196 u87 87),Z7345,(R u15 Z531 15)⟩,⟨Z1375,(R Z5063 u100 100),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5577 u90 90) u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6817,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4418 u90 90),(R (R Z7523 u88 88) u98 98),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5190,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2667,(R Z5990 u98 98),Z2667,Z2667⟩,⟨Z3465,(R (R Z6936 u70 70) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,Z7098,(R u65 Z69 65)⟩,⟨(R Z1018 u88 88),(R Z4784 u87 87),Z7711,(R Z1018 u88 88)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5337 u90 90),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2972,(R (R Z6394 u88 88) u118 118),Z2972,Z2972⟩⟩,⟨⟨(R Z349 u87 87),Z4042,(R Z7225 u118 118),(R Z349 u87 87)⟩,⟨(R u32 Z1193 32),(R Z4939 u76 76),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2295,(R (R Z5450 u87 87) u112 112),Z2295,Z2295⟩,⟨Z3119,(R Z6723 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),(R Z4260 u90 90),(R Z7395 u118 118),(R u15 Z622 15)⟩,⟨Z1447,Z5085,Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z5648 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z6840 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4504,(R (R Z7562 u88 88) u118 118),(R u15 Z765 15)⟩,⟨(R u38 Z1723 38),(R Z5209 u87 87),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2696 u100 100),(R Z6043 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3536,(R (R Z6969 u70 70) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3842,(R Z7128 u98 98),Z139⟩,⟨Z1074,(R Z4807 u87 87),(R Z7756 u98 98),Z1074⟩,⟨Z2128,Z5358,Z2128,Z2128⟩,⟨Z3005,(R Z6482 u28 28),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z426 1),(R Z4098 u76 76),(R (R Z7255 u98 98) u118 118),(R u1 Z426 1)⟩,⟨Z1274,(R (R Z4960 u76 76) u87 87),Z1274,Z1274⟩,⟨(R u38 Z2350 38),(R (R Z5503 u87 87) u112 112),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3186,Z6751,Z3186,Z3186⟩⟩,⟨⟨Z688,Z4301,(R Z7434 u98 98),Z688⟩,⟨Z1493,(R Z5109 u90 90),Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R (R Z5779 u100 100) u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R Z6883 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z887,Z4646,(R (R Z7595 u98 98) u118 118),Z887⟩,⟨(R Z1813 u100 100),(R Z5234 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 Z2765 38),(R Z6079 u70 70),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3613,(R (R Z6992 u70 70) u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R (R Z7034 u70 70) u118 118),(R u65 Z19 65)⟩,⟨Z952,Z4724,(R (R (R Z7650 u28 28) u98 98) u118 118),Z952⟩,⟨(R Z1919 u102 102),Z5304,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2872,(R Z6194 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3886,(R Z7174 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1094,Z4888,(R Z7838 u118 118),Z1094⟩,⟨(R Z2162 u44 44),Z5400,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6566 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z485,Z4168,(R (R Z7318 u88 88) u118 118),Z485⟩,⟨(R Z1312 u28 28),(R (R Z5047 u76 76) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2381,(R Z5560 u90 90),Z2381,Z2381⟩,⟨(R Z3225 u118 118),(R (R Z6796 u88 88) u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4360 u87 87),(R (R Z7506 u28 28) u88 88),(R Z722 u70 70)⟩,⟨Z1517,Z5173,Z1517,Z1517⟩,⟨(R u113 Z2624 113),(R Z5865 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R (R Z6915 u70 70) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7082 u88 88),(R u1 Z36 1)⟩,⟨Z989,(R Z4758 u100 100),(R (R Z7685 u28 28) u118 118),Z989⟩,⟨(R Z2001 u40 40),(R (R Z5323 u87 87) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R Z6311 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4002,(R (R Z7205 u88 88) u98 98),(R u38 Z263 38)⟩,⟨(R Z1153 u31 31),(R (R Z4917 u76 76) u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2217 108),(R (R Z5419 u87 87) u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R Z6703 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),Z4224,(R Z7354 u98 98),(R u79 Z556 79)⟩,⟨Z1382,(R Z5069 u112 112),Z1382,Z1382⟩,⟨(R Z2478 u40 40),(R (R Z5581 u90 90) u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R Z6821 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4440,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u79 Z750 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),Z5195,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨Z2671,Z6006,Z2671,Z2671⟩,⟨Z3491,(R (R Z6946 u70 70) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7107 u28 28),(R u1 Z91 1)⟩,⟨(R Z1022 u88 88),(R Z4789 u100 100),(R Z7733 u98 98),(R Z1022 u88 88)⟩,⟨Z2099,(R Z5342 u100 100),Z2099,Z2099⟩,⟨Z2981,(R Z6412 u98 98),Z2981,Z2981⟩⟩,⟨⟨(R Z376 u40 40),(R Z4052 u76 76),(R Z7229 u28 28),(R Z376 u40 40)⟩,⟨(R u32 Z1199 32),(R Z4945 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2321,(R (R Z5470 u87 87) u100 100),Z2321,Z2321⟩,⟨(R u63 Z3140 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4268,(R (R Z7399 u28 28) u88 88),(R u79 Z645 79)⟩,⟨Z1465,(R Z5090 u87 87),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R Z5671 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6846 u98 98) u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4568 u100 100),(R Z7567 u28 28),(R u79 Z786 79)⟩,⟨Z1771,(R (R Z5218 u87 87) u112 112),Z1771,Z1771⟩,⟨Z2700,(R (R Z6054 u28 28) u70 70),Z2700,Z2700⟩,⟨Z3546,(R (R Z6973 u28 28) u70 70),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z155,Z3854,(R Z7134 u98 98),Z155⟩,⟨Z1078,(R Z4812 u87 87),(R (R Z7764 u98 98) u118 118),Z1078⟩,⟨Z2134,Z5362,Z2134,Z2134⟩,⟨(R Z3014 u90 90),(R Z6490 u28 28),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4110 u76 76),(R Z7263 u118 118),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),(R (R Z4964 u76 76) u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2354,(R Z5507 u87 87),Z2354,Z2354⟩,⟨Z3195,Z6758,Z3195,Z3195⟩⟩,⟨⟨Z692,Z4305,(R Z7444 u98 98),Z692⟩,⟨Z1497,(R Z5113 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2549 49),(R Z5787 u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z6890 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z903,Z4676,(R Z7610 u118 118),Z903⟩,⟨Z1822,(R Z5248 u100 100),Z1822,Z1822⟩,⟨(R u38 Z2770 38),(R Z6091 u70 70),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3617,(R (R Z6998 u70 70) u98 98),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7040,(R u65 Z23 65)⟩,⟨Z967,(R Z4733 u76 76),(R Z7656 u28 28),Z967⟩,⟨(R u38 Z1929 38),(R Z5308 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2883 u40 40),Z6210,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3976 u76 76),Z7180,(R u1 Z207 1)⟩,⟨(R (R Z1123 u70 70) u88 88),Z4897,(R Z7852 u118 118),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2168,Z5405,Z2168,Z2168⟩,⟨Z3068,Z6586,Z3068,Z3068⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4180,(R Z7330 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1356,(R (R Z5053 u76 76) u112 112),Z1356,Z1356⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5567 u90 90),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R Z3229 u118 118),(R Z6802 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4374 u90 90),(R (R Z7511 u28 28) u88 88),(R u15 Z728 15)⟩,⟨Z1535,(R Z5179 u112 112),Z1535,Z1535⟩,⟨(R u113 Z2635 113),(R Z5879 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,(R Z6921 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z7087 u88 88),(R u1 Z40 1)⟩,⟨Z1004,(R Z4769 u87 87),(R Z7689 u98 98),Z1004⟩,⟨(R u104 Z2007 104),(R Z5327 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z6346,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4024,(R Z7212 u88 88),(R u15 Z308 15)⟩,⟨(R u32 Z1184 32),(R Z4921 u76 76),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2224 108),(R (R Z5426 u87 87) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3110,(R Z6713 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R Z586 u28 28),(R Z4238 u112 112),(R Z7361 u98 98),(R Z586 u28 28)⟩,⟨Z1393,(R Z5073 u87 87),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z5585 u90 90),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z6827 u28 28) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4460,(R (R Z7537 u88 88) u118 118),(R u79 Z757 79)⟩,⟨Z1659,Z5201,Z1659,Z1659⟩,⟨Z2680,Z6026,Z2680,Z2680⟩,⟨Z3498,(R (R Z6950 u70 70) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R Z7114 u28 28),(R u65 Z116 65)⟩,⟨Z1046,Z4796,(R (R Z7739 u98 98) u118 118),Z1046⟩,⟨Z2109,Z5347,Z2109,Z2109⟩,⟨Z2989,(R Z6443 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u104 Z386 104),(R Z4060 u76 76),(R Z7238 u98 98),(R u104 Z386 104)⟩,⟨Z1235,(R Z4949 u76 76),Z1235,Z1235⟩,⟨Z2338,(R Z5489 u87 87),Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6737,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4284,(R (R Z7409 u88 88) u118 118),(R u79 Z656 79)⟩,⟨Z1478,(R Z5099 u87 87),Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z5698 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6854 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4580 u100 100),(R Z7578 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,(R Z5222 u90 90),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z6059 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R (R Z6979 u28 28) u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z160,Z3863,(R Z7143 u118 118),Z160⟩,⟨Z1082,(R (R Z4822 u90 90) u112 112),(R (R Z7768 u98 98) u118 118),Z1082⟩,⟨Z2142,(R Z5377 u100 100),Z2142,Z2142⟩,⟨Z3018,(R Z6527 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R Z4120 u76 76),(R Z7270 u118 118),(R u65 Z450 65)⟩,⟨Z1294,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1294,Z1294⟩,⟨Z2358,(R Z5518 u90 90),Z2358,Z2358⟩,⟨Z3199,(R Z6765 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z697,Z4310,(R (R Z7451 u98 98) u118 118),Z697⟩,⟨(R u32 Z1502 32),(R Z5128 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2571 113),(R Z5833 u112 112),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,(R (R Z6899 u70 70) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z912 u90 90),Z4692,Z7631,(R Z912 u90 90)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5269 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R Z6099 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R Z7005 u70 70),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,Z7044,(R u65 Z27 65)⟩,⟨Z973,(R (R Z4741 u76 76) u100 100),(R Z7663 u28 28),Z973⟩,⟨(R u38 Z1933 38),Z5312,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6254 u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3985,(R Z7188 u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1127 u70 70) u118 118),Z4902,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨(R u108 Z2175 108),Z5411,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6622 u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z512,Z4189,(R Z7339 u28 28),Z512⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5058 u87 87),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5571 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6807,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4404 u90 90),(R Z7519 u88 88),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5186,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2661,Z5962,Z2661,Z2661⟩,⟨Z3458,(R Z6931 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7094 u88 88),(R u1 Z44 1)⟩,⟨Z1011,(R Z4780 u112 112),(R Z7696 u98 98),Z1011⟩,⟨Z2029,(R Z5333 u90 90),Z2029,Z2029⟩,⟨Z2961,(R Z6359 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R Z4034 u112 112),Z7216,(R u79 Z331 79)⟩,⟨Z1188,(R (R Z4933 u76 76) u112 112),Z1188,Z1188⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R Z5430 u87 87) u90 90),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3114 108),(R (R Z6719 u28 28) u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4250,(R Z7375 u118 118),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5078 u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z5613 u100 100) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6831,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4476 u100 100),(R (R Z7544 u88 88) u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5205,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2688,(R Z6035 u70 70),Z2688,Z2688⟩,⟨Z3517,(R (R Z6956 u70 70) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R Z7118 u98 98),(R u65 Z127 65)⟩,⟨Z1059,(R Z4800 u87 87),(R Z7745 u98 98),Z1059⟩,⟨Z2115,Z5351,Z2115,Z2115⟩,⟨Z2994,(R (R Z6456 u28 28) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R Z4076 u76 76),(R Z7249 u98 98),(R u1 Z408 1)⟩,⟨Z1254,(R (R Z4953 u76 76) u87 87),Z1254,Z1254⟩,⟨Z2345,(R (R Z5495 u87 87) u112 112),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z6746 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4292,(R Z7423 u28 28),(R u79 Z660 79)⟩,⟨Z1482,(R Z5103 u90 90),Z1482,Z1482⟩,⟨Z2541,(R (R Z5764 u100 100) u112 112),Z2541,Z2541⟩,⟨Z3317,(R Z6872 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4634 u112 112),(R Z7589 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,(R Z5230 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z6067 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,(R Z6984 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3873,Z7159,Z165⟩,⟨Z1086,Z4835,(R Z7792 u118 118),Z1086⟩,⟨Z2146,(R Z5381 u100 100),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6539 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z463,(R Z4130 u87 87),Z7291,Z463⟩,⟨Z1298,(R (R Z4998 u76 76) u112 112),Z1298,Z1298⟩,⟨(R u38 Z2362 38),(R (R Z5528 u90 90) u112 112),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3209,(R Z6777 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z709,(R (R Z4316 u87 87) u90 90),(R Z7490 u88 88),Z709⟩,⟨Z1507,(R Z5152 u100 100),Z1507,Z1507⟩,⟨(R u49 Z2595 49),Z5846,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R (R Z6903 u70 70) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z917,Z4698,(R Z7640 u28 28),Z917⟩,⟨(R u38 Z1874 38),(R Z5276 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2834 127),(R Z6130 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3641,(R Z7010 u70 70),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R (R Z7025 u70 70) u118 118),(R u1 Z5 1)⟩,⟨Z940,(R Z4716 u112 112),(R (R Z7646 u28 28) u98 98),Z940⟩,⟨Z1913,Z5297,Z1913,Z1913⟩,⟨(R Z2855 u87 87),(R Z6178 u88 88),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R Z190 u100 100),Z3880,(R Z7170 u118 118),(R Z190 u100 100)⟩,⟨Z1091,(R Z4866 u100 100),(R Z7813 u118 118),Z1091⟩,⟨(R Z2157 u44 44),Z5396,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6559 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z482,Z4142,(R (R Z7310 u88 88) u98 98),Z482⟩,⟨(R Z1309 u28 28),(R (R Z5038 u76 76) u112 112),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z2367,(R (R Z5548 u90 90) u100 100),Z2367,Z2367⟩,⟨Z3219,(R Z6793 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R Z719 u70 70),(R Z4348 u87 87),(R (R (R Z7502 u28 28) u88 88) u98 98),(R Z719 u70 70)⟩,⟨(R u32 Z1514 32),(R Z5168 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2621 113),(R Z5857 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,(R Z6909 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7057,(R u65 Z32 65)⟩,⟨Z982,Z4751,(R Z7682 u28 28),Z982⟩,⟨(R u38 Z1944 38),(R Z5319 u87 87),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2930 49),Z6298,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z256 38),(R Z3996 u90 90),(R Z7202 u88 88),(R u38 Z256 38)⟩,⟨Z1141,(R (R Z4907 u76 76) u90 90),Z1141,Z1141⟩,⟨Z2203,Z5416,Z2203,Z2203⟩,⟨(R u108 Z3100 108),(R Z6694 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4200 u90 90),(R Z7351 u118 118),(R u79 Z550 79)⟩,⟨Z1376,Z5066,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5578 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6818 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4420 u90 90),(R (R Z7525 u88 88) u98 98),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5191,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,(R Z5991 u98 98),Z2668,Z2668⟩,⟨Z3467,(R Z6938 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3773,Z7104,(R (R Z87 u70 70) u98 98)⟩,⟨(R Z1019 u88 88),(R Z4785 u90 90),(R Z7728 u118 118),(R Z1019 u88 88)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5338 u90 90),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2976,(R Z6398 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z353,Z4044,Z7226,Z353⟩,⟨(R u32 Z1196 32),(R Z4940 u76 76),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2304,(R Z5451 u87 87),Z2304,Z2304⟩,⟨Z3124,(R Z6725 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z632 15),Z4262,Z7396,(R u15 Z632 15)⟩,⟨Z1452,Z5086,Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z5649 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6842 u98 98),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4512,(R Z7563 u88 88),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1736,(R Z5210 u87 87),Z1736,Z1736⟩,⟨(R Z2697 u100 100),(R (R Z6046 u70 70) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3538,(R Z6970 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3845,(R Z7129 u98 98),Z141⟩,⟨(R Z1075 u87 87),(R (R Z4809 u87 87) u112 112),(R (R Z7757 u98 98) u118 118),(R Z1075 u87 87)⟩,⟨Z2130,(R Z5359 u112 112),Z2130,Z2130⟩,⟨Z3008,(R (R Z6486 u28 28) u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z434 65),(R Z4100 u76 76),(R Z7256 u98 98),(R u65 Z434 65)⟩,⟨Z1280,(R (R Z4961 u76 76) u87 87),Z1280,Z1280⟩,⟨Z2351,(R (R Z5504 u87 87) u112 112),Z2351,Z2351⟩,⟨Z3188,(R Z6752 u28 28),Z3188,Z3188⟩⟩,⟨⟨Z689,Z4302,Z7436,Z689⟩,⟨Z1494,(R Z5110 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2546 49),(R (R Z5783 u100 100) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z6884 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z888,Z4648,(R Z7596 u98 98),Z888⟩,⟨(R Z1814 u100 100),Z5241,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u38 Z2767 38),(R Z6086 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3614,(R (R Z6993 u70 70) u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z7035 u70 70),(R u65 Z20 65)⟩,⟨(R Z964 u87 87),Z4726,(R (R Z7651 u28 28) u98 98),(R Z964 u87 87)⟩,⟨(R Z1920 u102 102),Z5305,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2877,(R Z6195 u98 98),Z2877,Z2877⟩⟩,⟨⟨Z194,(R Z3918 u90 90),(R Z7176 u28 28),Z194⟩,⟨Z1095,(R Z4890 u112 112),Z7839,Z1095⟩,⟨(R u108 Z2163 108),Z5401,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3061 127),(R Z6567 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,Z4170,Z7321,Z492⟩,⟨(R Z1314 u28 28),(R Z5050 u76 76),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2384,(R (R Z5562 u90 90) u112 112),Z2384,Z2384⟩,⟨Z3226,(R Z6797 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R Z723 u70 70),(R Z4364 u87 87),(R (R Z7508 u28 28) u88 88),(R Z723 u70 70)⟩,⟨Z1518,(R Z5174 u112 112),Z1518,Z1518⟩,⟨(R u113 Z2632 113),(R Z5869 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R Z6916 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R (R Z7083 u28 28) u88 88),(R u1 Z37 1)⟩,⟨Z998,(R Z4764 u112 112),(R Z7686 u28 28),Z998⟩,⟨(R Z2002 u40 40),(R Z5324 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),Z6314,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4012 u100 100),(R Z7206 u88 88),(R u38 Z267 38)⟩,⟨(R Z1154 u31 31),(R Z4918 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2218 108),(R (R (R Z5421 u87 87) u90 90) u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),Z6706,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4226,(R Z7358 u98 98),(R u79 Z557 79)⟩,⟨Z1389,Z5070,Z1389,Z1389⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5582 u90 90) u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z6823 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4452,(R (R Z7530 u88 88) u98 98),(R u79 Z751 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z5196,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨Z2672,Z6014,Z2672,Z2672⟩,⟨Z3493,(R (R (R Z6947 u28 28) u70 70) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R (R Z7108 u28 28) u98 98),(R u1 Z92 1)⟩,⟨Z1023,Z4792,(R Z7735 u98 98),Z1023⟩,⟨Z2104,Z5344,Z2104,Z2104⟩,⟨Z2984,Z6414,Z2984,Z2984⟩⟩,⟨⟨(R Z377 u40 40),(R Z4054 u76 76),(R Z7235 u28 28),(R Z377 u40 40)⟩,⟨(R u32 Z1200 32),(R Z4946 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2326,(R (R Z5471 u87 87) u100 100),Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6730 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4274 u100 100),(R Z7400 u88 88),(R u79 Z646 79)⟩,⟨(R Z1469 u31 31),(R (R Z5092 u87 87) u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2534 113),(R Z5683 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z6847 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4572 u100 100),(R (R Z7568 u28 28) u98 98),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1773,(R Z5219 u87 87),Z1773,Z1773⟩,⟨(R u49 Z2706 49),(R (R Z6055 u28 28) u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,(R (R Z6974 u28 28) u70 70),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z156,Z3858,(R (R Z7135 u98 98) u118 118),Z156⟩,⟨Z1079,(R Z4814 u90 90),(R Z7765 u98 98),Z1079⟩,⟨Z2135,(R Z5374 u100 100),Z2135,Z2135⟩,⟨(R Z3015 u90 90),(R Z6494 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u76 76),Z7264,(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),(R (R Z4965 u76 76) u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2355,(R Z5508 u87 87),Z2355,Z2355⟩,⟨Z3196,Z6761,Z3196,Z3196⟩⟩,⟨⟨Z694,Z4306,(R Z7445 u98 98),Z694⟩,⟨Z1499,(R Z5114 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z5788 u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R (R Z6891 u70 70) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z906,(R Z4678 u112 112),(R Z7621 u118 118),Z906⟩,⟨Z1828,(R Z5254 u112 112),Z1828,Z1828⟩,⟨(R u38 Z2773 38),(R (R Z6094 u70 70) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3618,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R Z7041 u28 28),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R Z4735 u76 76),(R Z7657 u28 28),(R Z969 u87 87)⟩,⟨(R u38 Z1930 38),(R Z5309 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2884 u40 40),Z6218,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z3978,Z7185,(R u1 Z212 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4899 u112 112),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2169,Z5407,Z2169,Z2169⟩,⟨Z3071,(R Z6594 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4184,(R Z7332 u28 28),(R (R Z509 u76 76) u90 90)⟩,⟨Z1361,(R Z5054 u76 76),Z1361,Z1361⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z5568 u90 90) u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),(R Z6803 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4384 u90 90) u100 100),(R (R Z7512 u88 88) u98 98),(R u15 Z731 15)⟩,⟨Z1536,Z5181,Z1536,Z1536⟩,⟨(R u113 Z2636 113),(R Z5915 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R Z6924 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7089 u88 88),(R u1 Z41 1)⟩,⟨Z1005,(R Z4770 u90 90),(R Z7693 u98 98),Z1005⟩,⟨(R u104 Z2009 104),(R Z5328 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6350 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4026,(R (R Z7213 u88 88) u118 118),(R u15 Z309 15)⟩,⟨Z1185,(R (R Z4922 u76 76) u87 87),Z1185,Z1185⟩,⟨Z2230,(R (R (R Z5427 u87 87) u90 90) u112 112),Z2230,Z2230⟩,⟨(R u108 Z3111 108),(R Z6714 u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4240 u112 112),Z7366,(R Z587 u44 44)⟩,⟨Z1429,(R Z5074 u90 90),Z1429,Z1429⟩,⟨(R u49 Z2514 49),(R Z5586 u90 90),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z6828 u28 28),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,Z4464,(R Z7538 u88 88),Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5202,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,(R Z6030 u70 70),Z2682,Z2682⟩,⟨Z3500,(R (R Z6951 u70 70) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z7115 u28 28),(R u65 Z117 65)⟩,⟨Z1048,Z4797,(R Z7740 u98 98),Z1048⟩,⟨Z2110,(R Z5348 u112 112),Z2110,Z2110⟩,⟨Z2990,Z6446,Z2990,Z2990⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4064 u76 76) u87 87),(R Z7246 u118 118),(R u104 Z397 104)⟩,⟨Z1236,(R Z4950 u76 76),Z1236,Z1236⟩,⟨Z2342,(R (R Z5490 u87 87) u112 112),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6738 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4286,(R Z7410 u88 88),(R u79 Z657 79)⟩,⟨Z1479,(R Z5100 u87 87),Z1479,Z1479⟩,⟨(R u113 Z2538 113),(R Z5702 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),Z6855,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4582 u100 100),(R Z7586 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R Z5223 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R (R Z6062 u70 70) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3864,Z7144,Z161⟩,⟨Z1083,(R Z4823 u90 90),Z7773,Z1083⟩,⟨Z2143,(R (R Z5378 u100 100) u112 112),Z2143,Z2143⟩,⟨(R u63 Z3019 63),(R Z6534 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4122,Z7287,(R u65 Z452 65)⟩,⟨Z1295,(R (R Z4976 u76 76) u90 90),Z1295,Z1295⟩,⟨(R u38 Z2359 38),(R Z5520 u90 90),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3200,(R Z6767 u28 28),Z3200,Z3200⟩⟩,⟨⟨Z703,Z4312,Z7458,Z703⟩,⟨(R u32 Z1503 32),(R Z5134 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2576 113),(R Z5834 u112 112),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,(R Z6900 u70 70),Z3392,Z3392⟩⟩,⟨⟨Z913,(R Z4693 u112 112),(R Z7632 u118 118),Z913⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5272 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),Z6102,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R Z7006 u70 70),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,Z7050,(R u65 Z28 65)⟩,⟨Z974,(R Z4744 u76 76),(R (R Z7665 u28 28) u118 118),Z974⟩,⟨(R u38 Z1934 38),(R (R Z5313 u87 87) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2912,(R Z6255 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3986,(R Z7190 u28 28),(R u65 Z237 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z4903,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R u108 Z2178 108),(R Z5412 u112 112),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6623 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4190,(R Z7340 u28 28),(R u15 Z517 15)⟩,⟨Z1369,(R Z5059 u90 90),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5573 u90 90) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6808 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4406 u90 90) u112 112),(R (R Z7520 u88 88) u118 118),(R u79 Z742 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5187 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2664,Z5970,Z2664,Z2664⟩,⟨Z3460,(R (R Z6932 u70 70) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R Z7095 u28 28),(R u1 Z45 1)⟩,⟨Z1012,Z4781,Z7702,Z1012⟩,⟨(R u104 Z2066 104),(R Z5334 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2965,(R (R Z6362 u88 88) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4036 u112 112),(R Z7217 u98 98),(R u79 Z335 79)⟩,⟨(R u32 Z1190 32),(R Z4934 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R Z5439 u87 87) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3115,(R Z6720 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4254 u87 87),Z7376,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5081,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),(R Z5615 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z6836,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),Z4482,(R Z7545 u88 88),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5206,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2691,(R Z6038 u70 70),Z2691,Z2691⟩,⟨Z3519,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7125,(R u65 Z128 65)⟩,⟨(R Z1070 u87 87),(R Z4801 u87 87),(R (R Z7746 u98 98) u118 118),(R Z1070 u87 87)⟩,⟨Z2116,(R Z5353 u100 100),Z2116,Z2116⟩,⟨Z2997,(R Z6458 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4082 u76 76) u100 100),(R Z7251 u98 98),(R u1 Z411 1)⟩,⟨Z1259,(R (R (R Z4956 u76 76) u87 87) u100 100),Z1259,Z1259⟩,⟨Z2347,(R Z5496 u87 87),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6747,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4294,(R (R Z7424 u28 28) u98 98),Z669⟩,⟨Z1490,(R (R Z5105 u90 90) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R (R Z5770 u100 100) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z6879 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4636 u112 112),(R Z7591 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1810,(R (R Z5231 u90 90) u112 112),Z1810,Z1810⟩,⟨(R Z2750 u118 118),(R Z6070 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3591,(R Z6988 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,Z3874,Z7162,Z173⟩,⟨Z1087,Z4846,(R Z7794 u118 118),Z1087⟩,⟨Z2153,Z5390,Z2153,Z2153⟩,⟨(R u63 Z3031 63),(R Z6546 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z471,(R Z4132 u87 87),(R Z7292 u118 118),Z471⟩,⟨Z1305,(R Z4999 u76 76),Z1305,Z1305⟩,⟨(R u38 Z2363 38),(R Z5529 u90 90),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3210,(R Z6779 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z710,(R Z4320 u87 87),(R (R Z7491 u88 88) u98 98),Z710⟩,⟨Z1510,(R (R Z5153 u100 100) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z5847 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z6905 u28 28) u70 70),Z3412,Z3412⟩⟩,⟨⟨Z922,Z4704,(R (R Z7641 u28 28) u118 118),Z922⟩,⟨(R u38 Z1875 38),Z5289,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2837 127),(R Z6131 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3642,(R Z7012 u70 70),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R Z7032 u70 70) u118 118),(R u1 Z12 1)⟩,⟨Z941,(R Z4718 u112 112),(R (R Z7648 u28 28) u98 98),Z941⟩,⟨Z1917,(R Z5299 u112 112),Z1917,Z1917⟩,⟨Z2859,Z6182,Z2859,Z2859⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3881,Z7171,(R (R Z191 u76 76) u100 100)⟩,⟨Z1092,(R Z4867 u100 100),(R Z7815 u118 118),Z1092⟩,⟨(R Z2158 u44 44),Z5398,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z6562 u98 98) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z483,(R Z4152 u100 100),(R Z7311 u88 88),Z483⟩,⟨(R Z1310 u28 28),(R Z5039 u76 76),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u38 Z2368 38),(R (R Z5549 u90 90) u100 100),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3222,(R (R Z6794 u28 28) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z720,(R (R Z4354 u87 87) u112 112),(R (R Z7503 u28 28) u88 88),Z720⟩,⟨(R u32 Z1515 32),Z5170,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2622 113),(R Z5859 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3433,(R Z6913 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R Z7066 u118 118),(R u65 Z34 65)⟩,⟨Z983,Z4752,(R (R Z7683 u28 28) u118 118),Z983⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5320 u87 87),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2932 49),(R Z6302 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z261,Z3998,(R (R Z7203 u28 28) u88 88),Z261⟩,⟨Z1142,(R (R Z4911 u76 76) u100 100),Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z5417,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,(R Z6695 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),Z4204,Z7352,(R u79 Z551 79)⟩,⟨Z1377,Z5067,Z1377,Z1377⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5579 u90 90),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z6819 u28 28) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4424,(R (R Z7527 u88 88) u98 98),(R u79 Z748 79)⟩,⟨(R u32 Z1621 32),(R Z5193 u87 87),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2669,Z5994,Z2669,Z2669⟩,⟨Z3488,(R Z6943 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R Z7105 u118 118),Z88⟩,⟨Z1020,Z4786,(R Z7730 u118 118),Z1020⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R Z5339 u90 90),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨Z2977,(R Z6402 u28 28),Z2977,Z2977⟩⟩,⟨⟨Z365,Z4046,(R Z7227 u28 28),Z365⟩,⟨(R u32 Z1197 32),(R (R Z4942 u76 76) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2318,(R Z5453 u87 87),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6727 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4264,(R Z7397 u118 118),(R u15 Z634 15)⟩,⟨Z1454,Z5087,Z1454,Z1454⟩,⟨(R u113 Z2531 113),Z5651,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6844 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4560 u100 100),(R (R Z7564 u88 88) u118 118),(R u15 Z767 15)⟩,⟨Z1765,(R (R Z5212 u87 87) u100 100),Z1765,Z1765⟩,⟨(R Z2698 u100 100),(R Z6050 u70 70),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3539,(R (R Z6971 u28 28) u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z149,Z3847,(R Z7131 u98 98),Z149⟩,⟨Z1076,(R Z4810 u87 87),(R Z7758 u98 98),Z1076⟩,⟨Z2131,Z5360,Z2131,Z2131⟩,⟨Z3012,(R (R Z6487 u28 28) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z437 65),(R Z4104 u76 76),Z7259,(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z4962 u76 76) u87 87) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2352,(R (R Z5505 u87 87) u112 112),Z2352,Z2352⟩,⟨Z3192,(R Z6754 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z690,Z4303,(R Z7442 u118 118),Z690⟩,⟨Z1495,(R (R Z5111 u90 90) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2547 49),(R (R Z5784 u100 100) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z6887 u70 70) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z889,(R Z4657 u112 112),(R Z7603 u118 118),Z889⟩,⟨(R Z1815 u100 100),(R Z5243 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,(R Z6087 u70 70),Z2768,Z2768⟩,⟨Z3615,(R (R Z6995 u70 70) u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R Z7036 u70 70) u118 118),(R u65 Z21 65)⟩,⟨(R Z965 u87 87),Z4728,(R Z7652 u28 28),(R Z965 u87 87)⟩,⟨(R Z1922 u102 102),Z5306,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u40 40),Z6198,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3934 u100 100),Z7177,(R u1 Z200 1)⟩,⟨Z1096,Z4891,(R Z7849 u118 118),Z1096⟩,⟨(R u108 Z2165 108),Z5402,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3062 127),Z6570,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,(R Z4176 u112 112),(R Z7322 u98 98),Z503⟩,⟨Z1341,(R (R Z5051 u76 76) u112 112),Z1341,Z1341⟩,⟨Z2393,(R Z5564 u90 90),Z2393,Z2393⟩,⟨(R Z3227 u118 118),(R Z6798 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4368 u87 87),(R (R Z7509 u28 28) u88 88),(R u15 Z726 15)⟩,⟨Z1519,Z5175,Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R Z5870 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3445,(R (R Z6918 u70 70) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7084 u88 88),(R u1 Z38 1)⟩,⟨Z999,Z4767,(R (R Z7687 u28 28) u118 118),Z999⟩,⟨(R u104 Z2004 104),(R Z5325 u87 87),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),Z6338,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z268,Z4018,(R Z7207 u88 88),Z268⟩,⟨(R Z1155 u31 31),(R Z4919 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2219 108),(R (R Z5424 u87 87) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3108,(R Z6710 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z562 u76 76),Z4228,(R Z7359 u98 98),(R Z562 u76 76)⟩,⟨Z1390,Z5071,Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R (R Z5583 u90 90) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R Z6825 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4454 u112 112),(R Z7533 u88 88),(R u79 Z752 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5198 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2673,(R Z6022 u118 118),Z2673,Z2673⟩,⟨Z3495,(R (R Z6948 u70 70) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R Z7109 u28 28),(R u1 Z104 1)⟩,⟨Z1025,Z4794,(R Z7737 u98 98),Z1025⟩,⟨Z2107,Z5345,Z2107,Z2107⟩,⟨Z2986,Z6438,Z2986,Z2986⟩⟩,⟨⟨(R Z378 u40 40),(R Z4056 u76 76),(R (R Z7236 u28 28) u118 118),(R Z378 u40 40)⟩,⟨(R u32 Z1202 32),(R Z4947 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2329,(R (R Z5472 u87 87) u100 100),Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6731,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4276 u100 100),(R (R Z7401 u88 88) u98 98),(R u79 Z647 79)⟩,⟨(R Z1470 u31 31),(R Z5095 u87 87),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2535 113),(R Z5689 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6848,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4574 u100 100) u112 112),(R Z7574 u28 28),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,(R Z5220 u87 87),Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R (R Z6056 u28 28) u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R (R Z6976 u28 28) u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3860,(R Z7136 u98 98),Z158⟩,⟨Z1080,(R (R Z4816 u90 90) u100 100),(R (R Z7766 u98 98) u118 118),Z1080⟩,⟨Z2136,(R Z5375 u100 100),Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z6495 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4114 u76 76),Z7268,(R u65 Z447 65)⟩,⟨Z1287,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1287,Z1287⟩,⟨(R u38 Z2356 38),(R Z5514 u90 90),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3197,(R Z6762 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z695,Z4307,(R Z7449 u98 98),Z695⟩,⟨Z1500,(R Z5123 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2551 49),Z5827,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z6892 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z909,(R Z4680 u112 112),Z7627,Z909⟩,⟨Z1834,Z5255,Z1834,Z1834⟩,⟨Z2775,(R (R Z6095 u70 70) u118 118),Z2775,Z2775⟩,⟨Z3619,(R (R Z7000 u70 70) u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,Z7042,(R u65 Z25 65)⟩,⟨Z970,(R (R Z4736 u76 76) u87 87),(R (R Z7658 u28 28) u118 118),Z970⟩,⟨(R u38 Z1931 38),Z5310,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2891 104),Z6222,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3982,(R Z7186 u118 118),(R u1 Z213 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z4900 u112 112),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2172,(R Z5408 u112 112),Z2172,Z2172⟩,⟨Z3082,(R Z6595 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z510 u90 90),Z4186,(R (R Z7333 u28 28) u98 98),(R Z510 u90 90)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5055 u76 76),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5569 u90 90),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3233 63),(R (R Z6804 u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4392 u90 90),(R Z7514 u88 88),(R u15 Z732 15)⟩,⟨Z1546,Z5182,Z1546,Z1546⟩,⟨Z2645,(R Z5954 u70 70),Z2645,Z2645⟩,⟨Z3454,(R Z6929 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7091 u88 88),(R u1 Z42 1)⟩,⟨Z1006,Z4771,(R Z7694 u98 98),Z1006⟩,⟨(R u104 Z2010 104),(R (R Z5330 u90 90) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R (R Z6354 u28 28) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R Z7214 u88 88),(R u15 Z320 15)⟩,⟨Z1186,(R (R Z4923 u76 76) u90 90),Z1186,Z1186⟩,⟨Z2241,(R (R Z5428 u87 87) u90 90),Z2241,Z2241⟩,⟨Z3112,(R Z6715 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4242,Z7367,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5075,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R Z5594 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z6829 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4466,(R Z7540 u88 88),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5203,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,(R Z6031 u70 70),Z2684,Z2684⟩,⟨Z3501,(R (R Z6953 u70 70) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R (R Z7116 u28 28) u118 118),(R u65 Z118 65)⟩,⟨Z1057,Z4798,(R Z7742 u98 98),Z1057⟩,⟨Z2112,Z5349,Z2112,Z2112⟩,⟨Z2991,(R (R Z6454 u28 28) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4068 u76 76) u90 90),Z7247,(R (R Z400 u70 70) u88 88)⟩,⟨Z1238,(R Z4951 u76 76),Z1238,Z1238⟩,⟨Z2343,(R Z5491 u87 87),Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6739,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4288,Z7412,(R u79 Z658 79)⟩,⟨Z1480,(R Z5101 u87 87),Z1480,Z1480⟩,⟨(R u113 Z2539 113),(R Z5703 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3295 127),Z6860,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4588 u100 100),Z7587,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,(R (R Z5225 u90 90) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R (R Z6063 u70 70) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R (R Z6981 u28 28) u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z162,Z3866,Z7148,Z162⟩,⟨Z1084,(R Z4824 u90 90),(R Z7774 u118 118),Z1084⟩,⟨Z2144,(R Z5379 u100 100),Z2144,Z2144⟩,⟨(R u63 Z3023 63),(R Z6535 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z455,Z4126,(R Z7288 u118 118),Z455⟩,⟨Z1296,(R (R Z4978 u76 76) u90 90),Z1296,Z1296⟩,⟨Z2360,(R (R Z5522 u90 90) u100 100),Z2360,Z2360⟩,⟨Z3201,(R Z6769 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z704,(R (R Z4313 u87 87) u90 90),(R Z7486 u118 118),Z704⟩,⟨(R u32 Z1504 32),Z5135,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z5839 u112 112),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3395,(R Z6901 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R Z914 u90 90),(R Z4694 u112 112),(R (R Z7633 u28 28) u98 98),(R Z914 u90 90)⟩,⟨Z1871,(R (R Z5273 u100 100) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6118,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3637,(R (R Z7007 u70 70) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7051 u118 118),(R u65 Z29 65)⟩,⟨Z976,(R (R Z4747 u76 76) u112 112),(R Z7666 u28 28),Z976⟩,⟨(R u38 Z1941 38),(R Z5314 u87 87),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2920 49),(R Z6286 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3988,Z7191,(R u65 Z238 65)⟩,⟨Z1130,(R Z4904 u76 76),Z1130,Z1130⟩,⟨Z2181,(R Z5413 u112 112),Z2181,Z2181⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6666 u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4191,(R (R Z7341 u28 28) u118 118),(R u15 Z518 15)⟩,⟨Z1370,Z5060,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5575 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6815,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4408 u90 90) u112 112),(R Z7521 u88 88),(R u79 Z743 79)⟩,⟨(R Z1550 u96 96),(R Z5188 u112 112),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2665,Z5978,Z2665,Z2665⟩,⟨Z3462,(R (R Z6934 u28 28) u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7096,(R u65 Z63 65)⟩,⟨Z1016,Z4782,(R Z7703 u118 118),Z1016⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R Z5335 u90 90),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨Z2966,(R Z6366 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z4038,Z7218,(R u79 Z341 79)⟩,⟨(R u32 Z1191 32),(R (R Z4937 u76 76) u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z5440 u87 87),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3116 108),(R (R Z6721 u70 70) u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z618,(R Z4256 u87 87),Z7385,Z618⟩,⟨(R (R Z1445 u76 76) u96 96),Z5082,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2527 113),(R Z5639 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R Z6837 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4498 u112 112),(R (R Z7555 u88 88) u118 118),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5207,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u100 100),(R Z6039 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3524,(R (R Z6958 u70 70) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7126 u118 118),(R u65 Z129 65)⟩,⟨(R Z1071 u87 87),(R (R Z4803 u87 87) u100 100),(R Z7747 u98 98),(R Z1071 u87 87)⟩,⟨Z2121,Z5355,Z2121,Z2121⟩,⟨Z3002,(R Z6462 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4084 u76 76) u100 100),(R Z7253 u98 98),(R u1 Z414 1)⟩,⟨Z1260,(R (R Z4958 u76 76) u87 87),Z1260,Z1260⟩,⟨Z2348,(R Z5498 u87 87),Z2348,Z2348⟩,⟨Z3175,Z6748,Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4298 u112 112),(R Z7430 u28 28),Z671⟩,⟨Z1491,(R Z5107 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R Z5774 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z6881 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z864,Z4640,(R Z7593 u98 98),Z864⟩,⟨Z1811,(R Z5232 u90 90),Z1811,Z1811⟩,⟨(R u38 Z2756 38),(R Z6071 u70 70),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3593,(R Z6989 u70 70),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z179,Z3875,Z7167,Z179⟩,⟨Z1088,Z4848,Z7795,Z1088⟩,⟨Z2154,(R Z5393 u112 112),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z6547 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,(R Z4134 u90 90),Z7296,Z472⟩,⟨Z1306,(R (R (R Z5017 u76 76) u100 100) u112 112),Z1306,Z1306⟩,⟨Z2364,(R Z5530 u90 90),Z2364,Z2364⟩,⟨Z3213,(R Z6783 u98 98),Z3213,Z3213⟩⟩,⟨⟨Z713,(R Z4322 u87 87),(R (R Z7499 u88 88) u118 118),Z713⟩,⟨(R u32 Z1511 32),(R Z5154 u100 100),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2598 49),(R Z5849 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z6906 u70 70),Z3417,Z3417⟩⟩,⟨⟨Z934,(R Z4710 u112 112),(R Z7642 u28 28),Z934⟩,⟨(R u38 Z1879 38),(R Z5294 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2840 127),(R Z6163 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3644,(R Z7013 u70 70),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7033 u70 70),(R u1 Z18 1)⟩,⟨Z951,(R Z4720 u112 112),(R (R Z7649 u28 28) u98 98),Z951⟩,⟨(R Z1918 u102 102),(R Z5303 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,(R Z6186 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3885,(R Z7172 u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z1093,Z4886,(R Z7817 u118 118),Z1093⟩,⟨(R Z2159 u44 44),(R Z5399 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3056 127),(R (R Z6563 u98 98) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,Z4158,(R Z7317 u88 88),Z484⟩,⟨(R Z1311 u28 28),(R (R Z5043 u76 76) u112 112),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2380,(R (R Z5550 u90 90) u100 100),Z2380,Z2380⟩,⟨(R Z3224 u118 118),(R Z6795 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4356 u87 87) u112 112),(R (R Z7504 u28 28) u88 88),(R Z721 u70 70)⟩,⟨(R u32 Z1516 32),Z5171,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2623 113),(R Z5864 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R Z6914 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7071,Z35⟩,⟨Z986,(R Z4754 u90 90),(R Z7684 u28 28),Z986⟩,⟨Z1977,(R Z5321 u87 87),Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z6310 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4000,(R Z7204 u88 88),(R u38 Z262 38)⟩,⟨(R Z1150 u31 31),(R Z4916 u76 76),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2214 u44 44),(R (R Z5418 u87 87) u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R Z6702 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4216 u100 100),(R Z7353 u98 98),(R u79 Z555 79)⟩,⟨Z1381,Z5068,Z1381,Z1381⟩,⟨(R Z2477 u44 44),(R Z5580 u90 90),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6820 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4432 u100 100),(R (R Z7528 u88 88) u98 98),(R u79 Z749 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z5194 u90 90),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨Z2670,Z5998,Z2670,Z2670⟩,⟨Z3489,(R (R Z6944 u70 70) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,Z7106,(R u1 Z89 1)⟩,⟨(R Z1021 u88 88),Z4787,(R Z7732 u118 118),(R Z1021 u88 88)⟩,⟨Z2083,Z5340,Z2083,Z2083⟩,⟨Z2978,(R Z6410 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z370,Z4048,(R (R Z7228 u28 28) u98 98),Z370⟩,⟨Z1198,(R Z4944 u76 76),Z1198,Z1198⟩,⟨Z2319,(R (R (R Z5469 u87 87) u100 100) u112 112),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z6728 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z643,Z4266,(R Z7398 u88 88),Z643⟩,⟨Z1464,(R (R Z5088 u87 87) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R (R Z5668 u100 100) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6845 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4566 u100 100),(R (R Z7566 u88 88) u118 118),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1770,(R Z5215 u87 87),Z1770,Z1770⟩,⟨(R Z2699 u100 100),(R Z6051 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3542,(R (R (R Z6972 u28 28) u70 70) u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z150,Z3848,(R Z7133 u98 98),Z150⟩,⟨Z1077,(R Z4811 u87 87),(R Z7763 u98 98),Z1077⟩,⟨Z2133,Z5361,Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R (R Z6488 u28 28) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4108 u76 76) u112 112),Z7262,(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),(R (R Z4963 u76 76) u87 87),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2353 38),(R Z5506 u87 87),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3194,Z6755,Z3194,Z3194⟩⟩,⟨⟨Z691,Z4304,Z7443,Z691⟩,⟨Z1496,(R Z5112 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2548 49),(R (R Z5785 u100 100) u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R Z6889 u28 28) u70 70),Z3351,Z3351⟩⟩,⟨⟨Z902,(R Z4660 u112 112),Z7604,Z902⟩,⟨Z1821,Z5244,Z1821,Z1821⟩,⟨(R u38 Z2769 38),(R Z6090 u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3616,(R (R Z6997 u70 70) u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7039 u88 88),(R u65 Z22 65)⟩,⟨(R Z966 u87 87),Z4732,(R Z7654 u28 28),(R Z966 u87 87)⟩,⟨Z1923,(R Z5307 u112 112),Z1923,Z1923⟩,⟨Z2881,Z6202,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z201 1),(R Z3974 u76 76),(R Z7178 u98 98),(R u1 Z201 1)⟩,⟨Z1107,(R Z4894 u112 112),(R Z7851 u118 118),Z1107⟩,⟨(R u108 Z2166 108),(R Z5404 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3063 127),Z6578,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4178,Z7329,(R (R Z506 u76 76) u90 90)⟩,⟨Z1355,(R (R Z5052 u76 76) u112 112),Z1355,Z1355⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5565 u90 90),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R Z3228 u118 118),(R Z6800 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4372 u90 90),(R (R (R Z7510 u28 28) u88 88) u118 118),(R u15 Z727 15)⟩,⟨Z1534,Z5177,Z1534,Z1534⟩,⟨(R u113 Z2634 113),Z5872,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3446,(R (R Z6920 u28 28) u70 70),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R Z7085 u88 88) u98 98),(R u1 Z39 1)⟩,⟨Z1000,Z4768,(R Z7688 u98 98),Z1000⟩,⟨(R u104 Z2006 104),(R Z5326 u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6342 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4020,(R Z7211 u88 88),Z300⟩,⟨Z1183,(R Z4920 u76 76),Z1183,Z1183⟩,⟨(R u108 Z2223 108),(R (R Z5425 u87 87) u90 90),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),(R Z6711 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z576,Z4232,(R (R Z7360 u98 98) u118 118),Z576⟩,⟨Z1392,Z5072,Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R Z5584 u90 90),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6826 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4456 u112 112),(R Z7536 u88 88),(R u79 Z754 79)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z5200,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨Z2678,(R Z6023 u118 118),Z2678,Z2678⟩,⟨Z3496,(R (R (R Z6949 u70 70) u88 88) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7112 u28 28),(R u65 Z115 65)⟩,⟨Z1037,(R Z4795 u112 112),(R Z7738 u98 98),Z1037⟩,⟨Z2108,Z5346,Z2108,Z2108⟩,⟨Z2988,(R Z6442 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z379 u40 40),(R Z4058 u76 76),(R Z7237 u28 28),(R Z379 u40 40)⟩,⟨Z1205,(R (R Z4948 u76 76) u112 112),Z1205,Z1205⟩,⟨Z2330,(R (R Z5484 u87 87) u112 112),Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6735,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4282,(R Z7408 u88 88),(R u79 Z648 79)⟩,⟨(R Z1471 u31 31),(R (R Z5098 u87 87) u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2536 113),(R Z5694 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6853,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4576 u100 100) u112 112),(R Z7577 u28 28),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1787,(R Z5221 u87 87),Z1787,Z1787⟩,⟨(R u49 Z2719 49),(R Z6058 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R (R Z6978 u28 28) u70 70),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z7142,Z159⟩,⟨Z1081,(R Z4820 u90 90),(R Z7767 u98 98),Z1081⟩,⟨Z2141,(R Z5376 u100 100),Z2141,Z2141⟩,⟨(R Z3017 u90 90),(R Z6526 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4116 u76 76),Z7269,(R u65 Z449 65)⟩,⟨Z1293,(R (R Z4974 u76 76) u90 90),Z1293,Z1293⟩,⟨(R u38 Z2357 38),(R (R Z5517 u90 90) u112 112),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3198,Z6763,Z3198,Z3198⟩⟩,⟨⟨Z696,Z4308,(R Z7450 u98 98),Z696⟩,⟨(R u32 Z1501 32),Z5124,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2569 113),(R Z5828 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R Z6893 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R Z911 u90 90),Z4684,(R Z7628 u118 118),(R Z911 u90 90)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5256,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2806,(R Z6098 u70 70),Z2806,Z2806⟩,⟨Z3620,(R Z7003 u70 70),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R Z7043 u98 98),(R u65 Z26 65)⟩,⟨Z971,(R (R Z4737 u76 76) u90 90),(R Z7659 u28 28),Z971⟩,⟨(R u38 Z1932 38),Z5311,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u104 Z2902 104),(R Z6226 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3984,Z7187,(R u65 Z232 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z4901,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u108 Z2174 108),Z5410,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3092 u44 44),Z6598,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4188,(R Z7334 u28 28),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5057,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5570 u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6805 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4400 u90 90),(R Z7518 u88 88),(R u15 Z735 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5183 u112 112),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2647,(R Z5955 u70 70),Z2647,Z2647⟩,⟨Z3456,(R (R Z6930 u70 70) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R Z7093 u88 88) u118 118),(R u1 Z43 1)⟩,⟨Z1010,(R Z4774 u100 100),(R (R Z7695 u98 98) u118 118),Z1010⟩,⟨Z2015,(R Z5332 u90 90),Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R (R Z6355 u28 28) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R Z7215 u28 28),(R u79 Z328 79)⟩,⟨(R u32 Z1187 32),(R (R Z4927 u76 76) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2271 108),(R (R Z5429 u87 87) u90 90),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3113 108),(R (R Z6717 u70 70) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4244,Z7374,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5076,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),(R Z5611 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z6830,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4468,(R Z7542 u88 88),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5204 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,(R Z6034 u70 70),Z2686,Z2686⟩,⟨Z3505,(R (R Z6955 u70 70) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R Z7117 u28 28),(R u65 Z126 65)⟩,⟨Z1058,(R (R Z4799 u87 87) u90 90),(R Z7744 u98 98),Z1058⟩,⟨Z2113,Z5350,Z2113,Z2113⟩,⟨Z2992,(R (R Z6455 u28 28) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4072 u76 76),(R Z7248 u98 98),Z406⟩,⟨Z1248,(R (R (R Z4952 u76 76) u87 87) u90 90),Z1248,Z1248⟩,⟨Z2344,(R Z5493 u87 87),Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6745,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4290,(R Z7413 u98 98),(R u79 Z659 79)⟩,⟨Z1481,(R Z5102 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2540 113),(R Z5704 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6861 u118 118),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4630,(R Z7588 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R Z5227 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6066 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R (R Z6982 u70 70) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3868,(R Z7150 u118 118),Z164⟩,⟨Z1085,(R Z4825 u90 90),(R Z7785 u118 118),Z1085⟩,⟨Z2145,(R Z5380 u100 100),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z6538 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,Z4128,(R Z7290 u118 118),Z459⟩,⟨Z1297,(R (R Z4987 u76 76) u112 112),Z1297,Z1297⟩,⟨Z2361,(R Z5525 u90 90),Z2361,Z2361⟩,⟨Z3203,Z6776,Z3203,Z3203⟩⟩,⟨⟨Z707,(R (R Z4315 u87 87) u90 90),(R (R Z7489 u28 28) u88 88),Z707⟩,⟨Z1505,Z5137,Z1505,Z1505⟩,⟨Z2594,(R Z5843 u112 112),Z2594,Z2594⟩,⟨Z3397,(R Z6902 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R Z915 u90 90),(R Z4696 u112 112),(R Z7634 u28 28),(R Z915 u90 90)⟩,⟨(R u38 Z1873 38),(R Z5274 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),(R Z6122 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,(R Z7008 u70 70),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,Z7052,(R u65 Z30 65)⟩,⟨Z977,(R Z4748 u76 76),(R (R Z7676 u28 28) u118 118),Z977⟩,⟨(R u38 Z1942 38),(R Z5315 u87 87),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2921 49),(R Z6287 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3992 u87 87),(R Z7192 u98 98),(R u65 Z239 65)⟩,⟨Z1133,(R Z4905 u76 76),Z1133,Z1133⟩,⟨(R Z2187 u98 98),(R Z5414 u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6667 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4194 u87 87),(R Z7343 u98 98),(R u15 Z519 15)⟩,⟨Z1371,Z5061,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6816 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4412 u90 90),(R (R Z7522 u88 88) u98 98),(R u79 Z744 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5189 u112 112),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2666,(R Z5982 u28 28),Z2666,Z2666⟩,⟨Z3463,(R Z6935 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R Z7097 u98 98),(R u65 Z64 65)⟩,⟨(R Z1017 u88 88),Z4783,(R Z7710 u118 118),(R Z1017 u88 88)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R Z5336 u90 90) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨Z2968,(R Z6370 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z344 79),Z4040,Z7224,(R u79 Z344 79)⟩,⟨Z1192,(R (R Z4938 u76 76) u90 90),Z1192,Z1192⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z5447 u87 87),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3117 108),(R Z6722 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4258 u90 90),Z7387,(R u15 Z621 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5084 u112 112),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2528 113),(R Z5647 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z6838,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4500 u112 112),(R Z7556 u88 88),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5208 u87 87) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2695,(R Z6042 u70 70),Z2695,Z2695⟩,⟨Z3525,(R Z6967 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,Z7127,(R u65 Z130 65)⟩,⟨(R Z1072 u87 87),(R Z4806 u87 87),(R Z7755 u98 98),(R Z1072 u87 87)⟩,⟨Z2125,Z5356,Z2125,Z2125⟩,⟨Z3003,(R Z6470 u28 28),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R Z7254 u98 98),(R u1 Z415 1)⟩,⟨Z1273,(R (R Z4959 u76 76) u87 87),Z1273,Z1273⟩,⟨Z2349,(R (R Z5499 u87 87) u112 112),Z2349,Z2349⟩,⟨Z3177,(R Z6750 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z676,(R Z4300 u112 112),(R (R Z7432 u28 28) u118 118),Z676⟩,⟨Z1492,(R Z5108 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R Z5775 u100 100) u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z6882,Z3321,Z3321⟩⟩,⟨⟨Z885,Z4644,(R Z7594 u98 98),Z885⟩,⟨(R Z1812 u100 100),(R Z5233 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 Z2761 38),(R Z6078 u70 70),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3595,(R (R Z6990 u70 70) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3878,(R Z7168 u118 118),(R Z188 u76 76)⟩,⟨Z1089,(R (R Z4864 u100 100) u112 112),(R Z7796 u118 118),Z1089⟩,⟨Z2155,Z5394,Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R Z6555 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z475,(R Z4136 u90 90),(R (R Z7308 u28 28) u88 88),Z475⟩,⟨Z1307,(R (R Z5018 u76 76) u100 100),Z1307,Z1307⟩,⟨(R u38 Z2365 38),(R Z5531 u90 90),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3215,Z6784,Z3215,Z3215⟩⟩,⟨⟨Z716,(R Z4324 u87 87),(R Z7500 u88 88),Z716⟩,⟨(R u32 Z1512 32),(R Z5155 u100 100),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2608 49),Z5851,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3418,(R (R Z6907 u70 70) u98 98),Z3418,Z3418⟩⟩,⟨⟨Z935,(R Z4712 u112 112),(R (R Z7643 u28 28) u98 98),Z935⟩,⟨Z1911,Z5295,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6166,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,(R (R Z7014 u70 70) u118 118),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37005 ok37005)
