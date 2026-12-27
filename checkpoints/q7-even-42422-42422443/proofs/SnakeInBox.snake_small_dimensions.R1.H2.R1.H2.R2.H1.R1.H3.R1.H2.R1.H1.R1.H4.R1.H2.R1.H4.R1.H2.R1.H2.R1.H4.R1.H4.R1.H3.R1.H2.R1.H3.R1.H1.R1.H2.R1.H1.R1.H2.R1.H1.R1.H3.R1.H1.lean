import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100067235512366) (lf 90117) (lf 90117)) (node (lf 16040452263) (lf 1004418177570586674) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 9002857875967457067046) (lf 63228026216531) (lf 63228026216531)) (lf 113643749955258445950943320)) (node (node (lf 13892722831) (lf 102266661453876) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 1044953873624399960) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 9002983986652628320312) (lf 138003542139035) (lf 138003542139035)) (lf 1958079)) (node (node (lf 828750302433935496) (lf 131956025983066) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570860061) (lf 846751503984590856) (lf 68723570860061) (lf 68723570860061)) (lf 1925351) (lf 3547567)) (node (node (lf 6509830173) (lf 118760074313740) (lf 6509830173) (lf 6509830173)) (node (lf 129206509478091) (lf 7231871355800711905300) (lf 129206509478091) (lf 129206509478091)) (lf 16175194343) (lf 7084252365015470014480))) (node (node (node (lf 4630618117) (lf 102266795671606) (lf 4630618117) (lf 4630618117)) (node (lf 32439150206995) (lf 1044957721445335096) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852417093) (lf 7969822195638356869162) (lf 7852417093) (lf 7852417093)) (lf 1121531563521933528)) (node (node (lf 82814444134824463330082835) (lf 105565330604086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 846751500762972168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 8560235109484052758588) (lf 6510321741) (lf 6510321741)) (lf 3252619)) (node (node (lf 14698111123) (lf 8855446073854818779212) (lf 14698111123) (lf 14698111123)) (node (lf 864795044787683484) (lf 828743699054886924) (lf 864795044787683484) (lf 864795044787683484)) (lf 134155989721284) (lf 3375445)) (node (node (lf 1368103) (lf 882810540257738772) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 7305739396888977145876) (lf 5167996941) (lf 5167996941)) (lf 7718199347) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 123158187999296) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376486105234) (lf 1004413780731969604) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 103367511432038939215151174) (lf 9002857882564526833714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16846119099)) (node (node (lf 99516339626131) (lf 9150566947541339553850) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 6789149491433807593480) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218653) (lf 8560235113882099269700) (lf 139103322218653) (lf 139103322218653)) (lf 3490077)) (node (node (lf 103914386186389) (lf 860288693024784392) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 1044936275599491084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1908841) (lf 3490145)) (node (node (lf 126456052375686) (lf 1004403883113906214) (lf 126456052375686) (lf 126456052375686)) (node (lf 59929625468941) (lf 7748515297854340235284) (lf 59929625468941) (lf 59929625468941)) (lf 112434676557187077582389300) (lf 105563585773596))) (node (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447603) (lf 1099000917913403462) (lf 103916265447603) (lf 103916265447603)) (node (lf 8120901719) (lf 9002857885863061717048) (lf 8120901719) (lf 8120901719)) (lf 139104664395965)) (node (node (lf 10134659209) (lf 119860458373196) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393243) (lf 7231952413996934955016) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 9003056058540317540434) (lf 1843297) (lf 1843297)) (lf 3227955)) (node (node (lf 1319063) (lf 122605478772748) (lf 1319063) (lf 1319063)) (node (lf 125358017388676) (lf 990902974870536204) (lf 125358017388676) (lf 125358017388676)) (lf 16040943787) (lf 3424633)) (node (node (lf 129205167055019) (lf 1099000915765919782) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1044916484659019796) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147447) (lf 8265006121918684200988)))) (node (node (node (node (lf 1106053) (lf 112161863598126) (lf 1106053) (lf 1106053)) (node (lf 12953444497) (lf 1044957721042681906) (lf 12953444497) (lf 12953444497)) (node (lf 133055538446547) (lf 9002893904764476096550) (lf 133055538446547) (lf 133055538446547)) (lf 113643749955258445145505848)) (node (node (lf 13892706439) (lf 112162266251316) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 1098997069152944216) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1098979471933669432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067553)) (node (node (lf 972878685320429704) (lf 136354475212896) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723570810909) (lf 9002920909869565952008) (lf 68723570810909) (lf 68723570810909)) (lf 1876069) (lf 3293509)) (node (node (lf 1319069) (lf 127558314950668) (lf 1319069) (lf 1319069)) (node (lf 129206375243915) (lf 6789167512429386874900) (lf 129206375243915) (lf 129206375243915)) (lf 16040943791) (lf 1179664))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (node (lf 11289668611578937106450) (lf 882810542942093372) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 7852499033) (lf 8560136020396645777450) (lf 7852499033) (lf 7852499033)) (lf 1121530463204868280)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1098953083653816328) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 9002983988851651575868) (lf 68725987057693) (lf 68725987057693)) (lf 3326217)) (node (node (lf 8043618171440365453450) (lf 8265105228598277226574) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429913244) (lf 1098959680723648524) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 7986798663) (lf 3408215)) (node (node (lf 3691307015) (lf 1004418175557320724) (lf 3691307015) (lf 3691307015)) (node (lf 59929625469003) (lf 8117396136133673811988) (lf 59929625469003) (lf 59929625469003)) (lf 16443662515) (lf 8265060158517142978576))) (node (node (node (lf 13356032135) (lf 1687630) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 1004421477313478724) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415315) (lf 9002983983354093436978) (lf 135804250415315) (lf 135804250415315)) (lf 68727732019261)) (node (node (lf 99516339626117) (lf 119859653066816) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 7969741112153366380552) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520860) (lf 9002983993249698086980) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260709)) (node (node (lf 121506840682645) (lf 882810539452432392) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 909830483788398604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136905372803301) (lf 3260771)) (node (node (lf 860199) (lf 909832139229970470) (lf 860199) (lf 860199)) (node (lf 13758972100) (lf 9002893894868871446548) (lf 13758972100) (lf 13758972100)) (lf 139104933028069) (lf 123155772080156))) (node (node (node (lf 13624500363) (lf 123159932829786) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 1004423676739420234) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711885015) (lf 8117450199120411656248) (lf 16711885015) (lf 16711885015)) (lf 139104597278908)) (node (node (lf 14563860617) (lf 117661569302606) (lf 14563860617) (lf 14563860617)) (node (lf 138001260044443) (lf 7969822176946659196936) (lf 138001260044443) (lf 138001260044443)) (node (lf 1013431976714764448) (lf 1044956067077619804) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359031)) (node (node (lf 1269911) (lf 105015306240012) (lf 1269911) (lf 1269911)) (node (lf 1468229559387742214) (lf 1098993765584617484) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1126030764498567338) (lf 3187075)) (node (node (lf 128655344124075) (lf 972882534281707562) (lf 128655344124075) (lf 128655344124075)) (node (lf 5302231057) (lf 9002776811174164250662) (lf 5302231057) (lf 5302231057)) (lf 16712130791) (lf 119857237147676)))) (node (node (node (node (lf 1204359) (lf 102266661453876) (lf 1204359) (lf 1204359)) (node (lf 12886327440) (lf 1004410481391730744) (lf 12886327440) (lf 12886327440)) (node (lf 1089990970954113170) (lf 9002956955159259398182) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 136905775554745)) (node (node (lf 1140957193) (lf 123157382692916) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1099000919389798492) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 8117450201319434911804) (lf 6510321755) (lf 6510321755)) (lf 8658034753)) (node (node (lf 6107144219) (lf 138555109113976) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 9002956938666584981512) (lf 139101174472891) (lf 139101174472891)) (lf 7852630117) (lf 3293511)) (node (node (lf 1319057) (lf 134155384815628) (lf 1319057) (lf 1319057)) (node (lf 981897982156300426) (lf 6789203541226405904404) (lf 981897982156300426) (lf 981897982156300426)) (lf 8855513644349823500462) (lf 102264245534736))) (node (node (node (lf 1105927) (lf 112162668904506) (lf 1105927) (lf 1105927)) (node (lf 100617462112403) (lf 972882535489667132) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852466197) (lf 6936804531906789441586) (lf 7852466197) (lf 7852466197)) (lf 16980599027)) (node (node (lf 14161240211) (lf 112162668904506) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 6789068426640514777096) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977997) (lf 1044938474891575356) (lf 123709890977997) (lf 123709890977997)) (lf 3260685)) (node (node (lf 51129237020685) (lf 8855446079352376918102) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 91266713174028) (lf 516155) (lf 516155)) (lf 15638257863) (lf 3391835)) (node (node (lf 56628540137479) (lf 1044957719029415956) (lf 56628540137479) (lf 56628540137479)) (node (lf 7315497029) (lf 7231970434992514236436) (lf 7315497029) (lf 7315497029)) (lf 16846315699) (lf 8265069165716397735952))) (node (node (node (lf 9731907719) (lf 1966192) (lf 9731907719) (lf 9731907719)) (node (lf 7852171315) (lf 122608700719172) (lf 7852171315) (lf 7852171315)) (node (lf 135804116066455) (lf 7231970454783723536440) (lf 135804116066455) (lf 135804116066455)) (lf 68727329366077)) (node (node (lf 1237139) (lf 138551351017536) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 6789167505832317108232) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 9003056050843736145988) (lf 794719) (lf 794719)) (lf 3162411)) (node (node (lf 990879889489084564) (lf 1004418174752014344) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 869299194305118368) (lf 103361341259788) (lf 869299194305118368) (lf 869299194305118368)) (lf 136355080093924) (lf 3178861)) (node (node (lf 860217) (lf 972882534013272102) (lf 860217) (lf 860217)) (node (lf 1695823) (lf 8117513229723985657876) (lf 1695823) (lf 1695823)) (lf 1135043461982863588) (lf 6641611578635998052380))) (node (node (node (lf 9887797105876965343236) (lf 131956428636256) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702591025301) (lf 972892981051457618) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 7969885253729721565240) (lf 51133398278219) (lf 51133398278219)) (lf 2056439)) (node (node (lf 14563942549) (lf 136353267253326) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150619963546) (lf 9002839845076273135624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 942181) (lf 3391803)) (node (node (lf 1237135) (lf 105015977410572) (lf 1237135) (lf 1237135)) (node (lf 126457663250566) (lf 1044956066809085964) (lf 126457663250566) (lf 126457663250566)) (lf 13429788193594314408012) (lf 3416479)) (node (node (lf 1433647) (lf 1098983323848310826) (lf 1433647) (lf 1433647)) (node (lf 7584096333) (lf 7231952430489609371686) (lf 7584096333) (lf 7584096333)) (lf 16577880247) (lf 138548935098396)))) (node (node (node (node (lf 73733) (lf 117659824472116) (lf 73733) (lf 73733)) (node (lf 131954281660560) (lf 972882535221231672) (lf 131954281660560) (lf 131954281660560)) (node (lf 5973368853) (lf 1044926380263669798) (lf 5973368853) (lf 5973368853)) (lf 136905641238745)) (node (node (lf 1204243) (lf 9298077846437966217268) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 134155384815724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 8560181066288524214332) (lf 6241869901) (lf 6241869901)) (lf 3187075)) (node (node (lf 10537361547) (lf 8265105227498765598796) (lf 10537361547) (lf 10537361547)) (node (lf 106115557138589) (lf 9003001974662858768392) (lf 106115557138589) (lf 106115557138589)) (lf 827461) (lf 3293515)) (node (node (lf 15100813457) (lf 1004396185324437524) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 8560090972305744085012) (lf 1679437) (lf 1679437)) (lf 16175186152) (lf 113259361976336))) (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (node (lf 133603213598867) (lf 1044957721713770556) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852302357) (lf 9002839868166017318962) (lf 7852302357) (lf 7852302357)) (lf 16846315739)) (node (node (lf 3557007381) (lf 123157785346106) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719541) (lf 8559955857719852957704) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733389981) (lf 8560199085085080240196) (lf 121510733389981) (lf 121510733389981)) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 1004384089891045384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 846777889042399244) (lf 1564859) (lf 1564859)) (lf 16577781959) (lf 3318163)) (node (node (lf 127005875298439) (lf 1099000914557960212) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315496973) (lf 7969840197942238478356) (lf 7315496973) (lf 7315496973)) (lf 8389599349) (lf 9298140877041540218896))) (node (node (node (lf 2885787659) (lf 119860458373196) (lf 2885787659) (lf 2885787659)) (node (lf 4094074901) (lf 1004421477447696454) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061472918) (lf 7969840217733447778360) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852675792889672121417788)) (node (node (lf 12282159251) (lf 9150593972437638709312) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 6789203534629336137736) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 8117540285406610391122) (lf 1843423) (lf 1843423)) (lf 3359023)) (node (node (lf 270363) (lf 1044957718224109576) (lf 270363) (lf 270363)) (node (lf 15302492357) (lf 1044942872669356044) (lf 15302492357) (lf 15302492357)) (lf 7315742795) (lf 3285391)) (node (node (lf 1342130966965370923) (lf 1044940128051331110) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 131405532717199) (lf 8117540251321749930004) (lf 131405532717199) (lf 131405532717199)) (lf 1135041812513980596) (lf 102265050841116))) (node (node (node (lf 5301985295) (lf 7084387489496965791790) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296319124) (lf 122609640243282) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139091) (lf 9002956965054864048184) (lf 138003542139091) (lf 138003542139091)) (lf 2023663)) (node (node (lf 12416458889) (lf 131955757547606) (lf 12416458889) (lf 12416458889)) (node (lf 35738222026781) (lf 7748479262460251439112) (lf 35738222026781) (lf 35738222026781)) (lf 1594336947366314084) (lf 3408193)) (node (node (lf 1826959) (lf 122608834625548) (lf 1826959) (lf 1826959)) (node (lf 50033081294923) (lf 1099005860212703244) (lf 50033081294923) (lf 50033081294923)) (lf 7584210991) (lf 3359103)) (node (node (lf 11745452199) (lf 882810542271004722) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052682756112) (lf 828753598149492774) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 9150697582724241866934) (lf 9150512887853136592924))))) (node (node (node (node (node (lf 90119) (lf 102266258800686) (lf 90119) (lf 90119)) (node (lf 131403384971407) (lf 972882534818578482) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 7748515307749944885286) (lf 50033618214931) (lf 50033618214931)) (lf 113643749955258445950943288)) (node (node (lf 11745222795) (lf 7527109350565335220276) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 1044957723592818776) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407855819) (lf 8560280143281303289912) (lf 138003407855819) (lf 138003407855819)) (lf 1827007)) (node (node (lf 972865490509791368) (lf 136354072559706) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738221977629) (lf 9002857859474782650376) (lf 35738221977629) (lf 35738221977629)) (lf 1990887) (lf 3178821)) (node (node (lf 4362346513) (lf 122610042732556) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 7748380189865518874644) (lf 113813212455051) (lf 113813212455051)) (lf 16175194319) (lf 85771570872336))) (node (node (node (lf 172037) (lf 105565330604086) (lf 172037) (lf 172037)) (node (lf 63225878454323) (lf 105015709368376) (lf 63225878454323) (lf 63225878454323)) (node (lf 5570600981) (lf 8560118005998136262698) (lf 5570600981) (lf 5570600981)) (lf 1121531563521933496)) (node (node (lf 10134659219) (lf 9150449851752004452406) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 882780298318807048) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 9002956967253887303740) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 12550627467) (lf 9150593979034708475980) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730676) (lf 846758097832804364) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1892455) (lf 3424597)) (node (node (lf 3691372583) (lf 1004410478975811604) (lf 3691372583) (lf 3691372583)) (node (lf 51132458688581) (lf 7453313349478921994260) (lf 51132458688581) (lf 51132458688581)) (lf 16577896691) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322962) (lf 945863686705791044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103366625961301253300994070) (lf 7969876243231931924530) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9298289549712696230074)) (node (node (lf 10537312389) (lf 112163071557696) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 6936723444023752441864) (lf 16711622839) (lf 16711622839)) (node (lf 139103053652125) (lf 9002956971651933814852) (lf 139103053652125) (lf 139103053652125)) (lf 3522845)) (node (node (lf 121506572230805) (lf 1004403881100640264) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 101162317971468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121098345) (lf 3514795)) (node (node (lf 1035927981531652230) (lf 860290894061338662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849541) (lf 7969876226739257507860) (lf 121509793849541) (lf 121509793849541)) (lf 139104933028083) (lf 1277980))) (node (node (node (lf 13624270987) (lf 123159664394326) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 1004418179181199434) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 7453367412465659838520) (lf 66526963769431) (lf 66526963769431)) (lf 139105000128732)) (node (node (lf 12416376981) (lf 123158993305676) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 7305739390291907379208) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321697) (lf 1098993765584830546) (lf 6510321697) (lf 6510321697)) (lf 3277107)) (node (node (lf 1319055) (lf 105014500835340) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1044946171204288524) (lf 1630279) (lf 1630279)) (lf 16846250187) (lf 3449251)) (node (node (lf 129204361715851) (lf 1004403883382341674) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 9003056024455457079316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986798647) (lf 112160655638556)))) (node (node (node (node (lf 1138821) (lf 123156980039726) (lf 1138821) (lf 1138821)) (node (lf 16174817455) (lf 1099000916571226162) (lf 16174817455) (lf 16174817455)) (node (lf 119861130453138) (lf 7969885243834116915238) (lf 119861130453138) (lf 119861130453138)) (lf 113643749955257345633878072)) (node (node (lf 13892968591) (lf 113261777895476) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 1099000919121363032) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 7453367414664683094076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067521)) (node (node (lf 972878685320413320) (lf 138553498501216) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11658900736126696718364) (lf 7969939270536971042824) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 7315726437) (lf 3342661)) (node (node (lf 10805813393) (lf 12818677772) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 6936741465019331723284) (lf 129207314800843) (lf 129207314800843)) (lf 16040911055) (lf 112159850332176))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (node (lf 11289920813158069854226) (lf 1004410481660166204) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 6241853461) (lf 7969876238833885413418) (lf 6241853461) (lf 6241853461)) (lf 8389615707)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 6124985639985762959368) (lf 4362543159) (lf 4362543159)) (node (lf 6241755165) (lf 8560280145480326545468) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 1286173) (lf 9298140911126400680014) (lf 1286173) (lf 1286173)) (node (lf 1135012671898681500) (lf 828753594659684364) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 6912794663) (lf 3424599)) (node (node (lf 30239724199943) (lf 972882532805312532) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688525) (lf 8560117993903508357140) (lf 51132458688525) (lf 51132458688525)) (lf 16577880275) (lf 8855355968876922372112))) (node (node (node (lf 7305658333200028598407) (lf 1753174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094074931) (lf 1004423676336767044) (lf 4094074931) (lf 4094074931)) (node (lf 135804250415303) (lf 9003001997752602951730) (lf 135804250415303) (lf 135804250415303)) (lf 70926889558125)) (node (node (lf 810733704834072708) (lf 123158187999296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711688377) (lf 8560036922513145774088) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763637916) (lf 990899677409542212) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3309861)) (node (node (lf 121508719763613) (lf 1004410478170505224) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559225) (lf 972880879511109644) (lf 12953559225) (lf 12953559225)) (lf 1117024664621465828) (lf 3309923)) (node (node (lf 7046897703) (lf 1004413778718703654) (lf 7046897703) (lf 7046897703)) (node (lf 14765629642) (lf 9002902902068126203924) (lf 14765629642) (lf 14765629642)) (lf 139104933028021) (lf 131951865233436))) (node (node (node (lf 909820593553129611) (lf 131956025983066) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702322573461) (lf 1044957722653294666) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950553) (lf 8560172056890246201400) (lf 16711950553) (lf 16711950553)) (lf 1056887)) (node (node (lf 14564139159) (lf 119860592590926) (lf 14564139159) (lf 14564139159)) (node (lf 7010609527555859234970) (lf 8117396129536604045320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709958095008) (lf 1099005860212736104) (lf 123709958095008) (lf 123709958095008)) (lf 3424567)) (node (node (lf 1269903) (lf 122607492284428) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 990910671452045324) (lf 118211393151111) (lf 118211393151111)) (lf 68727060930637) (lf 3219847)) (node (node (lf 128654538793098) (lf 1004423674591936554) (lf 128654538793098) (lf 128654538793098)) (node (lf 7584096335) (lf 6789203551122010554406) (lf 7584096335) (lf 7584096335)) (lf 16712130775) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 105565196386356) (lf 1204363) (lf 1204363)) (node (lf 16107700398) (lf 1004411580903374904) (lf 16107700398) (lf 16107700398)) (node (lf 6241853523) (lf 8560262118987189125158) (lf 6241853523) (lf 6241853523)) (lf 136905775456473)) (node (node (lf 9731956873) (lf 131953475846196) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 127558314983528) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 8560172059089269456956) (lf 53332555817037) (lf 53332555817037)) (lf 8657969217)) (node (node (lf 3959644179) (lf 8265069198701746569292) (lf 3959644179) (lf 3959644179)) (node (lf 103916399665309) (lf 8560262102494514708488) (lf 103916399665309) (lf 103916399665309)) (lf 7315693637) (lf 3162443)) (node (node (lf 1581217) (lf 860278798225293332) (lf 1581217) (lf 1581217)) (node (lf 1053955576194228362) (lf 6936777493816350752788) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1974385) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 119859250413626) (lf 2617319431) (lf 2617319431)) (node (lf 133602945179827) (lf 1004421476776607804) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852499013) (lf 7969822200036403380274) (lf 7852499013) (lf 7852499013)) (lf 16980599019)) (node (node (lf 14161436819) (lf 113262180548666) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 6936642379230459625480) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 9003056046445689634876) (lf 139103322218715) (lf 139103322218715)) (lf 3293453)) (node (node (lf 51131384569877) (lf 105014501302310) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 1098969576328445964) (lf 516151) (lf 516151)) (lf 15638257831) (lf 3440987)) (node (node (lf 100617059360903) (lf 105013293449236) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167947789) (lf 7305757411287486660628) (lf 5167947789) (lf 5167947789)) (lf 16309182643) (lf 8855364976076177129488))) (node (node (node (lf 9731907717) (lf 2031736) (lf 9731907717) (lf 9731907717)) (node (lf 4094107701) (lf 1098986074036666436) (lf 4094107701) (lf 4094107701)) (node (lf 9076798002144061571270) (lf 7305757431078695960632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68726792364093)) (node (node (lf 1237127) (lf 9150503900445091135552) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 6936741458422261956616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1098986069003436100) (lf 778331) (lf 778331)) (lf 3244331)) (node (node (lf 990895282853224602) (lf 1004421473286946824) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613893) (lf 909834881834975244) (lf 1613893) (lf 1613893)) (lf 136355549880550) (lf 3244397)) (node (node (lf 860169) (lf 1004421475300212774) (lf 860169) (lf 860169)) (node (lf 5302214727) (lf 8560235087493820203028) (lf 5302214727) (lf 5302214727)) (lf 9298276040563618513076) (lf 6715425576528734748700))) (node (node (node (lf 9887797112474236461066) (lf 136354475212896) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 134702859460757) (lf 1004421478253002834) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608357357961242) (lf 7969903268128231079992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056431)) (node (node (lf 12416360585) (lf 138552290541646) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 7231970428395444469768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 876647) (lf 3277117)) (node (node (lf 1564823) (lf 122608163454988) (lf 1564823) (lf 1564823)) (node (lf 126458200121478) (lf 120953527566348) (lf 126458200121478) (lf 126458200121478)) (lf 13429788191944845590604) (lf 3441021)) (node (node (lf 11142328850567594852390) (lf 1099000916034355242) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510190609) (lf 7969822193439333613606) (lf 6510190609) (lf 6510190609)) (lf 16577781975) (lf 8043699236229295472668)))) (node (node (node (node (lf 4630585349) (lf 119858847760436) (lf 4630585349) (lf 4630585349)) (node (lf 16107700368) (lf 1004421476508172344) (lf 16107700368) (lf 16107700368)) (node (lf 6241804357) (lf 9003056034351061729318) (lf 6241804357) (lf 6241804357)) (lf 136905641238713)) (node (node (lf 3422724115) (lf 9298140896832749518900) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 666607512983797768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 8560199080687033729084) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 12550643867) (lf 8855401037858544992332) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472885) (lf 1044909887589253128) (lf 139101174472885) (lf 139101174472885)) (lf 16443580645) (lf 3211601)) (node (node (lf 15101075617) (lf 1004400583371014164) (lf 15101075617) (lf 15101075617)) (node (lf 5167996997) (lf 9002812830075578630164) (lf 5167996997) (lf 5167996997)) (lf 1990771) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 1572928) (lf 10134560903) (lf 10134560903)) (node (lf 837769598330101906) (lf 1099000917242314812) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12544308438262711205908) (lf 7969840214434912895026) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 16846315707)) (node (node (lf 10182836931262867980292) (lf 136351925076026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 666607518889443336) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 909834884116725828) (lf 139103053766813) (lf 139103053766813)) (lf 3293461)) (node (node (lf 85837127663781805736280076) (lf 860278797419986952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 882806686598234124) (lf 1564855) (lf 1564855)) (lf 16577781927) (lf 3375457)) (node (node (lf 100067236438150) (lf 860280998456541222) (lf 100067236438150) (lf 100067236438150)) (node (lf 59929625468997) (lf 8560136008302017871892) (lf 59929625468997) (lf 59929625468997)) (lf 68727597867061) (lf 8855446040869469945872))) (node (node (node (lf 5033271307) (lf 123158993305676) (lf 5033271307) (lf 5033271307)) (node (lf 7852236853) (lf 1004423676470984774) (lf 7852236853) (lf 7852236853)) (node (lf 9076798001593970114710) (lf 8117414170323392626744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067245789)) (node (node (lf 12282159239) (lf 9298276011418640646208) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 6936777487219280986120) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 9002984000946279481426) (lf 1827035) (lf 1827035)) (lf 3408175)) (node (node (lf 270359) (lf 122604674187272) (lf 270359) (lf 270359)) (node (lf 13691822212) (lf 107759387836428) (lf 13691822212) (lf 13691822212)) (lf 7315742763) (lf 3277173)) (node (node (lf 1342130966160039946) (lf 1044957720237375526) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1071978770998051014) (lf 8560262109091584475156) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135043461982748852) (lf 9150422815860589019164))) (node (node (node (lf 9731956875) (lf 6863008549512073887796) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574676) (lf 1099000918718709842) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510733439131) (lf 8117540271112959230008) (lf 121510733439131) (lf 121510733439131)) (lf 2023647)) (node (node (lf 14563942537) (lf 136353804124246) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311931) (lf 7969840191345168711688) (lf 68723839311931) (lf 68723839311931)) (lf 1892581) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 111063492804620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094859710474) (lf 134148204101644) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7449927727) (lf 3383707)) (node (node (lf 11745452175) (lf 1004410480989077554) (lf 11745452175) (lf 11745452175)) (node (lf 1513271053890715664) (lf 9002839861568947552294) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 2039929) (lf 8265123215508996046876))))) (node (node (node (node (node (lf 155659) (lf 105564793733166) (lf 155659) (lf 155659)) (node (lf 131403384938639) (lf 1004421476105519154) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 8560172046994641551398) (lf 63227757748243) (lf 63227757748243)) (lf 113643749955258445950812216)) (node (node (lf 13892706443) (lf 105565196386356) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 118760074477656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 9003002001051137835064) (lf 138003407855771) (lf 138003407855771)) (lf 1126035162746568894)) (node (node (lf 972878685320429716) (lf 138553095848026) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723839311925) (lf 7748515291257270468616) (lf 68723839311925) (lf 68723839311925)) (lf 1990891) (lf 3195205)) (node (node (lf 6509830161) (lf 120959097602060) (lf 6509830161) (lf 6509830161)) (node (lf 129207314784459) (lf 8560036929110215540756) (lf 129207314784459) (lf 129207314784459)) (lf 16175194287) (lf 8043483056850111528976))) (node (node (node (lf 4630683653) (lf 1490998) (lf 4630683653) (lf 4630683653)) (node (lf 32439284424723) (lf 122607895412792) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852417045) (lf 9002839863767970807850) (lf 7852417045) (lf 7852417045)) (lf 1121531563521802424)) (node (node (lf 10403094675) (lf 9298023804341949300790) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 945830694041518088) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 8117540273311982485564) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 14698111115) (lf 9298239989218691383372) (lf 14698111115) (lf 14698111115)) (node (lf 9298023808194401697948) (lf 972858889278226444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7047274567) (lf 3539285)) (node (node (lf 3154436103) (lf 1004411578487455764) (lf 3154436103) (lf 3154436103)) (node (lf 59928551710789) (lf 7748461254658811691028) (lf 59928551710789) (lf 59928551710789)) (lf 16846332147) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 1004418178778546244) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 9002893911361545863218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072701)) (node (node (lf 12147990677) (lf 113262583201856) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 7231871349203642138632) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520908) (lf 8117540277710028996676) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3178789)) (node (node (lf 121508719730843) (lf 860290892048072712) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 1098979471933243404) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13282196226605860044900) (lf 3539297)) (node (node (lf 466983) (lf 882810541465698342) (lf 466983) (lf 466983)) (node (lf 120960038027460) (lf 8117450179329202356244) (lf 120960038027460) (lf 120960038027460)) (lf 136905641320629) (lf 112160655638556))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025331) (lf 972888583004946506) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120967257) (lf 7748515317645549535288) (lf 8120967257) (lf 8120967257)) (lf 139105000128700)) (node (node (lf 14563860629) (lf 131955086458956) (lf 14563860629) (lf 14563860629)) (node (lf 138001260109995) (lf 7453313342881852227592) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 990910672525819992) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309875)) (node (node (lf 1564833) (lf 122606686879756) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 111057922768908) (lf 56630687883271) (lf 56630687883271)) (lf 16846250155) (lf 3506553)) (node (node (lf 129205167022219) (lf 882810541734133802) (lf 129205167022219) (lf 129205167022219)) (node (lf 6510207053) (lf 1098959680724369428) (lf 6510207053) (lf 6510207053)) (lf 7986667575) (lf 113260167282716)))) (node (node (node (node (lf 1204357) (lf 136351119769646) (lf 1204357) (lf 1204357)) (node (lf 16174669969) (lf 1004406083345154104) (lf 16174669969) (lf 16174669969)) (node (lf 133055269986450) (lf 8560199068592405823526) (lf 133055269986450) (lf 133055269986450)) (lf 136905775554793)) (node (node (lf 7600842263877932630150) (lf 117659824472116) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1044957723861254236) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 7748515319844572790844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034801)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 8560235080896750436360) (lf 106115557187765) (lf 106115557187765)) (lf 7047258181) (lf 3162439)) (node (node (lf 12953329821) (lf 14966161420) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 8560054943508725055508) (lf 120410416439435) (lf 120410416439435)) (lf 16040911023) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 105565599039546) (lf 13221666949) (lf 13221666949)) (node (lf 11289920815357093109778) (lf 1004413780195098684) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 7852466245) (lf 8560235099588448108586) (lf 7852466245) (lf 7852466245)) (lf 8389615675)) (node (node (lf 14161207443) (lf 105565599039546) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 6272559592575707807752) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 990895279363031100) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 18143888187405) (lf 8855446074954330406990) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 882796790993436684) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 3490135)) (node (node (lf 56628540203047) (lf 1004421474092253204) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 828743702544842772) (lf 59928551710733) (lf 59928551710733)) (lf 16577880243) (lf 9150503874056812068880))) (node (node (node (lf 1122313) (lf 1785946) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 1044957722250641476) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 9003056040948131495986) (lf 119311441649815) (lf 119311441649815)) (lf 70926889492541)) (node (node (lf 5838659603) (lf 131954281152576) (lf 5838659603) (lf 5838659603)) (node (lf 1116998273120780468) (lf 747672312182259720) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1135030266232406172) (lf 9003002007648207601732) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3326245)) (node (node (lf 121508719730837) (lf 1004411577682149384) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559201) (lf 990895278289027084) (lf 12953559201) (lf 12953559201)) (lf 1117024664621465828) (lf 3342691)) (node (node (lf 7046750217) (lf 945860936248999974) (lf 7046750217) (lf 7046750217)) (node (lf 120960038027460) (lf 9002920916466635718676) (lf 120960038027460) (lf 120960038027460)) (lf 136905641205941) (lf 136349911810076))) (node (node (node (lf 42333143965709) (lf 136354072559706) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916265447573) (lf 122609103372362) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354476007638) (lf 882806689282687032) (lf 136354476007638) (lf 136354476007638)) (lf 1007735)) (node (node (lf 10805747849) (lf 123159127523406) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029098) (lf 8560117987306438590472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 123709958062240) (lf 3506487)) (node (node (lf 1564827) (lf 105015708942348) (lf 1564827) (lf 1564827)) (node (lf 126458200178887) (lf 118754504278028) (lf 126458200178887) (lf 126458200178887)) (lf 13429788193594314408036) (lf 3375485)) (node (node (lf 128655344099466) (lf 1044957720505810986) (lf 128655344099466) (lf 128655344099466)) (node (lf 6510206993) (lf 9002812839971183280166) (lf 6510206993) (lf 6510206993)) (lf 16712130743) (lf 131951865233436)))) (node (node (node (node (lf 80273610948740) (lf 1474612) (lf 80273610948740) (lf 80273610948740)) (node (lf 16107552912) (lf 1004413779926663224) (lf 16107552912) (lf 16107552912)) (node (lf 5973368901) (lf 8560280133385698639910) (lf 5973368901) (lf 5973368901)) (lf 136905775456441)) (node (node (lf 10805715081) (lf 136351522422836) (lf 10805715081) (lf 10805715081)) (node (lf 135801968418983) (lf 1099005867393450088) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 882808888305942588) (lf 68725987057755) (lf 68725987057755)) (lf 8657838145)) (node (node (lf 6107389979) (lf 8855365009061525962828) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 9002983960264349253640) (lf 139100906021045) (lf 139100906021045)) (lf 893029) (lf 3195211)) (node (node (lf 1843361) (lf 1004393986301149204) (lf 1843361) (lf 1843361)) (node (lf 1053962173263995018) (lf 7231925398996240449556) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 7584194665) (lf 8265006115321614434320))) (node (node (node (lf 4764803079) (lf 123157785346106) (lf 4764803079) (lf 4764803079)) (node (lf 102816619585683) (lf 1004423675799896124) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241689621) (lf 8560118010396182773810) (lf 6241689621) (lf 6241689621)) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 7231790284410349322248) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 7969903274725300846660) (lf 123709890977949) (lf 123709890977949)) (lf 3326221)) (node (node (lf 51131384569869) (lf 122610311200831) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 972875381952888844) (lf 516143) (lf 516143)) (lf 16040911047) (lf 3490139)) (node (node (lf 127005875364007) (lf 122605479493652) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628109) (lf 7453331363877431509012) (lf 7315628109) (lf 7315628109)) (lf 9224480056519836713138) (lf 9150512881256066826256))) (node (node (node (lf 79174032212100) (lf 2064508) (lf 79174032212100) (lf 79174032212100)) (node (lf 3825639445) (lf 1099000917779185732) (lf 3825639445) (lf 3825639445)) (node (lf 8191327264458147414166) (lf 7453331383668640809016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672658419804)) (node (node (lf 1499287) (lf 9298077853035035983936) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550600218) (lf 7748398197666958622728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 972888577434910794) (lf 778327) (lf 778327)) (lf 3309867)) (node (node (lf 990895282651873428) (lf 1004423672310235144) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1459221259950268420) (lf 972885277557686284) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 136355549880548) (lf 3309933)) (node (node (lf 7046897673) (lf 990896932522786854) (lf 7046897673) (lf 7046897673)) (node (lf 131405532717255) (lf 945837292856688660) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982863540) (lf 98966515908636))) (node (node (node (lf 9887797112474035109892) (lf 138553498501216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 846777897163571348) (lf 1004423677276291154) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 104576584825608357357895706) (lf 909828287046959160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056415)) (node (node (lf 14563844233) (lf 119861129461846) (lf 14563844233) (lf 14563844233)) (node (lf 1548349) (lf 7305757404690416893960) (lf 1548349) (lf 1548349)) (lf 942183) (lf 3350935)) (node (node (lf 1826967) (lf 107764957872140) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442438) (lf 1098999263142838284) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13429788193594314358860) (lf 3506557)) (node (node (lf 11142328850567594852366) (lf 1004403883919212594) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583932433) (lf 8117396146029278461990) (lf 7583932433) (lf 7583932433)) (lf 16577781943) (lf 8265060165114212745244)))) (node (node (node (node (lf 1409392645) (lf 123157382692916) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 1004423675531460664) (lf 1466419) (lf 1466419)) (node (lf 7852499027) (lf 9002812842170206535722) (lf 7852499027) (lf 7852499027)) (lf 136905641107641)) (node (node (lf 5570207763) (lf 9298167918430513791028) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 747672307484426248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 909830486070214716) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 14698127515) (lf 8265123241897275113548) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 9003056017858387312648) (lf 139101174472861) (lf 139101174472861)) (lf 15638241477) (lf 3244369)) (node (node (lf 434181) (lf 1004403881905946644) (lf 434181) (lf 434181)) (node (lf 6241755211) (lf 6936804515414115024916) (lf 6241755211) (lf 6241755211)) (lf 7852679251) (lf 119856431841296))) (node (node (node (lf 11208302727) (lf 112163071557696) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620331187) (lf 1004411581708681284) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1761367) (lf 8117414167024857743410) (lf 1761367) (lf 1761367)) (lf 16846250203)) (node (node (lf 10537312403) (lf 138550948364346) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297269) (lf 9002677715489687502856) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218701) (lf 7969939303522319876164) (lf 139103322218701) (lf 139103322218701)) (lf 3375389)) (node (node (lf 85837127663780156267462668) (lf 1004393985495842824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 909828284765110284) (lf 1564847) (lf 1564847)) (lf 15503777959) (lf 3408225)) (node (node (lf 126456052433063) (lf 860285396503117862) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132458639373) (lf 846758101054357524) (lf 51132458639373) (lf 51132458639373)) (lf 8121131061) (lf 9150593946049359642640))) (node (node (node (lf 2885902347) (lf 136353133035596) (lf 2885902347) (lf 2885902347)) (node (lf 7852171285) (lf 1044957722384859206) (lf 7852171285) (lf 7852171285)) (node (lf 1777753) (lf 8560136028093227171896) (lf 1777753) (lf 1777753)) (lf 139105067245757)) (node (node (lf 14429642887) (lf 113263388508236) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 9002812823478508863496) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 9003002015344788996178) (lf 1827031) (lf 1827031)) (lf 3522863)) (node (node (lf 221207) (lf 1099000913752653832) (lf 221207) (lf 221207)) (node (lf 125358017388676) (lf 1098986069003108364) (lf 125358017388676) (lf 125358017388676)) (lf 7181262891) (lf 3252619)) (node (node (lf 1342130966965346314) (lf 105014501408806) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 999912930287337614) (lf 9002983966861419020308) (lf 999912930287337614) (lf 999912930287337614)) (lf 2023543) (lf 105563585773596))) (node (node (node (lf 9731956871) (lf 7084369478396991160372) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675520925844) (lf 990910678095855704) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 138003542139083) (lf 8560262128882793775160) (lf 138003542139083) (lf 138003542139083)) (lf 2023615)) (node (node (lf 14564139169) (lf 138552827412566) (lf 14564139169) (lf 14564139169)) (node (lf 33539064504349) (lf 8117414143935113560072) (lf 33539064504349) (lf 33539064504349)) (lf 1925349) (lf 3506497)) (node (node (lf 2214830097) (lf 115461539381260) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691929477130) (lf 6789149498030877360148) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 7449731119) (lf 3408255)) (node (node (lf 16040452267) (lf 1004411580500721714) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7969840207837843128358) (lf 1728595) (lf 1728595)) (lf 66528306077785) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1425454) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8781505959233624260750) (lf 1004423675128807474) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421138) (lf 882796793678037030) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 113643491687329514818043960)) (node (node (lf 11745222791) (lf 7527136372163099492404) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 122610042896472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 9003056044246666379320) (lf 138003407790235) (lf 138003407790235)) (lf 8658067577)) (node (node (lf 972878684649324680) (lf 131956428636256) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723839311901) (lf 9002893888271801679880) (lf 68723839311901) (lf 68723839311901)) (lf 133056612319460) (lf 3227973)) (node (node (lf 6510092321) (lf 122610311200780) (lf 6510092321) (lf 6510092321)) (node (lf 120410282221707) (lf 9002758786880050085908) (lf 120410282221707) (lf 120410282221707)) (lf 16040943823) (lf 8264843985735028801552))) (node (node (node (lf 565253) (lf 112162400469046) (lf 565253) (lf 565253)) (node (lf 63225878470707) (lf 1099000916973879352) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241853509) (lf 8117414162626811232298) (lf 6241853509) (lf 6241853509)) (lf 1121531562716496056)) (node (node (lf 12013707411) (lf 113261912113206) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1044909887320064008) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057741) (lf 8560262131081817030716) (lf 68725987057741) (lf 68725987057741)) (lf 3211529)) (node (node (lf 14698373275) (lf 9298276018015710412876) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 1044916484389896204) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7047274535) (lf 3359063)) (node (node (lf 6912598055) (lf 1004413777510744084) (lf 6912598055) (lf 6912598055)) (node (lf 42336231399437) (lf 7969822183543728963604) (lf 42336231399437) (lf 42336231399437)) (lf 16443662547) (lf 7600977371862391160848))) (node (node (node (lf 13355901063) (lf 1671244) (lf 13355901063) (lf 13355901063)) (node (lf 3825639475) (lf 972885284470063172) (lf 3825639475) (lf 3825639475)) (node (lf 119311441748167) (lf 8560262125584258891826) (lf 119311441748167) (lf 119311441748167)) (lf 68727732084845)) (node (node (lf 12147925125) (lf 117660629778496) (lf 12147925125) (lf 12147925125)) (node (lf 136902151184565) (lf 7748380183268449107976) (lf 136902151184565) (lf 136902151184565)) (node (lf 1008927827197264028) (lf 972885278900027460) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3227941)) (node (node (lf 103914654638229) (lf 1004406080123928584) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 882808885621522444) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136905372803303) (lf 3162467)) (node (node (lf 319497) (lf 1004410480183771174) (lf 319497) (lf 319497)) (node (lf 120960038027460) (lf 8560172037099036901396) (lf 120960038027460) (lf 120960038027460)) (lf 139104664576181) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995733) (lf 1004421477716131914) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 7969876246530466807864) (lf 15101272279) (lf 15101272279)) (lf 139104999932092)) (node (node (lf 12416376969) (lf 136353133035596) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109979) (lf 7748461248061741924360) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709958095064) (lf 9003002018643323879512) (lf 123709958095064) (lf 123709958095064)) (lf 3375413)) (node (node (lf 1826977) (lf 105014769303564) (lf 1826977) (lf 1826977)) (node (lf 1468229558850871302) (lf 1044950569250865164) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 15772246187) (lf 3539321)) (node (node (lf 102266259726474) (lf 1004410480452206634) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583948877) (lf 8560054953404329705510) (lf 7583948877) (lf 7583948877)) (lf 16712130803) (lf 117658213859356)))) (node (node (node (node (lf 1138823) (lf 100067638165556) (lf 1138823) (lf 1138823)) (node (lf 16174817425) (lf 882810542673657912) (lf 16174817425) (lf 16174817425)) (node (lf 133055538421906) (lf 8560235097389424853030) (lf 133055538421906) (lf 133055538421906)) (lf 136905775554777)) (node (node (lf 1187857) (lf 119858847760436) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 122610311331932) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 7969876248729490063420) (lf 1810525) (lf 1810525)) (lf 8658034785)) (node (node (lf 3959660571) (lf 138554572243056) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 945830695786921992) (lf 106115557187741) (lf 106115557187741)) (lf 860261) (lf 3211591)) (node (node (lf 15100813469) (lf 134153237331980) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398221003) (lf 9002776801278559600660) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16040714415) (lf 100065222246416))) (node (node (node (lf 107762072748165) (lf 1523770) (lf 107762072748165) (lf 107762072748165)) (node (lf 102816619602099) (lf 1004418178241675324) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973254165) (lf 9003056036550084984874) (lf 5973254165) (lf 5973254165)) (lf 8255135803)) (node (node (lf 12013756563) (lf 7527136375461634375738) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 6567707497755597504520) (lf 8120639543) (lf 8120639543)) (node (lf 68725718491165) (lf 9003002003250161090620) (lf 68725718491165) (lf 68725718491165)) (lf 3244301)) (node (node (lf 33537050976269) (lf 9150593980134220103758) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 1044926379994693644) (lf 532543) (lf 532543)) (lf 16577798375) (lf 3359067)) (node (node (lf 56628003266567) (lf 1004423673115541524) (lf 56628003266567) (lf 56628003266567)) (node (lf 6241755205) (lf 9002839851673342902292) (lf 6241755205) (lf 6241755205)) (lf 16846315731) (lf 9298077826646756917264))) (node (node (node (lf 1188959098322862084) (lf 1835104) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3557187605) (lf 107764958199876) (lf 3557187605) (lf 3557187605)) (node (lf 135804116164807) (lf 1098976173398786098) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366109)) (node (node (lf 5838921751) (lf 136352327729216) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9002758780282980319240) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1044942872938086468) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 846764701413228692) (lf 1004413776705437704) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526433) (lf 1044938474622779404) (lf 12953526433) (lf 12953526433)) (lf 131957033582820) (lf 3211625)) (node (node (lf 466953) (lf 1004418176765280294) (lf 466953) (lf 466953)) (node (lf 14765629636) (lf 7969939277134040809492) (lf 14765629636) (lf 14765629636)) (lf 139104664461493) (lf 138548935098396))) (node (node (node (lf 9887580933094851559428) (lf 138553095848026) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702859493557) (lf 1099000918181838922) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 9002893914660080746552) (lf 1794139) (lf 1794139)) (lf 115457138689183988937637950)) (node (node (lf 12416458901) (lf 131955220676686) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029082) (lf 828737105475076104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 876645) (lf 3359035)) (node (node (lf 1826971) (lf 122607894986764) (lf 1826971) (lf 1826971)) (node (lf 117661570228358) (lf 1098997064119549964) (lf 117661570228358) (lf 117661570228358)) (lf 13429734148749317144652) (lf 3391869)) (node (node (lf 1053944579064422538) (lf 105014769844266) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583948817) (lf 6936804525309719674918) (lf 7583948817) (lf 7583948817)) (lf 16577880279) (lf 136349911810076)))) (node (node (node (node (lf 872488965) (lf 112162266251316) (lf 872488965) (lf 872488965)) (node (lf 131954281660560) (lf 1004418177973239864) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852466259) (lf 9003001991155533185062) (lf 7852466259) (lf 7852466259)) (lf 136905775325369)) (node (node (lf 87970662170760) (lf 138550545711156) (lf 87970662170760) (lf 87970662170760)) (node (lf 135801968418967) (lf 134153237332076) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555816989) (lf 9002893916859104002108) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 10537361555) (lf 9150512914241415659596) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 8560280116893024223240) (lf 139100906021021) (lf 139100906021021)) (lf 958565) (lf 3244363)) (node (node (lf 12953329809) (lf 860280997248581652) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212746) (lf 7969795161945964691476) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16175194345) (lf 112159850332176))) (node (node (node (lf 4765048839) (lf 136351925076026) (lf 4765048839) (lf 4765048839)) (node (lf 133603213631667) (lf 1044940129527726140) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852498965) (lf 828760195219259442) (lf 7852498965) (lf 7852498965)) (lf 16980598971)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 7748299118475156291592) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766861) (lf 8117477227315245695044) (lf 139103053766861) (lf 139103053766861)) (lf 3424531)) (node (node (lf 85837127537679366701088780) (lf 122604673400840) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 1098976173398310924) (lf 1581247) (lf 1581247)) (lf 16040911015) (lf 3539291)) (node (node (lf 127005338427527) (lf 1098983322371915796) (lf 127005338427527) (lf 127005338427527)) (node (lf 6241755149) (lf 7748479269057321205780) (lf 6241755149) (lf 6241755149)) (lf 2007157) (lf 8265105194513416765456))) (node (node (node (lf 1138699) (lf 117661435084876) (lf 1138699) (lf 1138699)) (node (lf 7852204085) (lf 1004418178912763974) (lf 7852204085) (lf 7852204085)) (node (lf 9076798002144061571222) (lf 7748479288848530505784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852675792889672658288700)) (node (node (lf 1761431) (lf 9150548936441364922432) (lf 1761431) (lf 1761431)) (node (lf 103916399648939) (lf 8560054936911655288840) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 8560280153176907939914) (lf 778319) (lf 778319)) (lf 3326251)) (node (node (lf 990895282853224596) (lf 1044940126038065160) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 125907840311429) (lf 990899676335603724) (lf 125907840311429) (lf 125907840311429)) (lf 1925227) (lf 3342701)) (node (node (lf 1333122668064718856) (lf 1004423674323501094) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 113813078204559) (lf 9002956945263654748180) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004498612) (lf 100066027552796))) (node (node (node (lf 9887797112474236461060) (lf 98967723868206) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1098981675520925874) (lf 1044957723190165586) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510733439179) (lf 7969939296925250109496) (lf 121510733439179) (lf 121510733439179)) (lf 2056383)) (node (node (lf 14564139157) (lf 123159664394326) (lf 14564139157) (lf 14564139157)) (node (lf 35738222026805) (lf 7453331357280361742344) (lf 35738222026805) (lf 35738222026805)) (lf 942187) (lf 3375425)) (node (node (lf 1564815) (lf 122608700391436) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 127550597431308) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3539325)) (node (node (lf 11142328850567594819598) (lf 1004406082942500914) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096273) (lf 8560118003799113007142) (lf 7584096273) (lf 7584096273)) (lf 16577650871) (lf 9150503880653881835548)))) (node (node (node (node (lf 106501) (lf 138550545711156) (lf 106501) (lf 106501)) (node (lf 32439284441139) (lf 1044940129259290680) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241804309) (lf 6936804527508742930474) (lf 6241804309) (lf 6241804309)) (lf 136904835801273)) (node (node (lf 5570453523) (lf 7084387493895012302902) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 828737101985054728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 7969939299124273365052) (lf 68725718605853) (lf 68725718605853)) (lf 3227907)) (node (node (lf 12550627475) (lf 8855419052257054507084) (lf 12550627475) (lf 12550627475)) (node (lf 139100905971869) (lf 1098953083654602760) (lf 139100905971869) (lf 139100905971869)) (lf 16443547845) (lf 3162451)) (node (node (lf 160535408967684) (lf 1004406080929234964) (lf 160535408967684) (lf 160535408967684)) (node (lf 7315497035) (lf 7231952420594004721684) (lf 7315497035) (lf 7315497035)) (lf 7852679219) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 119859653066816) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177462849682) (lf 909834889686761540) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106587207) (lf 8560136024794692288562) (lf 48934106587207) (lf 48934106587207)) (lf 16846250171)) (node (node (lf 12147925139) (lf 9298077849736501100602) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 6272640657369000624136) (lf 12953526455) (lf 12953526455)) (node (lf 123709890863261) (lf 8117513256112264724548) (lf 123709890863261) (lf 123709890863261)) (lf 3391773)) (node (node (lf 85837127663781805736230924) (lf 1004396184519131144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 972878680487821324) (lf 1581121) (lf 1581121)) (lf 9076870068535266164902) (lf 3440993)) (node (node (lf 126455515504774) (lf 860288695038050342) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551661581) (lf 9002857866071852417044) (lf 59928551661581) (lf 59928551661581)) (lf 8389566517) (lf 98966515908636))) (node (node (node (lf 5033517067) (lf 138552156323916) (lf 5033517067) (lf 5033517067)) (node (lf 93091568025198314593337364) (lf 122608834936902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 846777892263657528) (lf 6510288983) (lf 6510288983)) (lf 139105067049149)) (node (node (lf 14429905047) (lf 117661435084876) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 6936804508817045258248) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 1044950569519480914) (lf 1827023) (lf 1827023)) (lf 3162419)) (node (node (lf 1319067) (lf 105013292728332) (lf 1319067) (lf 1319067)) (node (lf 15302434948) (lf 972888576092618764) (lf 15302434948) (lf 15302434948)) (lf 16040943819) (lf 3375481)) (node (node (lf 102816082649227) (lf 1098983323579875366) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 9003001981259928535060) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147479) (lf 8043645193033766928412))) (node (node (node (lf 11745239183) (lf 100067638165556) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 1004423677678944344) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 972878681830260792) (lf 121510733373595) (lf 121510733373595)) (lf 1958111)) (node (node (lf 14564139145) (lf 123159932829786) (lf 14564139145) (lf 14564139145)) (node (lf 68723570860085) (lf 8560136001704948105224) (lf 68723570860085) (lf 68723570860085)) (lf 1990885) (lf 3522881)) (node (node (lf 4362346525) (lf 122609640030220) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 6936723450620822208532) (lf 120410416455883) (lf 120410416455883)) (lf 16175194347) (lf 3539327)) (node (node (lf 11745419407) (lf 1004413779524010034) (lf 11745419407) (lf 11745419407)) (node (lf 6107619411) (lf 8560136018197622521894) (lf 6107619411) (lf 6107619411)) (lf 66527500640313) (lf 98967723868206))))))
set_option maxRecDepth 524288 in
private def p27739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c02c8db703ba375e68b86aa9bab19c43134dd381ae115a6e8c3390b4a16a41794dcf82be05a40814dcd80be0772384c7390e11372e0af816902111aee39c86ba9b93165c3424dc78cc217526e2c5010a06190a684c53d1a11370e05c8138836f19dc33981b7040d370623284e49b7f0cdc0cd83509b7b1a2c1a24dbb8762144c1aa4db98a2200643894db780b231ea6dac5110ca215ca6d9c5150ab601646b981db1a2e1b126d8cd910d0936be26f84dd06e936b630a86849b57017c0ed46df8ed21b7a276c4d9033613b26d4c1911b4f020404b4da5839e071c5f8410b8a2e14546694107820e05840854da381661042142c33305091a9e00d8355009e1a9c3824d85865e36126d0c01b06a9367e0248d9d840206fa6cdc2891a111e9e1fb83eb0f4d366637b86d98ef61b626cbc16502ee025a35fc7710d7d36560c98d9381ae04226c8c6330c62141a6c7c55f0b21363628d861b0a99362e31a84bb0ccd0f7e26f808b07bd362637e87418e861d026c3c333055636160c383489b0703540c982bf0211360619c863f1aff15fc3424d7d89b60ce4320868486bb00b41ae4d7b8b6602cc11f41578b46141c2f485d682ab05540af81569a7f13e469f85729af314ac01b83689aef064404b46a78ed61a9a389c25b033d1a6634c8c7d0a3a319c28d8c7f0e262cfa34cc6991aeb074c5744d6f83e2023c10a4d6b8c6e1a126abcd5d0d8d35561d88c7e8d431b1c35086af18f5354632783c10ae531ee00b83b90ea7024403846d18e0e165435087530add1a9638687028d3331fc63d86a50a82148436886989a9713e469fc7510ed21d1a368c559073e34fa34cc5410d4a14846408509167e007c0e48bf31aa21b4434c86c51a9635cc1288c329aa331ec63980691842156c02b800f09f6350e0ed81f1037d31ee6aa86a51902355c6b78d6b18ce35d45d3802318fe142427e84fb1a8606fc61081f10ab6067c36286990da2076c21b805f18f631cc1e18d51072935d66ab86a5190235bc6b58c670056005404c850909fa029c619859f1aea1b1434c86df045a0b3c6bb8c2103de35e40fc8bf29af31a946408d571ade35ac633802b002a029c619859f0a1231fc6ba86c50d3202a463b841d18f61d1c29384f90ab231cc1e1835a9aef1a946408d571ade35ac633802b002a029c619859f0132142463f8d750d8a1a6436f822b04fe1d1c27d855b09f2149c0e08bf29aeb2cfc6b9c01f033d35c62ac856e9adf09741288ba7186600a46b6c0a7002935ae3528c811ad600a421c8ba69ad7355c3528c81002a10e45d38421015231da6b4c55b0add359e32884ee9acb06240824d6385ba05ea6b0c3550ae6357e3838d5d8eba1d4a6acc5930429355e01e8d5583922fca352cc7f0d4a355428f8c67004e31fc28484fb1432286c0cf82450392074c5f98ae9007a350c0e081bf184207fc6ab8ba7049e09646198c59052635642ad850909fe00341208b3f059e0efc02c81dd1ab70d546a2cd450da1356600a8235020a06240c983209aaf00a400a80ed0145350e27d81c91a85355628f8c67004e31fc2848d5306aa31fc02b800f09f61c0c34c86d103922fcc0df81f903e21d3c6104d53877e2cfa352c6cb0d4a1c2428f8c67004e14241d883549aa310dc2128c7b08ee31da6a5c51d18fa142427f84fb1432286c69b819f174e074c0e4824504b600b40538ae917e6090411f8c59007a0a4c0df82d9002a020c076817a8e27007c640850909fe0d4c1df85210e26352c69b819f18662e9c122825b014e090462c82cf05ae308402c855b03ba1b4434c87510b7e15ca389c3bf09fe1b1434c8713087210cc2108ba718f631dc054840f08de11dc6398d4f80b635362ac837c9a97142428d8c8104a2067a6a4c5f701be0a726a3c7131a8b1da43814d4397e635060fc81be9a7f31fc28e8c7d0a1213ec02b85951a7e15bc689837a9a7f003c1e883d306e231c269ec00f0016015269dc0ed01c205ea69cc5b10c82090269bc51704ba067a69ac5f701be115a35cc7590d7134ce38987690d5534c630686849a5f1824374877b0ebd34b631a84889a5713642764d298c261a122bac533051e15c602281c089df15d427785709a4f03bc692c0e302f5348e2ac83a90ae502962b380690725028e05280a302f50f7e2c783de9a0709ac6814d2181aa0aec0804d1f89be0f7a388c7390e2134760fc82149a37164c2a74d198ed21c4a386c6990e19345e3b486d08e9f156c0ed46e381ae05ea34ec69d0e9d1a8e35186e28e1f1a743874d158ae6344e38987690ea1344628f83608e33029c06546e18d4a1c62369c6e10eba1b4a687c0db01b20052686c0d301a20052685c635023a1222684c0490381341e26d837f07bd0d1e19783469a0b098c2edc0a7047d17562ed84ff0ba9228e15882b5054e228a419cd0505ee20cc24888349a0b20fc24888409a07029c680c5a9047d33fe0c480d5021131d608c811d0729318e67f8c75077e318a67fc3ad074e31b2645c3bf191533f60a1814902f533ee0b1816b02a530c667d8c3104ae091c6204cfb84a633ea618cc3119f7096c1258c38986330c41288c6099f3238c1fb879699ef241c1f987a099eb0fc41f388ec99e70104022817a99e310542138bd099df0064011801f153533966778b6d077a3392677c3bf07762daa676c1870689) (ReplayFast.packedGroup 6 0xdca756c0d502093aae27e85050bad39fe0f581e70ace39fa754c51b0bad3a9e25e84ea9d4b0afc6df4ea3868e04ec750c6c10df93a7e06b845a9d3b045c08c8014852705ec14982069bc7046c6f14e9b8ce2199a74cc0751d2f15cc74ac6b50ead3a4e2f786849d2316b434241f58afa07d2747c18d1bc13a3672683cc9d1718d425986669d13043c17c813a9cd70c1c735433186020cc2743c51f06bd1b8e26e86e29d0b1d6437c4e79818639e2741c4671b251de625e8e548e9305c408043798c5e0de423a46599a1e0a7a2f1c64109190cc6316810f066212a4344818109a21cec39e86ef0d7e1d6416a82d3027204ec32c86570ef201642ad859f013601b42b787511a2e1b7c3a381db0456178c2bd87489d03035414e42398c76047c11c82f28d7b1cbc35e4e7f824e122a73ec6c30eed39ee08a84749cf302f400a4e7782c605c40814e758a6639ce01e81be9ce305c40824e6f8b0a1662736c533037d39ae34583469cd304742454e678a7a0dca732c1511cc705ac04b4e619c92397e6ab8572897f0654275418f831e12fc2754e5d824e190424546938d260d1a72dc4c11ca5396634a83469caf146c2a84e55833213aa729c18f09d5394601d80549c9f044431583ff08e538be2be81f69c5b14cc6fd4e1d8a3a14c42a84e198c5611ca709c171021137b63ac873c9b8306546954dbd831e34aa6d5c7090d3d1b5e36b86b69b0f0f3c1e48d7f86fe13226a8c06100d2347a01dc039007605ea69bc58307c133b62c185988eff1a2425484e48efb02cc2d982408ef7002400880ca8ef3195c2888658840b0cf410247718bbe38623b7c33b1bd91dae2328e1c8ed32e0c70947638d1e37023aec5111aa11d6e26d8e2e89a7134c71647438c6635fa39cc32f1b791cd62ae8daa8693008c69b43358d2a361a199c32f069107d619a81f4850f0ccc14341f7866a07da0f9c33503e51c061978cec868b0cbc1a24343865e0d0a1a0c32f068111d626984748dff1c0437f46dd8e021b72360c7430d811bd63a187348d9b1bd436646b58dea1ad2354c6f50d511ace39c86b281431d8c05047238ec61c8a395c7630e551d663b8876e8e631dc439846f18ee21bc23a4c77b0e911cbe3bd872e8e4f1dec39346ef8ef61bba374c77b0dd11d363ac875a8de71d64379471d8eba1c7238bc75d0e2d1abe3ae86ae8e371dac38d47478ed21d1a34bc7690d2d1c7e3b4871e8cdf1dfc337474b8efa19ba3a4c7790cdd13e63a484f88e8f1d1c27c46b78e9a13e234fc74b09f1028635b80a0800f1a7c003469b8d36001a34bc697000d39361e7839489ab144438942d386620b4a16ac33105a911ce269847288831354220444589aa1112221c4d50885139626884e499e310bc6784e35830e38d2714c3391c5134b626d8d2c9c9719cc3334dd389ba374a6f8c3391be1379e1628de69b3714f46cd4d858d2a36126e6c55d1b9906de04381b69b4716cc6d14e498a2a35ca685c51d06bd12ee25d8d0a840f0cf410343e389be0f8a1eec4df07b90f6e26f83da87c3137c1f0429b86760a6a14fc33b053d0a8619d82a085e70ce417942ed86720bb2175c33905d5116e26e845a88b3137422c445789ba115a14cc33b05310a7619d829c88a71374229445589ba11521a8c33706a1341e2c18d06891b136c246448989b61222245c4db091513a626c84e889cf136427344eb89b213aa71bc2c31c6d34d626e8d349a930cec6a44e47805a3442722c51b0ba5367e29e8d9e8e5b140c2e946cf8ec61b3a376c6ed0e861cb2375c7630dd5302608d814e97032e046044e4383f6390603081ea9c7f010471c81be9c7b14ec2998622840b1a14102817a9c77012429e83749c73021c04180149c6f0cec2f680d5053938d6268869509c91e9e1f887a697072e0c20b8431085a2f02601c2f91c692e0e5c1842508422f0a5c1cbcf087232f25c0cb81170610e46014b81884a10845c04e35894a3822719c17f05f2043c09c4e31884a32fa660c439084a3302717c12500f605ea70cc68f09aa38b41ff872f0e621dec3b8873b0e5237040ad84448e8b1a3c23284a51c3206043a281390d871c043614e09830e3822716c1150c5e0ffc2394e2b83220402714c63705d9389e015835e9c4b137426c846c9c4714cc2a84e218b0215fc2834e1f8676035414c4e1d83021294268868f1b82180470dc73f0ec31d8c3b04e1989a2060425284e49c2f14cc2a64e158402165c1094e139792332420c8cc29c232f7c666842319b9382e3388662982316cc7054837906e1f32604cb871822108c6044e0f937229ec2118a549c1b2efc6518423192d382e059840c9c13134434a84e51b120d1a703c5670a0d20de42182f9106d0bbe19c82ee9c0b057c0b481008daf1bd436b4e0387860d82700c16702ea04026ffc0a9081d37f66fb8dfb807a07026fcc4db09ba10226fbc53b0a6e1a126fac189020137ce054840c9be318dc1774cfd8cfa19ec67e4def832204226f6c0d5053d37ae29883709bd314cc0de4de7866e064c18d83509bcb062c18b84c31bc10bc619c82f09bc70ce431b82f09bc3046c0a94ddf8ace01a40f64ddd8d0e16ec32b4ddb9bae0ea25b0c58d0b12141a1d4c05903b90e8e5b083a316ae0e945b943a396c20ea41d18b5a87530ea45b0cb6516c20eec5a94cb7876e0ecc1d08cb69bb3)) (q (ReplayFast.packedGroup 6 0x7ba492c39f0add1aee2ad874683e71aec0f948ed80120d823a6c55d06f51bce76888ed07d21e7a35dc33b067a37a20f9c74d13aa07cc1da89dc83e707cc4c986bb138a24ec016836103e6264c35d89c51276391c3a686770d0214744ec859913ba198c2ca86f3124924ee4ee83991276258a379c74d13aa07cc4c98f0f0c9e1bca49dcf1b0a2a1d344ea81f313263c3c1228e490d8e35742b9875d0de7194c4dd46bb8e9a275437986ba8e9b3c3c122874d138a1464013819f0d961c2449d83549377270c13989de92771d344e283b312c51d363a681f313262296016835a8e9b3c3c12283990e9a27141e189dd1392258c28a8f1b003e392402d889f8d8a1b2c3638d190d6635741bd807107de15ba3a6c3990d773c3c122864d8a32009c324c19f09e31b2c3848354861714741ae41f383e6277c21c89c513ba3c6c21b89d506161b2c359864913b21b1c6ae85170b2a15bc1dc896283e7193401180b71e1e09140b9816503e6275421a89c50a3e389c18586cb0d7602ec09989c304de04020f9c64d004607cc787824506161b1436586df0d7602ec44f893b0e9a09bc132861d138626f417c8307045a13c42cd88a50ba124ee28f89c513ba0c2c3658709004636ea43cc03f06e51d364df80b71e1e1d344e28423139a15e413a866110f207444ec493380be15741be474d86161b2c359874c913f0c2c36586b313a210bc4e2851f0e9b258c713893b06b20f0c4e489dd00b631ea185c02306163c3c122819e8de70eec4ee41f383e61a04364c33d066e3c82337c17302ca04020f9c1f3061714544ee41f383e6008c7878245066e067c36486f30cde277c44f874d114a0c2c4e1831f0f81229678782450046067c3638d5d114a270c0978962914b19844ee89d51e3612ac2b9489f8c8a1d3633789df1e1e09140f98023033e1b2c35d864d0e9a02ea43cc51b085e108c4e889cd0c32169c2e8474d92c607cc787812f138609bc4df874d13a210bc4e281cf1e2e24ea3a6c51b0c32174428185508cdf07cc337843713a919be787824503e6008c0cf86cb0d6610e44e286498c920f0c4b189dd13923c5c02d8c7b1275193604e809b139a15e44de4649887227142e0c51d06b115e619c833b065b02cc2d98242850700ac1b041f39326277478781f304e6277c28b832d0506258a196cf0f04e6277c19c83370c8a193c193814d13a907ce0f989bd06720cec053824309fe166c2818f0f04d6277c28b8263138609144ee8f1b0ca20cb436486c70e9a35742e0856d0bf6164c2a6432d93ba277c4e18db9114a24ea141cf1b1e1e091472485791cbd07ce4e18f0f048a24cc19c832d06760cf419b89dd0a2a258c00f8e490af21b143638d171aba3c6c2b98f270ade36d4324864d1376164c4ef821904e2023c4df866f113e21e414181f29e37156c79489ba91b73c6c038466f9e1e091428a8e491e521b2c36386b31aba15e403b83010ae515e61df89c50a3a3cba0f9c57903e61b7433748a5938626fc4ef8677067619f419b89dd0cca194445282af11b603d43124f318b5208f2797c399077e0d744e24f2d9d2a01d2795c05900e93ca619c833d0aae15640f7806913913c9e1688f258ab60ea278dc6af0d8d1bb63768eee9e3314740b981651e3137ce2238df29e27111c788c53106e53c3e78989bd1e1e3c42789c33d066e3c441278247132626fc0798d9704213c4619d880f1e223c6c4e88f1301e6264c2178431138a277c791c51f1c4d3c862cc82129e273c6c4e88f111e2605cc0b2893b0206074c4ec861b13be10b44e28f1f8a3a3c76016835e9e373c44789861f01fe27640e9893a9e330d7c78b802d02013c5e28e8e269e2326fc78883370556221278ac5a71bfd3c4e788833b066e225416682af137d3c4678789bd06760cdc123824f137e264c16680f31e2224ea787c33906763c3a788c1d304a2276430d89de9e1f08f476385a9132609744ef4f0d86760cf4785c03d03751e863d08f099e1223b41f7879e9e130fdc1f587988f431e8447783ed120d3a462d88e909e0f01b40be813a9e0b035c0814f0380c60f22780c18b02a537b6093864109111a263448dec9dff01ec03e80149dfb046408b8efb80a6014400a4ef9832a3a9a77bc10f0c5a0b4a77ac19b09d53bce2fa82a09de306646954eef8bca033c1434eed9a1e0054118829c9dd724341f588f08fdb0fac3f64b25826604d45924ee99dce21bc24b87ce9dcf125425487c69dcb377c24680650243048400a4ee381be116a770c5df0c09335608b814e815b02c4056817a96db33545b683a7198d3b7e74080d504ce0412497c2c502011ef608d8313029d1ed649787bd07ca1ed2497c3f307d224ba76ec339023605ea76dc11b05e13b662c7808b07c13b5e1fb89089dab1bc437c4de3862e378a72cc1871cb139ee3178e7a9da724243d183ed11e13b461f283f30f313b3e08d8df09d8316a42eb4dc3822212746e14e7f9d82049c73f82f08aab05ac72182f08aa7154c27d85549d973b2c090823a9d9735ec765823c9d9b15940f64ecb8b621222764c2990be20902763c0a704753b1606f84589d87035c22c4ded89ca37b432b4ec1870e04942454ebf824205ea75ec48b02d6347a75dce7d02753ae635a870a9d6f1a743824eb5805200ec00a4eb399522ee421c8c8e9d6300ac1ad4eaf8a72) (ReplayFast.packedGroup 6 0x129443449cb8a1e35ca4bdcd5d12f526c62d480a704d609024bdc05b0ab20df402d897a931328b412589cb142a27fc1448d0292f314644ef46e189b2059c0b784db1c8e25e234fc0370a560d9a09ac135149a3ccc7978a211362398c53b84151e9a2a0a09ac13514ee27b454a867b084a105c4d88a8306cb03dc3118e24826b04d453584dd09b6102c6fc80110a0636bc52e836507a62a4c09a8a6b155e26221b2c4db09ba102c0088df90a0636bc52e89ed152a398c4d88da31412026c2cf8a930a2204d453585591e6e1b8438b869f06ca262402d801d000d27b6760851f13da2a0c7138a391c0218747124a398a3e3c724f6c51f1e6e05d40b3845d087e29744ed8f1d0205276e26e84df19d5274626e84db09be0e441c780130a0a104209ac4dd09b604d453b84df13a20e5c009840a93a304d453b85051bf104d609a89888ebb136426d84c8826b3d444f680591e8e26c4549855b0cea13640b784db0a2a007c3ae82f1026a274432289db098e0e641e18d611499276e3228a930256130c79a8e9893a32a4c09a8a39003e136426d84c509920e6409580c5017a27444ed8f4b141104d651c8a930cea059c0b78a8d0cce054c32981350f9d276e51c8a930cea2a54332825b12b3194440f475d9e8e26c454984d909b61d741cc83c1151a0534263475d803e3d1c4d88a930a2a3d444f680590ab63cdc26e84df1e7a04ac062814d00ea2a3435a87570ae61d743228a950baa3d4c30e80f31506256421f89da9ea719ec51086271e9b073c07a89589e7b3d1c4d88a930a2a3d444f6855b1e7a1aac35a86b31a2e1d5c3658f250ae639241678f4c9ea3136c26f8f4f80d2159c1cb4f3d803e3d1c4d889931e7a02444ac4f3d9e6e03d479e4f4d848a1914192834b1442095c1238a951412029c7a5c5a904813d1e2118f4714993d261e18f409e8f3d041e1841f15193d1633084c89e7b2a0c21f8f3d14b93d0e32284c89dd73bac4844f3595263cd45268f4114d60eb44c44f4189b6137c1c8838f001613f41b04f3f89ba136c6d14f3d89ba136c26f836d06de140400783969e770b5c1904f398cce09bc33141f580f207d2799cf331e5e26c2799c0f71cc63ccc54148e989b2137c26e879b11ee0fb44744f379e6e3a8a4edca5d038e38ec4ed4f378cfe166279ac989077e2a4a799c41514ed3cbe21c8423152a3b0670d8a769d47136426e88f709ba137c75183eb11d13a8e26e88f89d0b3a1432b4e67882a25fc731c4dd09b602a270dc5a71bf125e60a784c6815302a4205496592f238ec4b24ceb807e0dba617c641024e0bc23b1c0491ccd134626884a30b721d8c70d86048fdb1fb43f24be182be398a5c6c5331e412c7e3a586f105a5227e02d8559113d2c2628281ec86af0d5c1ac4abb8c422ae633c8598955b352c38f4a9b8a06070236bc1f903d614040df44078ace0e521abc02b005a0034005800909f6142427e84ff0a3e0d5c28e86d7084a2a6c5568b1f15523c3c72486c71aba101c27b871f877216542b744079c921b1c6ae86c50e3e02744928b09072a0e4c2378407087a0dcc76c81c9037e2b3a556c009001a1b5c21281d3153713fc27d8ceb16f22c747518a9a9557016c1d68070953700240e38c1b037e07c40fc8db3185d1b5e27f84fb0dae2f845f18ab9164e3b040e38b85037e07c40fc8db317191b5e27d81d315762af454d859d0dae072455581bf03e207e46d98aac9dc703f4075817a98f7000c63d49258ab216544924aaf80b6156477146d789fe1424122825104b6095c5578ab3156208fc1208289059e0b5c5558aad0a4e156c36b8f249e53149401a83669e430a240e04f1b8c6e1992787c24f15ba3c3c0e48ace9e1f091412a823f05122bc2771c3ad06f53a8e006824f04aa3a8c6268c8705123b460e38c1a9d83094412b8ec117322eac14481c717093b061228251047e2e62751c245049e08fc6264e5f81ae115268ac5f71dc5277e013819e931f016c2ac83ad1a2a0dea4afc09f049608b44af819e931709ac760495783e60cec19b81c9038e0b34079861b12ad08a61398339066e0534114498588ee37fa4b8c691068a355c30241d983b225d24afc6df0d8925260f981c5038e283c07f894883b307640f9895f13be10d42178439130a26044b4898e92db09bc2ea496984de18746e3496782fe3a8a35bc61b059908a6330832483b325c44b6897512d2257c01385190496067c36286cb0e12262c36f8d1703b2397c4b341ab83e60ce419e81ad03561adc34b855700ae07ba0ecc09b03e60b442ad82290346076272fc3a506a936e617d88129b6b18742ea4d578dfe1d9a691c6910665277641088038346200a43ec12b064121ee19c8337064d1f4e19c833b066e21ec43e82f90fa525f628184ff0aa125b64b681c503e525b64ee895f0af225f44b68d23084a263a691c339067616a4132823c93bb27744ba456d8ab615b24efc1c512d9277619d8d030af225f4210898e8d93355c2b741f38d0207cc364497b80ea127c69146a180b21a824b3c96712c625ea4ecc59904312756004835e93a33c9c36a86b31e5527362d3840c939318642a549c580b2016c4f28963147d270e19c833b014e090a4dfc477081126f619c833b067a06ec00882430a0606f24ddc23d0476140c00881c293270164038496386720cf449dc56700d2))) (q (q (ReplayFast.packedGroup 6 0x19cc331499583221d6c77d84db1d7d25ee0c6835092cb0b24082492b883210c4217892b14a9246e0bf8e8890d729bc7a889f290cb167c11546e18a82246c43286e11305219670d854110ca21ac2a0843f1e6d25361dc8a8e928f099411f493f87d62122498c2bf020924ae70d8a44923f28e4387491b83a2150448d80f709f21c3a48dc5410dc225ba438c1f905ae39cc28081e890cb25fc370c4f906c91a8e1a582cc8abb07e417844f989f21b842ae86a303a6252a351ce1b084624aa2aec4f91c361574217842314e603fc0e88a168abb13e470d86e1148a106452480ff03a2284227cc50f0dc2219426e84db09be21c44e38a5504ba10945228da3081637e44fd809900260044281859b0a0a0e5c52081d3129637ec13f81bf04561a8c27c81f90aba279a438c50f0dc202dc43284dd09b6137c21c8e0f13c2368c2058df91416026400980110a06166c282824f072e29bc438822b04fe0702438c6a309f2156454c46e190d61b8427f8df90a3e247c7a48871084a246a370ce270dc1246e5378991145a2a62438c50f12fe298c5108a788dc3137426d88711e921b8470d840b001a0d841cc81d3016e33bc49b894f12ba256c287889f06911b8605b8cef1e9219fc2a081d312a224dc212895d0dc20e642cc893112b521c648d8871083e24ae0e98950923f247c548842514e9247e21b841f14f5246e70d8871086e074c4ae487183a62552435c87110d619fc2a0859910a121ae4ed859514bd2196292852710d6219448f80ff10e3074c43848658a4a149c4958865123524ae29285270a82105c218893f1255219629285270a82386c495841910c924fe731870e9257137426f89cf1c76295a435c5270a4a0744435487189ba137c4a68e3b127921961b2886490d7137426f8a131c762702432c4dd09be25923e5c1c903a624f23aec75d048e094c4fb475d941a092c4fa471f894624aa387c36512c11b4636883548d77142c35d45ff847e0bca200ceb706a90d9609a8365136a074c0e8895b01e628921b2c93f026a143c2ad871f0e1e0d944d481350cfe166420043658e3e24fc1b281350cfe13740b3816f09b6368c4e8899b07321d744d183c3135e05442ca85990bfe1f2a3aec70f003e143c1aa855b0e061c2c68b87470d9a3c941118e488803137426d8595155a2194200886a8e3f24fc1b2875d09b6137c1c785010722003c09a855b0a1e074c0e881c90e3e01643a88d1703b607c40df893d01e627023aec93f0ab6007c09a850f07321d7409588708ebb0e6449f855b003e04d4287875d10e33cac35a87570e3d1d761b2893f128e0e642ad801f026a143c4bd899507861d7432285730eaa074c38481d106aa21c24cac55b0a1e1c7c2ad80590cea05d433d87510eae345c3668f2503b639240e982cf03e207440e4824506420ca41a586631382250c4d8803d132925ee33a84d909b6278c3338a3512f621d424b886e93c70e641e18a2b0e3e26666af835492f7136426d849f1dce21a24a3c1350cfe16644a385950f95251e2ad850f0e3e1d443ab8d170d9a3c9417e8e48927f0d947a88999026a3d4449f81d113c524fe7a881d301e624fa438c94b01e628422ffc4d909b621c424b886a89ab0f4c34f43ab9d7201d21b2c97b06ca0eac2ff8a09075a156402d801f026a142c73189ff03a2072426a8a15145a251c0798a16945b142c48d8a21924a0f4c3a88d19155d251e2ce8946942b14944ed80f31425251e2858aac89ab074c2858e6309b2137426d84df12a2257449e859d09aa38ec4a3894d029a149426486451a7d25ee1b2897b075527fe26c84db0d961b1c35989fe92f704d42ff8a090ab20eb44bd8a39079125ee4e5850b09b2136c26384c5025619144bd87570ae5282609a8a0903a6253a504c0f3026a074450a49ff9aba01d42b9812b1e8524c628584d909ba253c4a8805b0ab2165449287510eaa34643598aaf06fa2aac1f683ff126117fe2ff895b13db074c09a45ff826a03cc512867b01ea189c54385ff0cfe136426f85991dd5277e06284c89397053426c84db1e89269e1a5826d0655269607b8a32932b0a740dd49898502271a4bdc01f0d6a1b3403a89cb00b607440e4898888e3061c34a83331b1238d21d5c9a708e20eaa38bc34b04351b8626c84db0dc219842624471826a19fc26f83d3136a16642ca88ee875704d44d284df09ba38ec4ca89db039a24e21b2c3ab06ca26bc4d389b908e210cc4d1470f89ba137c2938525132a38ec4d2447188e204d234dc7ef092e2422238c69b135211c40bc816709b61c3c4d289db1272025c4ef470f89b6137c1e988ea8d37016c26e84db1bf2102c28184ff013200447138daf1272269400b83d3006a1a6c3878f2886cb0eac38b897b0cf60d924bdce6312f6104c2148a7a92f725ec54549df81221e724bdc41d14e5247e26e84df13a638ec52c491b89ba137c4f08e3b14c11f1e05382408e2f29a41e58e6314ea04d433f84dd09b62a3c1d685990b2a247c1ff891a878f275c71d8a5a875704d43e389df12f60eac52583c7074e386c53a84dd09b621641ff8856875725ec70d83ab078e27b4286802108360d54383871714f127b61d58e1b09b62914238885892f7386c5318a690836290238bc7170d5e25ea4efc3cb1c8d1f1e70d816702de26bc4d38151135211c426c84db0f8e) (ReplayFast.packedGroup 6 0x2b0256bcad70872108c63c4ad798de10946324ab595ae2ad455b842115792b5e56b843908462c4256bcb07084a2c1255fcad703922afa7f4cfe915fe07245614fe9838e074c5ff4fe78b9615427f2c543121123de23088f69fc72ba40e38bf29d3f3a7c2364fdd8b1e3f727f0c5cf1fc10de60bf8379056e0aac4554fe18b8e38827efc46b0aa533d667a890687cb0f944774fdd9bce084a5f3c1d3038e2f9a460c67911813f6e68681089fb310542168b109faf15647304fd580423a5a7dcc5b31f713f4e13a866104f13a5e2ad80591d2e01c2085c51302153f462e785209f9f3f3c41d4f398ce63ce27e7c7c305f220ba7e5c673012e2f8403d8f991f953f36080810701ae11b27e5c31505e13f26339866504ea171c3ed4fc585f220c27e0c6911f820cca48dc6810cfe22de056840a81bb19e429a80dd1f410de61a086fd0d820de434887c312ce246c08888b697a32f442108bc4919b232c7e288cc9f8f0fac46e4cf599ea238a7e2c3eb11893e2633c8c638b96188a460c5cb0c491ff67148f891be11fe60b08171012d1fde3158111093e11ca3edcc6304850de637a86c111821fe43ed87f706f21ff2460c8c1027532de2338d2a85a705a40b8806b1a190a16142815d05a51a262dc846509461a221d1ccb7074522be17f88ae9f870fb44624fc19aae181a7dfc77d1a2937761848ddc925b0fa44964ee19aae3b827dec46702093eee63180149f7302cc2074fb78966198a7dacf9b08b53ece37987969f6303146fa4f2f8bc20ab47974faf82fe0c0c797427785c609da7d6c17f1e5d3626340867f0cf20a840bd8c631b113eae17e88ac98c71a0433f80ab18c53ea617d87d89f4f175c3314f2f8d223cba605c0350066302a7d2ccc904a2310a7d1c56103dd3e8629a836c8b2313ec2c84f9f918e1184467459189fa1642460c111021e23027cac6810ce619fc7ca4f938abe0e4a26bc6910bc2135a6b1c6810cfe3e4c7208d629f3b0024005808c9f37010c1b84f998ac207aa375cedf0dd53e5e032817a9f2b37dc0e148f9921a118c47c4e7d9a1a39f400a4f2983023ca27b7c8cb1ede230a260c4c11ca93776315849f022237727c9c56103d13e4633986649f1f0c0c6e14f8d88d63bc27c5c52d0a9d39f605f81008c170aec305473982fe0c1c39c8d570c091d2e28185050b21135e26b83790c5e1d2a6eec1391cfa3772760c4c313690a6e14e829b01b606fa176c2ed1d820bba7c4c12303d513963398679046e13941504f73895a3dca39eca59079112a63438181095113960b482f289530c2425485bb0e7a139264ec673063e199264ac76d0cad1d2e398874a93e7162c4f946058d0e16e430243a7993a0e9c64a4f8786121f027c2c84b08c2214a6a9cc7f1aa6319a7c1c26d0cc9037622b845301ba0dc27c0c67901ae11a431085a708ad01ce15680728cd703541618dee8c1708cc74041158c5e045423946078c1619ac3034f7f823a05427bec5b90cad1e060c087809ef716fc05c843a9ef312847bbc4a310bd1cf639f873d0ec21d64302866d1bb93dd648885bd112d249e49385bd11313dce32b8e7d02713dc62df88949edf0f944624f6d909e21241f288469ed701b43e14f69802600440464f67845e35227b2c0df05413d8e0cd8ea6819f033c2224f618582188a7afc30d048609e27aec311063609027adc4a9060e01da631c0af02f52cf66318b4316760e9459e4b4996921b127acc127023e103a777c0df053d34be18b8666988f34bc7774bdb97b6093c6234f57815e36227aac17f060e1ce27a9c7310df13d3630f8552827f0b5c13c413d827a056409f4f4781721d127a1c2d7064d3cf624783ce9e6f0b2c2a94f35896e198a799c12705e51eee02481be8f671ecc3dd83e50f553cbe1a28d570c113ca62f084d09def049c08e8328889b011c22683729b130b641204b51817204443a247018d0e16ec30246eb81fe039c22c42878df61bac777415b8ebe1d9c37486ff050e056c1a240779c6a362438040738bc21822000c077000201ca5a4c09d0d2d20e601f8dea905b20b418282f7107120b641682ff10892d1e5a483a5168d0e9e1d38b509dcf062c0a74edf807e0dc2762c00f03d53b0603281ea92bf16844af489f873e227a75fc55f1c9935862898d6089a31a1c2684eb985763b7a73fc6411cfd1dc623187709bfb3c346fe4a21815e2882504c181141135ae19c8d6a92af09c44ab49258a162492497c193125d0de608a83789c9f12747274df98a3237e275bc46709cd3a261808ef69cd705fc7354e83832a3a0a380c6950e01383e0408d368977136c25d4df9804e0d526d7c3230656046c179474f80b21d3a6a0c477072934fe05180ca955b0e0c04283dc952b17dc7624a938a3618647114a8d8a5a14bc34242658b5209942eb4a838a66350253bc51d0505134623284d0850b17841424a6b896a394a475c8ff0f3a0fb44754a5f808e0dba52ec16902c2054252cc55f072d293629a8370946b010c0bd4a3384b2092c5cb4a2d831601f40bd4a2b9456313412e8b98945709441278be2943f07cc0e481c5143d28966fb8cf3038128860b7816d142b3a441204a1389be02040bd4a09892e13924ffc3ff093a2f4212fc21f04bd27ce2c3850693c712c41bf84eb02be058c24586731a3d27462d485d09383019c23f8394936b)) (q (ReplayFast.packedGroup 6 0x17cc22c4ecd85be3b32806c50109fa1542805ce9104793dd67ba8f718b723dc22d5c5af0b561a12804c5ef0d0a16bc22d50078a66070238ec3fb0b4b1c7438345a38b4a168c342500584de186c6e34ee183061a4477083329c5f18dc17946558c56126c32a4a1b80f238ba50cca1b143205ea801c1951a92119c69a84e909663ee235fc6bf0df20d02800c5e90bce141a163c2c7132d34ce63b8c810842319a54bc0d5032a17b471b82c3020a26c431249f18592154a4f7c2c30edd26ce5558d33155d265e18c897a8217160c800810b098616642b6cf17079d042e2c185990316020470790010b06347c26f8593011e14c443c810b132e15b428d85510bd636c24cbcefd1a7515b60c589b30ada05444cb866293673b9c33289978c6631d22b6c65f028a1a14228817a821729dc322812b0cee258c80186630cca053418f81d9021627c44cb89ef0772097440b410b83b2007c02c806f0d6a1acc3ab86cb1366042c2b649b393660d2454b500382e619f428d85510c32186c2e1845720060e2c28350039e2a0412800c0810316025a7ffc5c30c412a060f981c915013ff6619825119013fee2f584589fef0c4c76d4fe790760adc4294fe186da3e847efc5390d093e9e27e85051f4d3f766e781509fab030c05e833d1c7205ec08c8e789f4f18cc7d34fd184de0c8a7e4c3ef11153eee1cb86330ccd3e2627d835e9ddf010c1b74ecf83060d1a75cc0d5020136e60c18fc099a313ec64ecb0707b531b62d38408865f0cbc6684bf9840e085a59dc055007200fc1f04b0786e6010c68f46f7902236e440f46f1807e015236dc563071d1b6618c82c512f51a4e339859885ab15242a38d9082b31b6c36c86f10dee0b540ac86928dc31b8409a491b832a11ac69548c19e6e086a3efc5310a9d1f6e25284910fbd1eee0c880c51dfa053a3b8c4910ee1182e2f8860a8cff17dc77745c78a7a1eea2c6c3171d9d0a4e19e829284e319cc2968fd50cc9065e2c686810ce619fc33c85c71182065c6e48552832f1f6c33982710cfe16342e3819117f237f446081970cf23bc45838a4d1d86389c47b8b650d311f6e33982710cfe16342e3819117f237f44608197011e1a047788b3b01262c1c1cc83cf0792293425b8a5900d2019c69d88ab0cf23b0c4608645048a1f6c7f0891a97f319cc33c8e8101aa3ae4082826b0cc92cee2c681971eda2c1e2c785830425171e2e38b070b2e3f7a583c679011e09c42c68197012602542e387791caa0144583876f0d0219fc074817b01ea014c7c48eb10c8a09147e98fbb0246019c0328fc916a609a445587db967631b22e3c6790b1a09c404a8051160e1dbc07a80930fb6389c2c682710126025433c8051160e1dbc07a86810cfe03a40bd8053032e19cc2e38c9d0cc63f4403381250792131a2e3c5c701ea1f6c7f08bf89fab173c7f34fd19f7609e2455cbf71155246e48d8f38915722ac15588ce9f973bac15b88cc8fb713fc2e7827d04f20c543ed4b6583a207146094b3b9f96142c2ca84ef0eaa1d5c38486cd1bf235cc59d4b5396a62d927e5cc6b0a263f2a636cbad191210e46364fcb9682308c7ea8c6a96872d0c1d883b916752d0e63683b316853ce65f981c918f92fd60e48bfa8dd72fd40e48c828b1b3ce42c682710b061a0433f86eb0b9e389c0c880ff01ce3bc40498fcb02f612dc1e4806714b11bae16486730cca0c542c68f39091e16041388583041e0a8c33c80ff0dd63bc47e884b71fba23de47b88529fbb3fdc4274fd184e2163407f8ef11f97160c7b64fc5932a131a2c6cfdd0b1a173c2e38de717f32d84109458d84e2293479c86730cf2199417a831b0b1a00ac07f82c91d862fe43bc835a97f3123c5fc891b9dd623de23288f68b6b14b428e854e8b1b19cc332831b042619cc332826104e219e42c6809501ce0b2437585531fa21a0403f89950ce619e448d85b516c11b3e36786fa9f07157c1c74cbb907a3f143e24b6596ca0e841d98cba96cb2d6c1cd8b64949b00fc5264bfd8ed22e0c217841517ad2a9e65381c917f915de41281a3100d135e29a83d51dbd0de601e8d9c865f33842118be284e30cbc3fc8def0ff20cbc1388191020509c633982711f050cbe5538597065e16140c8809700fa3674565432f954e165c2c285830aee3ce424784d7033213043bc84b3012e3f2c107807d1b3a3e3415d832f163620ec42383b91f9e0de2197c32f0fb9135e07b8be11ffa2a9c2c2819105463ce424782bb1f96379c22e85830aee135c7e78ffb10753ff618f8ee69ff7123c0bf8e0906821bdc36c8861101620a403c81a303ed135e3e484710f810cbe19787d70fca1fbc3f487e309ae1f627fcc1991b4d3fde23888cf115a231c3b888c88a6f14dc0de4ff597fa071c57d493f90a224fc4274bf9919a38244274acd97f2073c0e28acc97f32bbc0e38bf89baf2c4c0e48ac896a70e7c1dc83b116a530666db8dd70e9d2c6e7fa8c19038e2c6a7fac1d303922b327f9c7f91bdd3fc603f80969f8f3f1c472474d80be1d32553cde7154d3fbe0e38b2e832f065c18d83509fdb073c0e38bfa954f3fb41094a9d953a07245534fed80fe35da7f5cb9f175e10845d24bf7856e0abc4114b0584fa0a2413d4acb97ee2c140e881c515952c165828aec97ef073c0e981c717ed367629b81be960f14dc6ce4b058392) (ReplayFast.packedGroup 6 0x8843a381af0d2d092619c83370d8a1d440cf80cd048a191419241ad9e4e092c68b86c51c9102ee05d8021130102ee0d68a31067a0ce449d8a65074a0014544851301762604114c05b0ab2092c7248e610d8a1b2c68c86b306fa01d423783011e2a257c53840bb835a28c419e8339127629944d5809b049a0e944c0805b025e02ea0d6c33d067224ec0028a89035a26ac114887b0cc210d453e4229800a2a2419e8339127629944c081ad135605cc0bb816502da04ac0a882291432092404d805b00420e9405dc0750d621ae405d42298cc20ce419b8fd0835b0014544867702da08a42458a7d1e2a106c538400586720cf42108a710af2280c128800513d224ec0d3ca65044e2602002c027084229c42bc8a0304a2167c28981f30ab6067c3628d170dbe1d1c0d68865000a069c0ed41ad83e606b43a7898083631b7c2cf809b0e8e1a5c0d8886492ab097412889ab1d8e280a4a6c4dd1d2525267488242926b07fc0df492785b2090a389c5170e2523a60b28173020520863458111093e259a402c48f1de9200e27d85030bb10bfe0de81bb0a023b1212fc2ff04bd200626190188ea7079c0308f968e030b04377c5ed0c4d1ba623c8408844f145411346e795ae3faa2bdc57b16f60ec45ae46a19ee2249a325cfb91a290ede1db83b516b5191e04f90248af70ecc1dc8cd28a530ecc1dc8cce899f19e41bc829e875f0ec41d74475972a31141278bc88503319c63b8423174d089e00f9036844b17b414e41f584620a620d4c5ed0edd069674e814e82b3133c0ac81a91342069429489f8834b07cc19d824f034a06ae0d1880e8353056426781f306720cec76389f9034a068c4078251048e294c4ab8a0e834b0cec19e87ff043e20020acc975048a05647248a4e82b3271419b833b0352208c19e88010c8e27e412284cf06721b143638d191aba069404d89a1035627946ef81e9147e293c2ab84750a2a2abc7308d4d0ade07d417d862b02b106ae32389f9099e07cc1688a2904da15ea0d2c6c5003e271419d81a9067a20040f981a50d2d06a632389f9048a133c0f982250502283c0d58a2904da09bc4d081d914a6008c4e283490d8a07cc0d486968357133c113822506720cf419b82d113ca07a452789750aae11d428a8e49003e398436286cd05f606ac402464783e614a44d082630af70714507452986760ce41968a431292106452344cf899e07cc19c833d1005133e19d8339104111d619c8ddf147e0eb44ba441186720cec131823a875f0ecc1d78b72880b186472b4403805234fc0a18d3a850b035419d8685050a1dba1e3c0d5067617dc33f8685050b0a8415d82e7144103362ad857281433a54795409d80b21a5a04cc61908d9017626e84df024900ce299854e800f261c003895500ba00cc525405d800e25543748a770796001c4aa8987003e1ba453b83990056137c26c84db06ee3d444f58a8f00b214542ad805d1c9202642c98d690ea21d5468b86b303ba01c403a808f021e23a402a88eb006218bc34b8475013a0884066840301421cca04ccf5113d62a3c2ad8515130e01640038955003e1ba453b83990a3a137c41c8a5b09b2137426d854f0f42140428185230a66023c1cb89d700e2004c01b86ab08223a8c34b8747080a29d202ec05909b2137c36586c70d6635740388d69011e3c22019c4d90cf6137c0198a911c3629d4211841506ca29fc41c86191d3d00ce21c8421050a26ba003c98701322a441e38a691ea227ac02c86e70a2e00cc00f893509ba133c26f86e9038e275c71d8a5b01221bbc1cc800700e22a3c355855b1d2e1a846ec8c1900ba1d1c328864b0c8e3924110857b0a522c7a377c5331ea227ac26d84df07222a3c00781bf0d5f07c460c43c786ee01344c3809102f213640b384df012e0f2c7d94099813200ce26e84df006600d41e34099930e25344c3867502de1c045348f5113d601643778a4b0a3e386c53a80070132027404f86af135d1c064c3805b0dde292c003809d0e011abe503802d136216a413580cb05e20c5c2ec4007803e001c35787528e03147c78e89ae8ddf007c28c8da10e161ad43a942859cc629d204ec09d01360a12374c13503a2074c0e48a1d12aa13e407989ae8dcf167c2ce8285940e3cfc53a425f8552087c2f0862d0d0e16ec14286e70ebe1db412f87010856195a142c6e90dde0a126e1c49b09a51af624e8dc30d7a134a398c3111be11ca63988728824b14c41b64121824a0482827c18902053aee75d8656a09b06642744739855a1ce2825c1270c820bba824c2cb208f064c1a847778eee1bfc1a350458a6221e2821c51b0b31180e6ab8602a083147c1ac503f8a3e141a81ec51b0ba140ee16481069d43160c7c5448d82d60f5c24643459d420d1281cc16b091940de44f8e488bc7049c2f146398c7218f428350358b06347a819c08107c117be29785ef0a0d40c60fc85c68e2b1c6c38a502f80561bc2816c3d71f3540ae2338dc0a05300f4541502780560152089c3c31149017668b805d03ba044c34b50258b4208aa811c47b081e102c2f78ec2a04301446f7501f9f661bcc47183ed11b940762e185c913e5406e19d85ed0d09101e0348406a02301248085019863e19a280bc5490a8e141a80ac5eb0c45404e2c184eb02c60f82679ccf303852e5612e82511729404629e8370a01f)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c55f4f09832e166272cce5907913a5e59581c9168108b60b6822c9b870c1c74b4cb7885232da5afc51316bd1ba608f8dc28b5f16bc37440bb811202ea493c0af124d1c4e00f87128ca30afc3284ef781a640820fac0d903e92a5e2358a969dc3179c7ff4411814e10426b1c5611ac50ace1598fae9dab05fc7c740738d2201ca72cc3cf09720e5a0fbce591b3207da74cce9907253b160108f2a82c305841a84eb383e23562751cb651e7138be71783209d3312c41cb4a9d94ea2a725bdcb2b038e2a7a394c72909a517962f28b7a987b32bc1288c3c9d2f127c32b4e3b88d238ea749cc01038e2c0a2c4c589040d3a2616582c50ba93a160c880c31cc33bfc04b4e3b8bd63b0c06b8193041e0b2c6ca810500521bc26e6c2d51b9129c6338830d14e20bba6e1c23505e5357e2c78f929a9b07e41094d478c1e1a1247fc90b0fd6127c47f4cd98ec6283e507876e95131614267453f8bd214fa3b4cb830ed22a045444ccf8d163a141a14cbf8c7618fc80b4cb7885a105c65f4c978852109c2098cc28f2b06040bf817d0f2931e60458c78992b022c1658c798102084263bc2cb0435069e23581a6819f17940674c418bda0a7a609c30f12f52ff62de82b31dc12e5e0c982bf172d2e9e0c98b9786220d42302c4a308e10aa62f082a90c092e561ff844502ba38625bdc0cf0e52370a067c3ff019d28263478a0896ef106465f496788262f02410c307104116864b3842d082a31e204fc5a1013d2dce0c4814f16db05a4082413982fe044409c46578c561a2c32b46d39daa3a22116c16f0d09027e04f82d1045a1b4c6e64b5f87a6255c6a38aae96bb046c1754b5584b609645ee4b2d96da2cb465a83ad16a92d6e27684c8965b0e941df8b5e963f15641d2856e95af071c6094a918a2615bc6af8da0951f19c43124a8997ba108c66d4a858ce21992540c45d17f90926124822894ff0a440e04a7d863a412253bc2c51b7d29d60e98fee94e3057c1a84a69831a0c741a8413b80da04ea532c0b90b7e3dca52dccd9198a10846734a538b060f6a527c1891bc129367a5877d015e34b2525c62b1c9e1a1c2dc872f1929291e452815094870b0c756413f827e09f251fc1891db928c60c48f7e9453035c2348964943b1a14241848a8b4b16941fc42e19dee0b846e24a0f8a7217dc43c4a079a760542501c2bf0cfd27e623384ec93df019c1cb49eb8a7217ac43c49e98b0629324f2cbdd04a22e5a4eec25704a632a24ebc4770991125e24b8076938b173429049c38b4e103a4d7c06100c615a24d5c6790c4d26862e185c90a0d261e0c48fd5020926067598981176210b45df4981885e10c464b4975867a020c033817a92cf319420b8c6e92bf2f242148bc483cf07ac0f389598aca0bba4abc3b300420d524aac3b9165914a62948b770a520ec45ac489d8bd6115a44dc05b00e121f6040807b07250d5e1ab835a90f7020481a486581ae17ac23484568fa714cc35b47d189860f3a35cced9196e1d8a35bc0d50ae11ac62fb8f648d2f11dc7dc465183263ae2304c47f025115e67b587888a97158c23e839489e3152480044e980d2159c0f5448b8b56103a1bec50309fe152a1b5c39911490c9628f85d8849b11dc207424984a2096c12e8b92845308a41278259188108a65df824b173506c615d8274835f17b44f741ad88c218220d3ca97045e38da09dc10f060204ea05dc58306d60f8203acfbf1a91015e27e85050bb100164c08a85000a27a402c81ad003e015c36586b3077201d202bca8500ae07cc0b9817702ca05b419d833701762a240e28a810d6e2862002ca85003e14540d381ad000a28c402b8339067a0cdc49d8a650646016c1d686451d3106b60028a3100ae0ce419b887c817702ec72441a786720cf42ad855913d224ec53240bb80ae0ce419d8954800b05940b682f5000a26ac0a780bb025e260205dc05701761f4c0f9833d03461f4205dc00504b226aa002c33900ae0cec7638a03000a056401680bb0a3e391c1cc81a714fa380c542898114ca145400f8228834f00140ac80bb0a3e0ce402b833b1d8e280c125867702ca05b424784e9035a069c3298a84835b0bd433b8666834f123c2ec889d0b4e1244244889a81772a2419c805706763b1c501824b05ea19dc542866512b1015e0f9817302ee05940b68057140602ec4d58263035902ee02b8a030af229c405d841f14f902ee02b8a0302e605940d38a3104ce02ea0d3c981150a069c5448057140615e45388245000a05643288511084a26ac01689c309fe0d7470183991fae29920d3c05714060914002815906720cec28f85a91302090c0068e03150a089c5324057848a0ce419e805713d224ec0d38a8480af015c51881f306720cec19e82d113b9015e0f9817302ee05940b6805704da06b202bca85130226ac011824503e60ce419e8e490a2a1b140d889e903d2079c2ab8057035d06c612289811c921b1428a89ab004607cc02c855b035f06bc13781b1151106be0f9817302ee05940b681ad838a2862002c005150902ee1308104800b0ce40028a890176280c2bc89b114e2108c4d540bb817627a42ad851303e626041df802100b206b40958f2b0d561acc68b86cb1e4a1d3c0d7819e835b02ec4f48981035a28c402c8021077e156c28981f30492345c792874f035e13c472441af8446) (ReplayFast.packedGroup 6 0x2544210894a861705d40b3810883ef05d40b3845d0211072e28185d680bb072c02e80f700ba072c185813501fe074c0fb430b89b2137430f846c83ef07dc4ae825d127101762ae8099000e05d40b3859d0206053405b857d03ee091433a805d0616029c065800907fa10b4530837513210ff64bb8a3d06eb0dd41b2430b8afa0ff43ae405d8aba0264003814d016e0c2c122802d0196029c4b589fd00ba0d9233ac55d0132001c0ba81670b3a040c0a6857d07fa07dc18582450cea00b406580a70e3d19d60fb87cb0cea1d723e5c4d909ba19ec3c2c62111ed1d760fb830b0e3f282c20b8a008ceb136c26c855d0132001c0ba81670206053426383990396091405380cb00122e340fb867513c210b44e346758cea071c4a546759bf21c0c0e3870d10c515f62ce855d03960c2c1228099000e28142be89ad029a029c065898300120d945c687f08b3b072c2ce867501e626b233ac59d03ee19d43c28417137119d607981ca8b3b15f40fb83fd083216722bec1f704ba2a2a0fbc57d03ed15762ae81f70aba15f646b81ca8abb072c2be8a3b04b226e4079895d0afa28ec38f825913720c2c50581cb048a19d40b781c70aba278238fc25906ca26422bec1cb04b609744cf857d13491c3e01e8b8c8afb105c2be455d851237a42ae8ec68afb0ff453d825b145d0ff61fe8e1b1cc61e121cecf3f1415072e0e5830b13ea0e74513825d133a15f426d84dd1b46285c78f8683884228422bec1cb073a289c12e836512dd0f0600981ec873b07dc1e0817502ce0e721e0c51b03960c2c4fa85a9048a026400386830cea05d40b7867b1396340c4d88989053d0c2e125824f043a072c04c80070f960c2c4ce870f200a0f02185c57d04a2026400389cb029a072c51380f715160874731899b1322269c04c80071396191454c871f0616105452a471f8a2a0264003841514aa0f0c02e8a6f0eba29822bec099000e272c0e5857d04a2289a2bec099000e272c128857d0132001c4e5867b08ba188438f47cb8f9623641b2897291b3072c50688d7848a186c4be8ea88ebb0f4c4c741cb91ae1d7409a81cb0dc11d7646b875d0f72236448f475d91ae146c15182450132001c341867502ea05bc33d875d13960a7414f85a9136226264c58faf0a0e0bc430c81e11f51236622e88d7054605d40b3867b11b2068414f89fa91b3235c151817502ce1b8428d810511ae0a8c1228099000e1a0c33a817502de19ec3ae89cb053a0a7c2d4898b13623ebc2838fa903c20bc246bc2b505620a8c122867b13ee29b40538f3d005203d44c486250132001c26c84dd02ce032c0a6835111ae117c46c4f3d84ae073c4ae4a6d848e095c50549fb8eba04124fbc25504ae26e24d4c02901951d761518099000e340c4e5875c9313095c545493d942205d433d829d13f638b44c4864686eb137426f853106e9247e12a89ac8f971f2c51d824b141521be0d086e10a36186c711469b8d36240a431c953127a254421fc43f1af11fc64e981c712a51f2e128825b13ed1e1626d84dd0782368c2ce89a88ee729047a889e688271dcc3f8439d8f7204120fbc13503921b820eac1a10f95026643184d909ba075420f841303ee0e7404c8f1f13590e7643181f703aa107c48f41f79e7a0e720eac8631c3607dc5228435084e26a453980f7142e03d44a887b903aa04d20fbc8631c3607dc51c89a883ef218c0fb8e1b1e4625444bf817909b2059c26d81310122025c3c384910f09218e536848f0cea198a3dcc6191c491c7e26c84dd11ed07de38f84d903ee21bc24d88630f720c7c43a4863891e059c0b781508f7307dc38f84d9016e398c536831d0f722074420897f06ca218c1588a1690c7136426e88631e8221cc30d861f14f610a45394f4188c203dc5394a6d90de126c0fb84d910e921be0fb8a6c8afb03dc54541f78922136c426407980f215f40fb47f38946124443747b989b2137426d886307fe21a238fc7f3091e05bc780871f0f7229b626c84db10d11ee626c849b10e91c7e24884db09be1ee41f6871e8f73128c3dc47f3891e19d4333439d89b20e743f9885a933729ec1288a008fe7136c1ce859f892221622cec25d14f50f061e089b904a2266a1e0c25d049e282a1dec4a509221fca1ddc59d0b3e291479f89fa873b0eec1da839d14d90eee7a083bb14a20f044bb43bb87760ef44c64fa9858617b40d786270a6639cc0df810719fe1dea5cac35b06b2002427d837094e312cc72a4a378b8a18923bac1f3039228da3b9cfa90fb90ae63ba86f50ee61cac5ca4161857229c40b0829c8b8b17342e2850693ab14b428e89d506e130be0938641185e0bbc2748d7b0bc53ffe12e8b909e6b18d479a4f558bd618925e2cbd919e22f126eec49f1ea9344e0be8ddc827705f4257813a9267033468989329fdf12e408e8fbe9fd7146c2ec4fdf911a117c4484a35808e28d27ebce9d02a13f463398cbf0b313efe0c581509f670624702814e9f5f06846fb85330dc13e5e04480149d5b0aec7564689830a1a227c9c18902d2053a7aac1111c323d4c7aa4f8f8b8e0f7c8084f7f8a9232fc31c8128878f05bc1e346dd8dba1d9a0adc69100e60ab42f0815a9ee701d4808867e9ed719e43114e85817a3a1229ac5351fbd1ca639480ce9ecb193c2774a298bd628a423482730c493c9e28986a6957f)) (q (ReplayFast.packedGroup 6 0x28b619e8d0d0d9d282e0b18171129e0402228cd911415011e0238450944f01840464a258312053a50ed0010c45286607280f102f5285e0528b52942b282c3388c62942314ec53f4a0d834207cc0bd8d0f0d7d282e2e58664940f19c43114a058a3616a47034a0183121b8a4fecc6104ba2e724fdd00108c527de07c873f81ce05ea239c0e901f605ea221ce9d02f5110639f873b0e561cbc22084430cda057423949f59bb6264a4f6c6391371228e6868d64855b228c4078813055a22524f0c9e10f11279e1958f4304f11226090848893cb3b0c47b49e190920fb4427489b803e226a4b0c67d0c4905d60ba88948d5717844b0409d9326027435549df8576273a4edc25d1951274e27c823e939f1dbc0d7852f0aa1272e008800f0a8e3dfa243c4871371271e2cb8f8a9373158c1cb48b9835e25442a8852f0509194e32984ee91671e4445983ed1171229e3c783ed114d075e15581a303ad26b67e1879283df0ba40f749a58c6a04a24d1c339197e0d124cfc05b06c926761e989b2870f04841c3806a9337048c00a4991866e16724c7c09302f526364f2825d049e31224c4c321130f14441954983849e095461943eb9126222c1f5889092ff048c4bbc11f002925d619c86770cc60c9a4b9c6250bce08fa228c4511d5d25be033839492d7036405a496183460abc623495d818602f4730495b8316254e3fc81028e93058c3a44951867603540bd494f817e031c71c46cf832201fc0bd41d783ae1b3c6c2494ba0662cea1f1c38b0c7a40e41f1494985763ec20b0c22f061a05824a1ce07079124f616b877c9273065406b8fbc926f0c3453b492b9c72081a491c1f909d10116022804102f5247e04a817a922f19fc60848db8bd611a431248d991b2236c5eb84331781236e20d841d179123665e88bde91af01940bd48b78bda3d82437c18d02360c3c0a7456b90a2211c2b5885490d70e4c1c885630911001e0038a348a6b001c29a4863800e37323f8c0071a8d1f2e003900a8f73001c4ba47b5800e281a3d6c0071439122e003848a8f0b001c51f4773800e261a3aec0071a511d4e0038ee28e8f001c3a94743800e2522142c0070509100e00384028e3f001c45b4711800e4022379c00714291b960038fd48b57001c2d545a3800e168a370c0071fc11afe0038cf28d4f001c7284685800e406a341c0071a7d19ee0038d3a8ceb001c5124649800e28b22cec007151915760038dc88a23001c6b544f9800e3a4227bc0071db902b600380ac89eb001c75a4293800e0a4a01dc00700750816003820489bf001c3a144dd800e37da26dc0071bf913660038dac88c7001c6d843fd800e34c21ddc0071b010e760038d2686f7001c69240a3800e028a1a2c0070d0905ee003817a86171a1c7be410f821e18b475d422b82fe0be41a28e3282f305fc18186bf1da905be15b816788ca11c209ad0010c49026e0038a3506e101c62748e5c80bb13cc1bd4007800e146403883b300420174324407180e2001c0b389611cce03d44c14071800e108c18584df02ce04d441c8007004a0d4c1158dbb0e061c34038809b1c36295c53184d5139e2a4c495816e813701c40038025045636ec381830b02f229bc53d809b073901c60038025045636ec3838d5d0e161ad43818d170a260c2c0bc8377077621ac4c880591ad21d3c2c98d6f00e10eee0038025045636ec38586cd00ba386c724897e84570c2c2318a988137026c18584df02ce04d441c8a6107a6017438686df1a3213541dd89e107fa08aa231ce1b14f10eee27b84f507750ff613f8e2c87770dec0018366861710e40034135826a072418543758b2a35a2185c4f9026905e600383b3061505be5458e1b14e502663da89170f5a0fb4491400787fa0dd404c800707760f0c0bc83fd06ea05bc0b384d909ba19ec78b878487fb0dd40b7816709b2137433d846d1e2e03fc31143bb86ea3ac40b3437586ea2904528805d044e25da1bac97714a20ee40b78a550a223d444f384d909be0dd404787a10b2635a41dd875086eb25dc1ba8a5100ba0d921ddcf5113ce29442ad816f14aa14444bb816713b628f41dd8d170e8e1d3c291852b03e239cc4e343659c92007c46d41d58a0613fc2a741759122118c446416f82de25dc70d816f148a059c02e81750cf6137c0ea8a4907fa268c1b288390a3628f426d898b01e624f414e86e51c5a1c4421f89c689b705bc524805d09b213747ef8099000e136426d85cb13bd0ff60b781d5125629221bac05b00b21dca0eac16f02ce1ee407f8a1103a204d20b7cf2302cf05bc26c84dd08da0ff40b382a31c02398c0ea86191e3e0dd20eac167054619ec0ea862287fb073c0b3430b876226320bcc05d07fa2a1a0b7c16705460c2a0b3c16702de05e42ae8e248afb02441d986a68abb187c4f641f7902601dc40e417980ba0264003893702f2252c7a4894f044e256a0bcc17902ce05bc07b893882f310e4211895d1c3625420b3c16f03ee01740b386cb13063924543416792a600640bc81670e12071c4e9886f1516145c04b805d0132001c26c84df203e1bcc1aa8a8714920f0c1fec983044e299a0eac13503aa1b820fbc16f00ba136426e88f705923f7a0b7c17502ce05bc05b810082df250c0bc817509b213740b3816f03ee2864236899d1cc6285c4f686191e3e1a0c513437592ba) (ReplayFast.packedGroup 6 0x25f40c8865f17a21674733855101ae3c1428e8093079227bc0bd457781023bc47b640058cfa23a4002883913c90206107806f04c21c6c3ad826f201a21ec7078e1d010225d43318635079e06441ca8da900ce039c5094081841e01bc130871b0eb6383c70e887b0102065c136826f201a0644778865f0aee40146d48efb10fa0014056876890fb2a0479480ac8aef27042bb80051d5d15de47b80d70dc619f42bb84568eb73c24037471b85920c845f38ee10b322aec2e48e208aef11dc263426180de083c18f8577059a0cec82c826101ee1304085818b00e239922bbc5770c3a187c03784c102163db476085988aef01bc130c4c10216062c4ad8efd01e60544038c4c31ed901be2bb80eb041e01bc19582c9032201c472a8467091e098438d473f8b72333a38dc85510a61f0c4258a4b10990986107832706720834130875b1f3207ac356d00d0b3101c62bb845d041e01bc19582bb05920c9c151820d0d5a1c6c2478ee900e20982356c875108220a43e485e110e515de0c8806f134e083c193833912a6064404980531e7e1cfa037c2a3041e01bc0c7857708ba03fc07b82391f7d16ee2dd862b199d15de10681910d5a024c77e905912a215dc0f94239891e4152037c12b0322083c43e84e11caa3bc47c6846714d625a40a6814508ba03fc6d4905d059a083c191809700f60e446cb820d0b26023c677823906b217041ad835709f613f427f800d201207ac2068f7500de2c4211cc09700f6365c0178eff046a25ac20482391f3216aa82ec2bb0626179282dce670c86157243ec87d01fe25766d48f6c90fb21f44ae895b01ae0644028805301e641647eb867d08ae131423b887b1ed9257647b800520b2256e0c8895d12b541660c88f6181263bf439f487d841e0b241918f6117ce21f48208abaa0af14d46344f618322024c7b05055907611c4427496b97c2025c017896b1dfd179642a882f109a20942f2884a90fb062c2cc857f012e21f453a4f2982b210b421789b6981b16646768a5897cf165c30a89a2951b0ecc4234a7596a6211a38dc4711046210c4228f290f811ab63fc8a8c87f72f841e584e905e501be53a8be700b201bc356871b07f60e840e981c71819414e24d8868a0a306fc00789eca0732fbc0e48c5ca06f25fc239502582a605540148e9ca0432bf40e98caa9dcf3a14773501b98221da280ccbe1143125be17380af04850486090896e96c70e6c5b14cfd80a2014c77e81a502a603cc07a80e119fa189a80ac27b0f7a090a807c7f91f61402e3fc8e2a99072bac0e98c829f7f2f847df44018a1a10042a24a8d832237bc0818e85134d247619583270feb08bc54644a1877a247424e87f4877b12841de4c85990a0c9a804c1bf17c20112802c38310f53fbe5f881c918d5306e0e28c1a80d701ac74e8123064d01e60d180789fc316141bc4fd59e7e25427e1d00113453ef619c817a9f5f268433248ff9dd223fa340c6810b313ea64f485989eff0c9c195822f05e53df61cf8b628e3b255c1d9871c9ec3039c27b4f518e1237e27a4cf230c450fe61cf83f89e8709142ea4f41805a3bfa4bbc05101ce05ec3a3806512ed3cfe0288efd1e7b25fc1934f3389f6140c2e84ef3872e11fc1e74a0d80ce04841cb47158a8e37a47368a0d13961a122d2c3b10b4a36ea1fcc3d307f21c543a6426186560c9c1308d309dc7197419343899dba0e2427890170b46189276ecd0d002a028c0824b478d0a15945a34ebb876637e275ac6910d553abe0238344968f0cec2838a6709f20a6a388c711168d3a4607180a3005a05ec0258e7d80ca0052645ca07202a1b82388c3ad1915121606a833b0bee34543888345016205a422d8485081d36265658a1f09ba06f2272c4e51b11399e29785f89cc73bfc27b4e518b4613e413d4e339a3e4042712ca670539386e5338e809c030cdc2028d910cba26426fec9a30645021e0b18171010e0424082802900a937de1e784b11e9d36067028eb91b01376e0c983371b06372c6c045698ad2141a6e6c06503d93726736801510d61ba26d8ce231de536b62a389a308c60c9a6d1c5a30bad18fe179863b0c7d364628d85a30ba52f7e5378bde8ed716f43b54d818a661afa6b7c0c71cf935ae11783269acb19e43124d478a62403a51dca3b0e8d34fe8008620838738f431185ed038534962b28d249a7702ac4e94d318c823cca694cb8d0d09349e70282f29a4b0b7c0f44d0f8b561032679c3831a3d011e02383d702f532167f7864298d3001c1b94c6380260232623c5a30bae13ec2fc4c33808a06ea435c67105b60a8239cc86b074517862f0873897a3197c1a24bc194ce0d125c6c67105b60a7254cc327032e0c82546c2bb1d012a2e26e81c08d1310d446c466d91b210e470845f3929a17cc28344d1830a1a2433684d0950f26847b5463f8c7e141a11cc23905e619042044a558a02295253fc4771e9d29ee056840c93af13344eb83c894f329e421a843718dd29e66348439190929de2198ba894e710e421b8cc494df10bc218842b199929b629a837094cf17d42f8850694c70cf40ef82dd1a1a05ea530c65d0689295e3d38a568ac7158c1a24a5787e61eca52ac5050bf12946346868f120d29263088344948b06243da4a418bf20d1251fc4f91a0928f616e832094770b740bd4a358c2e0d12517c5b10c85))) (q (q (ReplayFast.packedGroup 6 0x2b3424784ef03b21d5438482b3056a0adc40942b3a0163c7c3da415b832201bc0008389024208e42a08081041e08340ad80d51d7237bc78f845d203201ec03e8e791cda2b343b785dd05662d0c1d883b9039e2a8a159c817107a217415987c482b701bc000838902421504040820f041a37a41568acd0ff22dec6f783b908ba202441e885d02b6209a3dacb7b159a1cf4271c0211b7504861c48081000201bc107820d012a024c78b8e7512fa1d6c27187b50ef204823dac20f00de0254049820d1cea25f43ad832b031e04823adc9511eae387a271c2ad0f810e26000806f07122b2c50f8191041e0834271900901aa3ae427d85010a0616042fa8e851c4a261c3e3438981020004037820f041a024c0288053143e21041568f0b07121d6c2cc87790cf227a442187b515321f3479c47b583223bf426187b4908711744f24841841a035426785988eb70004040806f041e08341568f0b1d2e2a347588fee87130834785820f055a287c029805101260644191818b0f9a1b8c77888f71e7107de717832a810301bc04081f704720e242a48597041e402c30b8dad0c263fca30bc191029a02f447443899f1a257211cc1f3038a1d6a0fbc081000201bc10781f70472165c30b82d50eba0e220fbc20f010201bc0008f8d03ee0ce4191832102163db20fbcf8d0a8e15242cb861708c627ac0fb4617841a39d40d7805300a2024c04a85490b2e083c79f832308e605ec65f8fc31dba34ec0f28dae84730ce41918321098615b2040c00100de083450f81910c2e2b2c04085ed1c6e188c2d48f57008a08e230bc0530126083c55c85990c46189c2bf858108e6268479f4081841a020211ccd9d0b3102063498d888003020403780011e2e3c7c8054001800201bc30b400180020204037820d012a024c73a83c9047207d441fc95100ce3bea11cc0810002014c028820d012601342a0820f04721f340eb8ef9031e0c9a3e6c339206d08e67788121841a083c2a0823880030204000806f041e08340c881210f9a0cec06a8eb91bde031c05f8eff20311f3645587cc9033071456247cd9bd21cf456683b1108d04860c88001010240342a0806f041e08340498e7500a2014c3e68e1f12a21dbc1338efd024217747568b5308ba20f442e87c5056e3eb23e6c20d1cea083c45587c19686202441381a317e22a34595476b9ea21d523adc1f3038e250239ecda515c11ba66ba8c7c8103020437480811e12083c04a809300a63f52374cf09041e2ae406a89491239020603780810c2f064480584e5818e02fc73044e39596287c5f08c3283b3210c70488728103020434080e900a601440498095041e05ec81b8efd153216620c5ce9d1e790206000806f1fe608347858093012a3c24778820f00a63cfc04088f711563ce2040c6810dc50006037820f041a02042cb85490a8e000419d85ed1b5a062c19d81d920121fe462041d99ce606ba000c0810b2e01bc00083150b960b5433181d909c61d746cb85cb1e2e03d40f98fd3065a071437344e38b963fcc4b0838883b3000404082d50b2e1504037820f041a07643ae8f8d1b2e08e602681d683b3172c16a8663063e0c542cb8ef112c23fcc77b81910126014c76e80130e8609e40708fc480033e3404085490b2e0914037820f011e08e430989a3064e04ac2718399018a403c0498e2700a63cfc23981d902b2000435986cb12f1138e11c8469041e02042cb82390c26268c193818b0a8e01bc06284e30ff20402271c87903ed08e6040806f041e08e4271832706723fcc1c4cf171dee06442cb809300a60e22271cef70322165c062900f020a024c0298f1702e60e261c483c883af20ec403884f03ae2092130c1cf038a2b2211cc0810a8e01bc0c88ef714520dcc0fbce0f1ed9020603785990afe16042e28f6a80ef17dc236406f84c201bc10782390c2e01dc2cb808106420b342fb8510810301dc2a080810c2e119c11c845d0546083c10682bb09ca138c82a40778102185c233823901d603fc0c8845d04c201bc151820f041a1d6c19082cd0bee166467683bb0b02358c03b89b51eda2f846e8903f079d01de247866103ee01dc7b6461784720204130806f0546185c374471b9076214c7d687c28dd3083c2368a7110761f0c40a8179109918766f68c111a6101de79a88190f9a01dc3e08b51107d185e11c808101fe01bc0cb82bb0eb625f473386171caa365c5e84617847211b404044e59082202c414887302b7068c0ad44e389c620ec4298f2f104913760d081bd07f707cc26e423981021174130806f0546083c7c682c90c2e18741908511047226d2040cef104c201bc151820f041a1c6c0408321059a0ce431b887d09ca15042ae85dd0bee0a3437483fb091e12dc39e81f70f9a1dac4208fad0f911dae03b876b0f811cf639e87cd08ca206642087c902f221a23e6c8430f9a05e4436473d9032118444a46e981aa0ce40c8809300a2014c4bb817b02463722272c0d5041e0c8431b8191041a16646768d630dd21394081873d11d3025c7a083ce8e7b12dc065800b005a1cf243ec20f00de098438d8081059a0c8431b83391de20a8c43e855d0b3a17dc2a888f70a3608e4331487d9de215de6768f6c89cb024c1bc84e48103083c03782610e3606440cb826d04de0aec3ad80810aee3cd443e856d12a521f67788005201a) (ReplayFast.packedGroup 6 0x20ea064c6b70322011436781be818309e418a82428103019c1c84079808a06fa039c47909890006107883b00e63bc400082f5010201e438a80730182000417a8ef1010201e47c6820f041a3c2480684511f9d030600082f500e63bc404081ad00f301e40648be0810301cc778846708ba3e34000820f041a22ac06084c101021a4a064c19100a2014c07a81a4810301cc10680011de23e3422e8467041e22ac06080810a8221a2060c1ad14e2030434887c302fe0ccc37d872b104a212c067884c81832034433882b10da068c37680ce8103064400082f50f761a040604079832225440498ee680e7083c41d800105ea083c1068081019215042cb823500e6075c0ac80790c6e139411c810b0ad9139640e82f7106901e60eb82f50cce19942478471101601e4232c5a31d5101ce11a80c90a8202040c8800105ea083c106900d02b2119408580c50f763484455856d101621cc414807310c1119617a884f047222ac15b883708a308bc3fe4239830e11c424785a48193020400082f502b208d422881d70472020422881d7046a056400082f5021603243354073834601cc36e8a1a8473032411c44519e12056211ac081033b213c232885282b300040ac81ad01020004107820d033a18140ebc2b1056e22520cec0810322000417a820f0f76031469088ab033a21d417d87bd1069067617a8471091e075a0acc001035a117400082f50d2606443dd80c51f26040a040c00105ea02042cb85490a8e08d432282d508a21a143328faf0e3a186c1fe855714463c640ac8815033a0ec46b04235800206b4040859700020bd4107820d0c2e08d430282b10e3a207c2f682fb1346204211ac7bb0e350206000808105ea08d42728715902a0c0c3e144e585922852040c23500020bd438a871b01021d5416184e48eab042c00082f50cd6032438ec2b10556203a335c81d05ee20d46f28f6c8103000417a87150e3608d4085820d08ba19ac04082b1102902064278807104a21246c281a3010108d6000820f041a06b40c882f50e2a185c38d860505460ac4155881f101e0bec71b8eb901aa204411a80c31cc51c6e16480c51f263ec2302c2f50c0a21d440f84711ef220b42478e7f0fe5181618286051039185e17a845d0c2e1a4a38ac191012633f2349c855060a205230bc7bb018a40ea2d2c2f50cce19a431b85b71f8220da2b6c471091e3db42b681d68193032423844e59572188c1fcc5c30b920ace71085988193123c0644239903a0c0c3e440c98d26199a060c7f917c2025c0a7864900f6030406480148453375c0e98ad683af2f8478041ad90aa0c1c3e1415b860a0c0c3e74079867607cc0d18828800b177c34883431aae06b2000c001041a01e40c88229000a0a14736807d012d02563268af2800b001403c822904720644000820d0b262b7c62f8095038e2fbc78f8d80812b2b7c628801b0a260ec46dd87071aba35a46b882b280f3075c1078fe7000a00040ad8f1718a2009c62f851316862ce41068e75012602541078593011e1694423871d07a20f242708079107e25440578e1e8567307c2748c5483af0014000820d0452165c0eb819104720acc1428de91cda36042f68e370012003c008807d13461bcc0628714850b073c14242b383ae08a42a385490b2e0014000820d0b26023c56f8c5f038e2fbc6f485c70d0a2d1c7078c5320a2307c1fc8c54850b071456141d7841a083c02682290a823e340028e750a92273c0eb427b93da1a12114c15b00020014090415b800a000410686170135048609081d1039e2bfa090cc5d03a62b7a04dd03903a207145ff400582b60a8c107820d0eaa056c420897d0b2e15040c880050546000410781210576026c22e80f704f6119c7548229050a053c15942298ce20a3433288151eea08a213dc0d5067609ec23685f70d62116c2ae8fb9016634e2159c8530e36177c425427b8676165c0c8846d078e001c421409b81aa0cec0c88ef11fea23dc54a83c71a8e284c04d412182b6083c16688410a820014000820d0566139422e80f70242157413d8e0f00f2119c434c8531076201c4128eb5109509ee4be81910a62101413d88430022001c1738242908736a46f5412192fa083c106852f0bf2112c233812089cb00040c88ef11fea23dc2728f049083056c151820f041a1d5400280011fd11d560d085c71c1e1d523e0c439084a32323dacab30ef3071c5bf47758d220d0a0ecc0c7017e0052002c15b03b21dd470780ff201a3c5c04980951de2039c0798005132a05ec4f78b530792211a3bac0ff03b2056c29885510a363c5c00080f31301076607f81d88eab214c41d880710921a4450d8d99068507660ec8e0f02b60004107820d1de201e454a88f7154e185e1bc859883b303fc778820d0b8e024c04a815b00021dd455388f701ce1b8c4ca81d91dbe140c29c8dd3071302b420741d990f6019c77d80b11572374a0adcf8d0586083c106815b03b204842a381911b523e6c04b42b383e6071c4a241d98002083c1068fe90b8e04820adcf8d0586083c106804d02b615040eb415b841a3e341078fa90243383c03c411f823e3bea03cc83b100e20944278079109102066cc8a1a80df11746c988f680030004037820f041a164c0408389024206440ad83992016185c19586450ef21fe404b8def00fa117478f8e6d079e)) (q (ReplayFast.packedGroup 6 0x29c673382db0ab917a62f48a709217242c2884bc3881a1b9a543c65d0fe1242e2bf8581150d23ce47987a507da242a4eec2e513b92f063e18301105d29e64d186f28473156c364415982b208e253bca79173e29dc5d745698ad22a7a5ccc06307291b7667286dc935b26b446545278a4e2b025bdc63706412d166a28956959b32246128c6f15e21c745a24819959a0ec46d2881896572b3439e83b116550306060827c8b43168469946c98a2a1b240cf4b7795e209745584b6b9cce15725b1c5ab08112d5e2d1903c96a3095c1238adc8ae32a542b84b4780120dca59cc373024a010c1c08d1e960f2c1c0924b2b959a1cf43b584ee9533004454c4ac584e6371a35ec17d0d79286e42e82af104d021e6e0808693bb1594321484587f601e20ccc1991fe10a7e808829e8dd339bc10845eb93ba286a19ac65d188e0d12143cb1307c1042648b85c5143d03260b18e12810f042404386e9159606846ea89ab0c4e1a142f58286810f041c08482110dd2084c6e58087034214cc70a80c90d6e086c422804903663fec143c83b109e209442582ab050e0cd2422d007128e38dc5478cbf1361021e08486e91656021c00088451521021e108821b010e2b12595c6e9021208440fd8d77042207f410d854913c20f7c2b38fc31bbd2b162cb820682131ba41098dcb0326360c0848dd50cea2b2a084c1931b2a360c08480d3158a213c22f884a962714c46344ad787c22782422cd650a363e2a374c845033a1ba2422c553108a2b5c711819d1fce1a6256bc19d04c121166ca820b108a23dc1304ac98c72122a562d00704c1078e0f1820690570ad4153882a86631934635418186620602561c64d18cd2aae1f080891cd9297e2ce850684c309847f1429f8cfe0db452f8539053d2a9e2c78aa694e317ac1b946e98dd207445384aa78116081a551c2070421162678e83c883c308440f0858885ff07e417f4a99801e04a40224a918422086c03f8206951b0a6c6f44a8b885a10bc5d74a81975631ac21c8c868a9b146c2a649178ac215941fe432d922e0cb253fc2e3025115c62b8845894e7082c2e34a71839e2c4a537ca6904352996644825d04a22eb42ed8c36949707841084a37848e095c624480983fa3e6210fc827106220240d1821f17d528ce7f68af081b303646204a1f8c1a287a514c1410089288e229876288ab00043c644539a6a342422984550a7615c250fc4630b463faa109c3370425193e575864f15dd286e62c825b190123560558240917f27cc1ed48af915e235219ec2f7060a22fa109c33d0423084c10841b58bda06d24b3ccf1143610ac4b34a1b99e22ddc5e2499f8b46267a20dcbc3179e106c5ec4427884e1bda50bcddf07bd06d65b081b4942b0f3c1e4847d137125de4bb837294270ffc6ee49e99bee0f221dbcc9b08a22d3a1d7c3af076d24b61fa892c876f0edc66583b916ad162671c858893cb14046fd8588836b06d423149a7842239bc10d499f8c862922109c0010425261e1d98b62813f310c65e8cb5013e30aa4bbcdc50a6925d620383de91b339f40bd472d981a0f220a5c14b028a05ea2ffc65d0b39107e27d872c815702ac2ff43338666236421b841e92df19f4311454390a6150c428496b9756093c61a41b5836a14fa4b4c563071d18163028d14849b3504282824c92c334042d480af815e02ac7de823c92bf22542a1889292bb158c1ca495b8b3a363a4a9c9a1099125263a585a28ac7157c2b147a9a03626323d3c7a70f5124564dc8a590d091eae2ad89f48f4f1e9c3d583ed1229251e3428a8a91d323a42744945835a20ea4a1c33b1781250676c86ec924f2dac0978bd88a97152c1a249218a0213f428289428beb17d473949138a0213f42a748e99db20292469c27d1ad609e23d4c7a912260fbc49046218ce2188245ec407209624ea352c6a50d3d22b67e388e2912f0f2453f83ce90fb106c66d47ed8fda1faa43dc307115921ce3268c8e90db27cc1f0486991ce150c47248679b8a0fea40fcca9177210dc6524259903e09641258b98903f30fc1278bba8f7f1efc40f83011021218612d864c908b39d46ed43758a160dd2421c4ad1ef521062308bfc8573126c15c4837859228a238ec3bf0e391b960c486e48eff10c4539417382e634ea35cc51501991a260cc86b88b0f159c344418183021dfa1f1c58707c520d62d489468d9f0cf4367482d81aa2522406c5b112dd202e23b83c309fa0e5400984ff081d0fee0d083fa8ffb14ec1a247bb84ba3c3a3aac30914c91c762ad8a908e37127452546bd85fa1af2058c0b120451c560c48fdc8df7096412d8bae8ddb0e6450b4427884e1bb237bc6f714de257a37bccc5199210dc5e146938d262e7c20c8c648ddb10b45ef46dd998e0ed46624693882a10bc5d2468980d23a62340cef3079119b613c892704f919ae73c8a248c2f36c42a841d78c2e075c15a88d28c2f075c443441f883e1a2466146058b663d643be45ff815e05ea2f9cc6718e22cfc63f8b5f18e516965558e951ae113c62a384f1146d15b600981230bfd15a657083bf15dd08ae348822a89cb28cc5dc824f1875130617c88bc88f338842b44451875a267a199ce110cda38c446c42398faa22141838896846b075c41d420f8be60d12106c2d509b1056e41686f682b3056c7c3884482171f0c42a884f1eb6) (ReplayFast.packedGroup 6 0x221c17d88828df72cac37d89fc875700841d54185830a1e02595c25504a6095c5df4b1d95e22b842108ae6925719e44954b19815608ea4edcb5513b62ee250dcd1f07ba162c1b948939436224a58ac03d204d1ec61ef85c70f612c2e20c843119452b3611f8248828f051c0a0803a94e305ac1f08a0c94b702141f04a57867208ea514c015010a33ca4ddc403029d17be2f78ec285e308ec2d882f089572c542108b0a893b296c67b83f507e21e7a24cc4990fc612744704499893212ac3f441b383660b32496c77b0d06318c065488184c6412a1f2ccf5115a0fc41f244a1851226ea17cc881110a0be43ea43bd877a12823d8c3dd07b602246ce47a78f4e295c3d8487b82d6058c0a744c1834206ec0f98a290ef5104e173822d02f50c0620984c110f60b3c18084128f673b4458e47b1925a1ec41f387b294c72c640e38c16810b02147cb42f785ee1f6252dccf911c921ce0558742813f21cc326809e84b7096c7f445af8fde11843f341778b5e05dc82b847b0e3d286e3c683f71121282e08189e98292050c0bd49bd91261e341fa8888934b09241f5499985f6333a1d0ccb907422d624a7c5b11db50b9e0bd82e711a9243e3d283f5121d219e43381be84b7092c12d8add083b074c6264415883a1052260c4c111a121f63268c90883b325c43e8433083921f664b887d19911fee0c4894e841f035c1078456882b296c65b8ccd082a3372250c4a1093212ac3fd480d937a2032107c6710cf2083a4b1cd05047e0344081494f82aa37843e348d991b230f2406c1bd186620341fd474b847a1d2c3e548d984b6092c625485790ae096c1258c4890af32a41288c3a908319c433c867d041d02be057823e90333b646848aa6883b107465e47eb9cf237d23f2c9990add1bb60de83fb0c6e1bb239ec4fb0a02140c3e38e1a8ddb06840f981bd037630cc1fd800f0022269236dc1411c090cbe1978cc117a610845e3406f80de2b2a2f2c30d20910f062b282e507821d0a037c06f0a8e152404386130426157431c88630b2e268c234845d035e17922ffc597134511f6413885710621ca442c44499c720842203c189078b38140a8417782d605dc82b4337938240d210fc21f11550b7e3f583ed0fc90abe2648332850f0abc412406f80de2b2a130c213143108ae2ff8404843f299c3b741258a621012085c7e3045622c2037c21f00de12fc741800102160494130828702ca08d45a142878b2e0cdc6df831117a225f43e38e1f1ccd09de5a9816484c3087c08585d517de2064423416591861e5c47388df10822222092c21f00de12fc0ca8e830b2e19bc0808277024a0594259802f05a61b6c1c7850504c10596085859700de19bc23281951d72087c4158bee827f3dd42bd41258b2e19bc0378e83032a09dc10f86ed108d042e2cb813f1bce059403784bf027e12cc6f38e83032a370408580e50b2e087c203821304221cf41ef8124827f165c0378e83032a370425f810b043e03142658287027e084c4be82111b7e099c70f8e670aba11f453a4287842640347218a1900ca049c0f6410b8b2e19bc75c810101a2042c5ab865b0b46098213bce050e920a1a130c66f1d722daa10fc06f097e12c477c818f0002087c05b82610f86215442688150f12344c4294261843e01bc741859704c204fc13b8e1f04ce36fc10842778b2e01bc741821f04c204fc25f84b11df20f12130c3c91b82065416f8260843f087c0378ef9032a3a0c2cb866f1d7204045ab80d1021620aa10fc06f1df2063c0ca8e830b2e164c10f833b1d722d5c46c806f032a087c75c8e1f04ce09da10fc06f1df2063c7418593043e11242ea88d98ef63c4456683c913d23b642744449843e0f2403784bf09623be40ca8e830b2e09dc16f813f078b0844109900d12fa24dc82d42df818e13a46ef894f14c509de0378dc1032a3a0c2cb8dbf02ca09861e489e909d2377c03489631db20f1413b8b12843f0f2403784bf09623be40ca8e830b2e164c70287490cde040458983e116ae03447a78acd0217165c13e827909f229c4121406f85be042c10f806f04c21124236867f055a2d0c4234449843e042c03782610b2e112423681650002278405d8d511add235e03088d68893042c7e642df8216087c03783cf04c2123c236867f10a62fdc82a4165842204fe5058206821706240b28163043e165c043821112fa03c4103813f02160c841958f3b05be144470f8e67055a1124373410b827e165c0b1821f0422081c0c488d9046a021c22e80010216199431b8ddf07be278246cc16508c904fe2cb8163043e0844103808701e206240b2800111b20b7c1088001027e377c1ef83c9203d0b7e202859d05be3b8a46cc0f102c609f4202853115ad1cf64a780bf018e012c46c8206843f021c39e821f1056087c6f386d9000220644f08d87143520ae4158895055e203a10fc087043e1cf633f846c843f021c1059047066e165c5958b430e7a38045f783110f96087c40b473d848a1cf2595c59317e219145954bf192fa064c105904717e23f341e483cf09d2053419484c90bb634c25f8c0010db20f241e784c906fe27825f7cb430d4228ca5f5c0a70de52f7e69884e90bc51cf6326873c8af315e44234bcf86e631a40078128959b3dd45664bc587622ef21e2c97d0a36174420284bd1d1614c41e290131f75))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26540558f170c3207544899045074208248248e75035e19b4194845b12960cc44da447f8dce11f60e28b8088b711ac234845d141a0f24263847c87430664040846b00a6014400082111db20a1a055c19904260204074899508d603fc05583a12092116c7a2885a88fb0f3c1d783bd08f9116e0008f6b0c4627ac819893e8743066402980510f9a0204235846901fe000410883a11db224fa1d0cceb19b22102055c1990426020423480e9132a014c02887cd08e603fc22e8f2306b60d7c0558f6b09f613f445b887914e20f2c198c48f0e510a1e506818b87920f92096c6fb102902ae0cc808108d611a407a80ff00a60144791835b06be281c7b584fb09fa13fc43c8a710796132434286650cda11fa040c12d0002066407480ff00a601440c8809304261f344ca8081041236fc77a84670e3e150c2a980f501fe02ac19786610baa219c294824504d2387c4298287066102ae17a846706b63a9c429884d0f86212c38d88548103066409684670002150c029805101261f341088191042603a44ca871f08e6154c07a80ff01561a24040818b07420cbc2ea8f330a5209d46fd884716d60f221d0cf230f7e1bec17c8906810300042a185531df2395475880808157066409684670002150c029805101261f341088191042603a44ca871f08e6154c07a80ff0742062c22d832f0baa09d40558a550b5224ac121445b8332084c049847300a2014c09680e9132a08441d0818b0f9a03d407f819106be1f3c3df84ff11aa0a621d0c0010a86154c77c8e551d6217c4040c0810742211a157c08116a504b6000819901fe03a4236845b0a86117407a860500a6014404987cd025a084c0c889950aa6192c15788f911fe132442f42af855e20ac540464b88e6014c02887cd0002150c07f80e908da116c302855301ea0644791835f09fe19b44158b1912d62052096c5430aa60844455884116822eac46687ed1dd604b4098812f1e5e1f1222dc0931e1a01444ca864b03823424281853b0712116a325cf0d0322352432580ab107e3e3a47cc3510cc2216e1e788f8855f09e46f38fb9055d210650b88188f9f0664029805101261f34109847301ea03fc0c880011e460d7c27f866d08fe02bc5fe4389832226541c4464b8c96352235fc6bf094a128c3e748239ebe09f2210cc5718c2108462847c9903208423dfc27d04ea147c4e846bf90ea12b43e441998d7e11ac000855303221afc3fc819908d6025c03f807d00f638ac1088dbf1dea2b146b780010a86214c40a82b50b7a321a35fc1990ff238ac35f8f1f0322025c03f807b1b4e365c00087bf10b628541e4895b0eb91efe3df86bf8322066441186bf10b6025c03f807b1b4e365c5f08a15108a2b2a35fc1910ff2025c03f807d00f638ac6cb8be1159600b478e8d6d09f638dc35f48238322216c0c8809700fe01f403d81990ff238ac6d38d9717c2208c27d85010a06162478e8a15079e26144204823832201e456547bf8002154a3d5c0e5014628644cd874683e706840f98eb91c0a1afa3a5cb171905181633f81af08d90ac615882a71045065e0008de7032e2a420e5c4fb039516463028d488333064400080f7042629447fc846708d63d3404b895d03320b1415f8ef50b221d2c72082030a0214142b28a408b2317544a485d70cb613ec2c88a408e9706444ae82bf06960b14000874b0a86211c294835906b613fc006823f049220523a5c1990322257415f809700fa06ec1a582c517c23fe410983991d4e1d2c17582490f7e3fa23a5ccef0002023c3a582cf16362a743d58abe94a300040c88da7127d21fe03282e316122352394c82f104a212c394884c908311b4536884108b51d6e15f8e1f0ede16b43ad835090ef3eac3ee46ab912a257c43f888d10ee05d452886aa97fb154c1568bfd0a8625aa5fec55312be0be462e492b92561dba5e0cbc110a92fde049847294cb286c034881890b7000442d4a2b838a301247cc3af108d11fe08f832085fb0bf47f4408188fe0202388c763040e2a9c7d043a78e220e9a42dcda707c9048e31484ff020a034406b80d5047e0ab434c812314ca28ac2ca88f910b52dae118883e946f18a447b83eb146e3ff242fc85f0dd529fe1a5821094ab019453f445196e233a42288cd692bb025c03f821085e30bc44b1490796d632ca457c6770cc9217e0e28c148247257c0ba8c7c823f048c08f485b9fca241a418c11918ea29544ae40b582e202d404248299afa0a34825433d867a22ba3e2c82308e220a23c5c85f0f8a1e2c418818110b5295e42b8d0513b5274e52b89d297e3388410a4bef902611c440e4b6f858a086a59acb6f04a22cd20dcc1b91dd91ff60de85371b8a1ff25e3cab3177f074c5dd4b6b9776109465049879952327c2128bb88757255c1d983aa8743261c1d04b17839e074458b4b5980c621b25aac5491f8519be73a866e884f1174213496788ba259a1bac3b906e92cae1878e8e83c7020c0f149fd86223c6a101c5610405121e033848680d7003c035497581e63a4239cc3990e7125be4b78c8a907f064441f466f8cde3602023c67d008d176e37d85db1861226674e8152910f20241a24883814e176c4a7823a8f03335480a43c187820d122f8c975154d02b67dc8409081e1ac40ff80ac8827163c04584128407080c720429b8a0617c414d42fb9132) (ReplayFast.packedGroup 6 0x19627c89dd0689014e79a89b90cc50146109805300ca064400081d51226154c48d807d00a23c5c77e8097018201ec33d86e302f62544512904501a238b405587bd06320c7c121821104f23b6428d85c51f1616745488c85128222b2055c06500fa014c0008efd00a2025c060807b0cf628940c886e3015501ee032819102e201ec73c8104812f019403e8efd17ed01f6000805300ca06443fc809717c2192403d807d1e9a1faa04fc14106f501f6032807b00fa39e473b407f92923faa029c09f00a6014403281910216038405e807f204a0504049867a8217027c029805100ca064400081a502160c6404982111dfa28b423989510dc629946de893e8217027c028819100ca014c06080010216389c7918eb109fe063c77e8fd70786024c23989510dc6286c0578a368217027c028819100ca014c0d280c10126042c77e8fd708e625440bd86e30cc236f40688803139a07041408b651fbe0a9c412410b813e024c0c880c10002042c082862901a2035c06a811f04120d4208fc10501aa18a415683868217027c0328efd08e5030604f81911ec20192056c1b30421027e0328191012e1fe403d807d0fd601940c8809700f62f8403e845b0cd5020610882bf037901fe77f89e880d713ec0f94065842601ac03f809f00a6014404080ad0cf60194000855303aa07dc8228ed912263bc478b8286815b01ac032809f010201fc000855303aa07dc8228ed9032229ec7788f1700a601445218e2d015a3b743b4851b1f16081c034818a815b019404f80810002154c0c88a4300d601fc0ea81f7208a3b6477880e71e6e27c430d86cf015e047c19089a480d7019404081910002027c02880531e2e39d40ea85531de201ac05680e1042241240498a3b03ee26540bd86831dba065c2648067075e0f3c50d88ac815b019404f806b0102064408280d7208a00040298d0d01a205c473a8553035e3bc448981d51e2e014410890490156379c2f281e90486199413c83af079e146c43688ac8157075453d8f17077a1da2035c065000201aa04fc081010e019400081911e6e2572035cf37042101960408191098e01440298389015601fc76e806501c21ee41ef854280cb02ac03f8191098e0144029808107123b740328eb104123c8c71384ff0026000408280d701aa299404f827d0182279c03583c3209a24fa04fc08103220004778812280cb06442638051015601fc029808107123b740f282450412078c070867b132a1ee408f80651f9e027c77886290b9609cc33288ff074621f204fc081098e078c07080ab00fe0644028805307123b743dc83df041e19ec032811f132a02dc0f28209048a042c30580ad1a2a0b4c139826b1a5623dc596809e85a702040008ef11f961682085c8ab167a0f2408541e3815607941048191098e014403f805301020e2476e80130002041475680d714ca33ac17b8ef11356375431485cb139a078c6a689e505a6199424483cf071d078e29f81e30b890bde45585f507c907960c884c700a202ac03f805301020e2476e8683020a05a406a820908363754314896103ca0bdc33a809a883702040c8810501aa035c0098001055a17d41c3c10501ae406c23a40ab898e014c04083870836038405f80ab1d62389c27d8e731dfe3bec4ca867b00ce01941e58211032e2d6a055c41b070e0e240408211015618a4139904881570e1c26380810422379c276841b012619ec05f80e1048a00040478efb132a019c26483cb074602aa20dc3870712131c0408191020a3ab4068841b1c4e3c8c27f827d04f2090c18682108837131c1c3819101023ab47858389020a035c068817100a6014476e841b1de2375431485cb139a08442f2904905022d944b38f451dca199220dcead1e16041406b80d107ca2734325828109da23dc5b243e5a03609e21c3c4c70712014c0288081032200041f28105070e05a40b880d701aa3ac47138f2309f613fc63480af1dba084455684ed146d0f9626380530322024c3414387898e0e24029805101020644082816902e2034406b80d51e163b7420d8ef11356375431489cd12c208448249057129600041408b6512ce3d141f28bdf1dca0e1a20dc0810322041406a80d701a205c4000821106a313b435588f70f5217544e6896106a219844c1841a8ccb13241c384cc8c97041475680d7115617d64e682818d260a0224cc2990bea3a02085c8c311ce126408544759502257c7fe8a8b08e90e866e6820687130204263838901ce0e8436782bb023e192a1d0c389058a08421c4c4c707120e8404080e70d9e047c161864b9082150e7788529800224fa1d0c4c701ce0e24367811f021a02041048fcf1de21f0c40a88531e8e213a1c4c389059608421c4c4c701e602040c880010a5205ac10882bf09da047c58c83a0841f3b7c27d8ceb1dbe14042818389041d14a6263819101ce263a263c081032200044ae8da709da24fa22dc34b12b9114672089590e8d07de06b8389113907960b4832b064207dc2e486272002079476e43bd8aa60754306851b1fd63e2c53042f782b237c417b43a18a8620540ce8bda86073adc0588e5e85f33b844b142f785f221dc18182f6866313ec78e41ef80ca08b42b281ee83330dbc1b680091f1102ae1de886908a102060cc8093010211a40cc80f501d203fc029805108ba000410984730f9a)) (q (ReplayFast.packedGroup 6 0x1e14082803b0596185417689a30b061614046cd3d01190346030807300fe03440838be700fe01cc068811f020d034603980d300fe03440c48a430236039c5478d6505d605cc17942eb80e601fc06880e705d60c3c6b2806100a2086c5258b5485d7039c5b940d381a201fc18982c904f9034603f81890f7a018403f818900e6186c0828107148605c428d811b067201444b0858d00ae200c2ec863f143e075469e858503d5018603980611356166403f886f05d90186039811b01a2039c3c280d300c2188417982ef03bf07ec53f406181a601fc06880e70f0a046c19c8611144a01841798fd1023d0186030841a81a701cc069850509fe16a469f40d3831201fc068805100e6290c1648197047d03461648073031201fc52180d105f21632068c07300fe413c06880d31cee0b2c16481891486046c0ef883505d60bcc339880303822a8a175c11f059608440fe859883bf0b2c028821b00e62aea08fc2cb05d901fe05e80c300fe0b2c07184490f09016e1d68d7100b63cb2057c0610406047c26c407f818602f4039811b067206240a7800f07b20e2403f81af0bda39d4313407f8672046c1ec867b015e062403980bd0186053c67d8b2b010a003c1c481df1bc60314175848d151e32fc03f448d8ada36bc2d485ad0c490f66039808685d718a46ea8dd10ad9077e0c48339023601cc05e80c3029e02bc0308a45010d053e27a8fda815f031405e807302360534824814f015e07dc10b814d0186031405e811b0672062471c81df13763f6a10bc051042d07de08d888305d5053e06180bd00e6046c19c818900a206bc67f8951008a38e40428a271cea375476d40af815e0bbc6818972815f32fc6ea407383ee11ac0288073017a046c19c8a190186021480f407383ee11a4235811b0672062430e87eb00e61ffc057858d098a19042f18bdf071a357c76c87f1146a011c31140af83ee11ac3ff81890fd612340a784c50c8211a403985e307c63b6430e811b06720f6405782c301aa3ae4267868487b313fc2d484f9143a0f643a940af867207dc23587ff03121fac246814f098a190423480730bc623a47fb83e30c3a02bc11f83d9001a1fc451a835b0a4228720a7c11b062e053a246c7ff03ee11a4235811b0672062424684c50c6e415a246c7eb08d2046c0c4833918d2162c2818763035e11ac0fb80730c8212343f88a35015e0c4c13e47ff83121fe608d815080e7046c19c8c110b1a01cc29f840b081a19046988e690a0631a4474407398220ce403984c508ee0bcc1ef83db18d2001c2808e4114350f6e1ed820307b91fae0fb846b1ed9187602887eb0bfe086a0fbc1f7061e0bb437485ff8c2617fa0fbc1891812046c19c80bd0186286404287ff097207dc3ff84c308d2030c08d8339143202f471c80850c3a031407b818916ba220c0d787f900f107de7a781f709fa16223ffc4690186046c19c8a19017a38e40428a4f0c3b05341e5806309d218741cb83cf09fa3c723fcc8031c79064669e81908fdb07447f741c3859601440d78e370ca200f433781c30b52065c12047eb8596304a0b6c16902da28ea3e7c34b010d1f36578825115b11f16125864c8f7f007c4c9429b8ab6352c6b4423384660a6a001c0030062350a3d5c67107f6062a22fc28d13a5110622f83ff0922110471a47a982c639c23b4cdc111ed1ca609787c28ceb154c711806e883b19d4626841d03922fb233ac41d17da19d40e38adc8ceb19d420e8bed038a03cc61c46eb80a21bc233ac41d17da2e6c33a8add1e2e31142178c4901fe071461c4675883a071c5f6441d883a07e460e81f1189e145433a8add007a01448138c45166e1b4e5a2874e8d9f14742a84675966e1b3c33a8c4c8d9f313c20e81f9183a07c459b86898e9e345c3a88374883b084420e8add1ce63c2c27d8501057e386a20ec68908391aae2f686228d131a2459b469380a20852344ce7515ba19d63448675039e30e2344cc4f03e207e460c8c1c8ceb14cc040405580a20152049c093123d199602290068c97146c30c85a120790096012864980422ca20abc3450fe23aac0ab46318cfe171c03a45f596c23e8a2e2c669115e27a22d0c65b0b46297a2c7cab5038e2e022a1cdd311ed14fe00680111fad131e31b8d2e892f0d641ad84fb168d122628e803280a73aac029447596c2085a22dcf151bfe18c4331444f9d2a3b1214fc29f1a29106e7668203068903367958e9501991056014810487ef1bac0e8885e87cb0c3409443bd881a10521d0c16b02360e821c4c0e10dc9042e0aa810b0f850e1e6bd8ded1d950dee28e85310b56141c2b1844f06e62ce447643518c2a08346fe407d89ee01f219ac8d50482004c0c842f78b1e085a176c05104350ba619a85d483df1d1c17481ef0ac20bb2169c11f068906ae0d587fe8543255460342879d9a221a0eec55b03b9097e1088a7f14d1083e3698e6a8413146c30d855083ef039406180bd031207dc00780610dca1eaa0fbc1ed03d638e43c241e584da22020f1c8e50f2e0fbc46e41b390a21e241fb884e832f00340088054832300e404640b582d602d20c5c2910379048e2b28dcc823f15940f5410b82162c94493410b97722d2c0988ca4818322443ea8885092e223a055c7ef119e240c4108910812f0a2c43f817a80fb2354150407b902a2154412825f105d) (ReplayFast.packedGroup 6 0x2445de843f039e2e7402687b51c92007c01b8bb106d22eec28e809d1716120c4ce8bb4890714cc2418e06813b00d40488bbd077210fc0e78b9d1c92091402687b5003e156c6ec8c19013a0b3c0f884a11725120e109853303f237a449d87ab051218ec124855d1b1910fe36586b3177a36dc5c58515003e227c5da804d006e2ec41b48bbb0a3a073c3da8b9d1c46122430a89c71346377a1b4c541178e00dc5d88051162a07245bf4037977a0da45dd8b230cf61c1c6ae837517161c1434e870b0d9a16541d886e3156600dc01e85131c9215bc27781d1048a07e42798645173a06fc785854509f6140c14485fb0ba609221d2c513074a356c39a4369977a1b8c55980371cea07c401e8a8317162c8c104c5130da500de5bf870916fe08245d9852b006e1c44381870d06d210f426a8bb5087e1b8c55980ff038a2e7221fcbb9087e2edc5de83b10c9a1b5412285a718da3fac4df84830ccd1c460138dbb177908265bf82090e1307245dd420996fe1b8c5598531038a2e7407f82090da91b8e5df804d06a61b8c38487110f6a14cc6c689808e231b8c387c04d010d1c26371801b009a2ef428985930b2e021c1d88dbb0e0e35746b48b8b05a61de2371c01b009a2ef42898bc51b761c1c6ae86e30b26165c0e787b5173a0b4c6b48b8a85a7084c54181f9001e1eac169446584261192371c1cf1e9a2e7236fc43300491b561a989808d8b14743ef46a987a62122352c0511a391a7e1008e6c8d2b01442bc416d842607e46928211069a05b442243c784260f1a19ec583067a294a066c01f0a2a0332347c6c30e4919f6109820305a5113e0c48964849b0f0c12642218a26113c6b4409d93ea088404e467b8a1a255a33bc9190f6e0fa449446498a662a32323c2671ead18fe7c885988c432bf41e18af68c3b210410845e38f823832058c0510de202c4353456d82fe348a218c6f70efe109c21a8ce6826704cc0978b748857207c218842b195d14860288dc1203d135e07f80f91a55013e04880170d521ad463d804e899f0f0c45e44c5851e30ca15ec2bd188112ae281860b03810dae01583d086c30ee42558399076a2dc41b58b67049b202c1b0800b001a09321b5c39906d641045bc436b86d61094593439380c602141c944ab87723df2224c679089110462088a3e82db05ac0b6448d83261d6a181c46706050b9e33b82e688bf19e422f4187808224d20c2c18700a2061219dc51b143d06d619d81b488c703bc4ba44598a261f9222ac51f1b45112633e8c4688373f6425542e78b620b9a19ec531160d042628d810885f70cf417d43ed87ea0fa447743eb99da160c23243e58c6a3eda1ecc89111160fac1f68454878f235c0f543ad831222620c5c39516b20e3a073c31907c90296052868f0d22232a052c9090d2a233a012c02517c602940c58abc804b2f940738bc916520efc326802503a607440e48abd175e2e1c1d68f0b051209241a58216875b039c5e483ad17ca144c59483bf06aa1c0c68b83d8875b039c3248bc88317071c0e78b8703162eba073c0e7014a2af428e8025038e00cc5c340e780a2039c55e8be303922c545c340e783a62f8a012c025157a039c0e78bae81cf039c5f18025157a062c0e38b8681cf00940e98abc804b02945f18025007a07245c34025804a2f2c1e380e6804b02945f1850f0002164c0e4902f170e2f248188b8f075a00945f243ad875a0e6475840e78b2602945f18bc90a4a0d8c28781d103922ebc5c3803d14220eb46fc87050d3a15142fd80ff01ce2f7422c8768875b0eb45e4418b814a2af40c581f103f22e3c5f28c19165109fe28e8e2283172f9420d8a7f0a6606f4144841d04fe39b4008818b014a2af44db85970aba092400c8515033e1b1436586df0e12191c6dd8bd717921474564441b8a6606f4161855287af02444ce43d1807a01521e3c02b00a90e6e10582bf1e1506868238210804b156c01287e4814b3c5c5e483ad1e2e2f245f283d1165202945c38e75206207c45c7874f1ea21b52052c1a100a20f4482280a507360f5c26b8be51e2e2f2428c8027136e0d543268707038a09146ae8baf01f21b8c20d8aa71182159c1058ddf078e2d54166441b8892164c6b4841a88933cdc10c43d1814a0f4478b8bc90a32009c5e58ed91cea0d543528b8687372f9405283df179a0f4478b8bc90a3201446ac8b1f0ea234645578b28814b3c5c5e48519004e20e45e580a5179a0e6c1e983550e061c3468c84d50e9a2e1c8148b8e814b3c5c5e483ad1e2e2f2441c8bcb0a32009c1aa87030e161c1c38686b51aba2f9422480ff17ba118c5c3869f087e2f5c5f28bc90a322ca40528b8f1ad20fbc3df40a5912e0292231cf171792009c28c83550e0e3574028803d15061c3c5c78d690c9a164c38b824888932f9478b8bc9004e14641aa87031a2e11245c38e75007a2a0c0f88b8f0e9e2ca2224c1c5175d106e2748b8e87b307e40f8874f171d0eb61d88be48673091c20e42f982d631d450d42f386e60f82025c04b12fd0bae0b5816302a10b460aa87c280bb3464386803507a601741b342078ec62a9c777871082e7082c433411f85a22fa206dc0db053101ee03d885282073a6c725846281a7086c1088585040d03463f9905310e901fe2378fb880e7412410d40618312014419c811b00e601fc03080d10206))) (q (q (ReplayFast.packedGroup 6 0x179c31240d781ae062422184151b251a4623285988c071a44301856c8eb719a45bd86628ea7002450d47478e8e1d36012824f08391d1e1288ffe8e871d4468b874f1846074c56843eb87d63a5a38fc71f1fdd1cd61d983b116611c7e3f68a2a87d707140e88b2e8427084c1f540b1842602c2262c21309891c6610989f6829f084c0a741038426040a0a3c213028d07be10981ee8e23084c46b42e984260ba20abc21302ad168610985a08127084c049407d842601f2325c2130c950cd610983348ccb084c332428784260a1a228c21308a1027e109809e8e13084c43f470584262c6203cc21300f11bce10988308827084c20946ef84261ff20bbc21302ed152e109854a8dc7084c4f446e1842624b236fc21310e51b561098bea8da7084c5b1422b842608aa365c21316ad1afe1098bce88ab084c22a46b384262112355c21312ed0cee109833a8d4f084c68746a38426235234ec21316251a0e1098a988213084c084467d8426245a0a5c2130295158e10985628ba7084c4b445cd8426251a106c213041916ae1098bd08b47084c634459d84263642239c21308e515d61098a488abb084c619453f8426280229ac21313f501161098044800f084c00344f9842614d227ac21310c5137e10987f089b3084c3e544bb84261eb2245c21309151206109875c88c7084c3a9445f84261d1a227c2130e85100e109894c87fb084c20143c184261c7a1ddc2130de50e9e10985aa873b084c2d1437984261b821a8c2130d4d0d161098682864f084c2ce42d384261572159c21309f100ee109803a8527084c26f428b8426136213dc21307f909b6109839c8147084c051426384260d120bdc21302f508de1008378845b12c425f421d842618d42ce420f92fa40f20efc26b0e31070e21a86de837316f401241b584ae0092085c1711f6903ee42589ff109901ce028807318ee188a039c05118ee084c028862700e617242e18b610d2501ce543807281cf039c16185ed01f6188c2e48e370b5206bc31384690ec606d40859049042103ee10980e7021606bc2f6853303860b5426f8fae81cf06e471b80fb01ce3d2c00680110216412410e80d5035e200c0c38443105e1f0c41d820f10a9070e085904905d906e616185ed0c46084c073810b209203ec0d78e37058638545f5812c81f703ec16185ed0c4606bc08590490bda014470a81c281f738dc11b80e70bb213ec28d81df01f606e20fdc0290e3103ee07380d5035e38dc16185ed1ce6189c0ff868501f60b9a0dcc1df0a3613f427d80e7021641240308159037217b46be895303f5077e0859049035e080410841c39346086a085c21301ce03540d78e370586077c2d48f57021608b40c9895103fe070c5c688448387064c71b87c7038508b671b85a901ce098c30c82c30bda0144030891d1216086a085c2c30bda189c10980e71c6e077c2d48f5700a208b40c9810b1b06029c69e84f4845b38dc0ef85a901ce08b4131c323064209043e38661034d08b62f681df035e14cc71b85a900a2146c28383bb0435077e0ef82c30d5507a6030832283bf06bc07380d51c6e0b0c2f6805103be029c0f482c1040208520f4c2131a522faa0efc0e7035e042c70a821301ce38dc2f6868505b60c8c19086f317a2069e0c4853e821706bc29980d51c6e0b0c0c9866f030e0804173868481cf03540d78e3705860144118810b0326412441b826904ce304445b8e3d125e19bc0c38871162a34f410082930d0a039c2408332821707a42f682c305da077c71b82310c16069c06a81af00a22c142e585cd1c421a141168627020e13c42278b150c7a13244e18967021508b60ef82ed035e07a458286190c16173415941fb8d7e40820f4c2130bda0b0c176859303be38dc11887f50c16069c12281af00a226c406380c50c46189471e8e3f0a92405c78f845d1432388426f8563045a0c041d3863909920f343c541df842638dc13485ed0fea069c0d782c300a2086c311886311b6084419387631db220b478b827b203d06e671b82c30bda069c2358a970c4a1bbc11b8fea824703145b940af8a7606e204bc213031212ec72887808107084c10881fb00a203bc071821b02f6020c26c8be70245020e1098051042207ec07780e303f203dc079809700ca0b3435880af010613dc5058ddf07960e8c0b240af842638742314083859a1ac407b8dc101de22e4806851b01063c6c0ac88f71fe9025e109834b04da077c04b80ef0d46027c51e8950812f084c136834b06a20bb2032c213014e098c22f8097015e0b4c1e084d917d60194145886a815f025c0fe80ae80cb084c13184d917d618dc1098263014e117c2088beb1052019204bc263014e117c077809703d1151655481c71665025e109828b012e235c0fd867c8583084c2cb8a78815f084c1318211015e0b041a7805116322f9c10a41e99a0a10442cb837c8107084c0f681e91b9a020c1ce444384260624221452b81aa1dca25dc1951a41129640e84a509221f0c25d881a834b06240d24489849635ca241c213133e175221fc7fb0e3109ee2a380511a7a0354544827b07910f6e76c821086f73b6427483da86d3160c76c8aaa84f7152413d409d86d22eec01b8bb11646027478b8ab2813b084c1b48bbb009a1ed40e78b9d0aea00dc5d8809d17663e3c70e8d9f0ec6187c1bd889c813b) (ReplayFast.packedGroup 6 0x146c07a840512fa065c10785810a5e072c4e7822b0a22090c13a40b38012342a049c65d012602cc34281570b5217247108b6104223e2c38040b381261724330865d0b5209a411f800d06be3cc40ab8d7b06220e1c681807312ce004c36e80b31d7e0f340b140b380a215d40a7409382ae09a433085a901263cc411f8387062e0c4400980b30bae3e9c28f86dd1d1a08f2059c2690b52175c13480930cc235ec681851f12cd024e0ab85a904d23d5c33080b3022e0bec1468297182234b40498087020607ec60887c3102a02e407d414f832e041a049c093010d045e0598051029e040c0ab85a904d23d5c3308c111a5a045c18881790435045e2d482410026045c1e683a311621e5c46f87e311121af447041798b06139c1e7901e816701442fb82fb02ae2a541348d350efa19842d480b3081e39741ea865d202213e47cd8f5d127a034a0abc0510206055c13485a902f226c41208321001a004402a865082f30c4411589a682af01440db815682c71f0c41e8859102e0a940bc41578b5209a47ab8661047e004c6bd814f02c61ce432e82b102ae410c0f142b184d23cc418882b10b0a0842158c66102c612fc3d3423d855a1f0c41e885902f2205a0b1c2b104d23cc418886610cba13ac11e816305ee197417d84df05d2112c1f042b184d2197424e823d8b06410c0ab41b7829e19841e7414f84d219842d4851f036e090411e8a4d001a004c2eb8d11029e0f2a0dbc1b7001a3a1a0dbc5a904d208fc28f865d036e38842cc868508c906de2d483110a3e11d433085a904d208fc28f865d0d0a3e9c4a141a785be1e0a0d2c3fb037d053e32e8685203a24520a4c6191c2d045e2d48ebf14b2147c4f9410382060c5c4d885a9063e19840d38240820716a408185cf0292090408b89b11449052608d8de30206173c27e81891c8625444b0410380e6262c43d8f930f0a01cc2d481030292175c710865b04c609944c5814f034a090c72d81890c0a3ab20d2c00d002206920a7c2950a760704008844e8293131c4d88154820701cc1328a6e80e7170c2e48073020601cc18e865d05f6172c0408ab905d9040e5b0825e80e7018403985cb0b92170c53481030562055432d887b00a206245128fb316e61a8c08c860f02ae0a742fa84db01a5040e03985c30b92052402880c30206196c1318b6117e1040e0c48a690cce040c1d681530c6637340db8210829301cc2e486710cf2183c8008e9b0292050c05e80c3029e26bc19786e286db0e2410840738c22186c1fc8072865f038c07080e5010d0c6607186e485f7197413142f990661292158cf930cc22972155c2350556039c1584205840a1aca022c04503810aae40982350556039c40742a5907a0a9441341c3884e1bdc21881c317b10a9e50385cc854314a44f042838696412213bc51b073a141a138c9b104d616a40ef843f062e01842ea41f3864e15420d4d00d12fa40f428d8ea904e216820bbc1f3035205dc0e28735054107ce151897b042106a615182110632205c15382b5104e06a442e419180a234f20bbc051205e0a0c8138189000e13f401c803b18ea0f747b6413f8a36272204bcaef07722a7a040c27b08c901ee04e8b0b130d018e215809c807f1ba41764007831e211c0c78dc1000e3ac472d846b00f6175409f4007800e3704235855300c600fc25a8a30807f37042338189000e018c01f83c10e92014438b887a807f370472d846b007e175403dc6d9000e0bb201fc18f1cb63704235846700c6001c01f80510ad601ec36c821a80f73dd40bb8ce30846334a01fc35b06ae0034205856b002b337c0e98b0e800f00fc374818f1b8211ac0038e5314d601ec01f80631cb61704107900d071e020400a80ff01d21e140a58b5304fa1a840eb82fb18c100566e0846b201a165c0c785c100a20054069806f01d6118c3c28dcc802b37042358e5b041e063c2e08063031214cc35b817b0296040408b8119012e00bc0568014810329ac0c78dc108d6001c03d900d071e119c2cb86d31cb6083c2e0803f00c602040ff858f01fe2d4c42e883d056e1b9a040c211007f29ac0038dc108d6063c01f807b8b06294c67683e1201a2e6201fcdc100c6082c36c81891cb611ac2338a6b032209dc040803f00f502062c08fe1010207ca13bc20b0b3240344be864304c626442fc86511ce600fa0c8c06310dd00fe028865103221232003cdc108ce396c0c48277096a001c01f869d0b46162c2cc8dc1031e062423382771cb612d43b180070be21a4a0bbcf75004900fe6e0827708ce1d8c25a818f0312396c00385f100c611ac028816b02361aac01f817713821bcc1ea84fd0ca222e44ec417780c605a40c48dc104ee119c72d84b502361aac01f8101031e00241ad8763000e17c40b5817708d640d45a982171d123cdc434832e800f001c1b683790236371213bcdc108ce063c0c4827707222e54523835b06b205ac08c811d001213f41ca8a1a84ef018c6e08467031e062413b803f10f233ac28082f902a10e460318dc108ce11ac72d818902aa0544518816b078225b4199427783120f14031cdc101ee018c0a08dbf00a2050c0c788a5018a119c23583af02c9018e0c78dc1114a030c05e80f7018a119c235805104c2021472984b5029a36fc1c88e7900c609da1c8c00f072209da1b7c0570905001e003836e882b)) (q (ReplayFast.packedGroup 6 0x411425d88648213325481a40e180a2015c3d485490a8e039c71689c7123603840698e3b10f22b5a070c0510a92271c48d8f170a8e042412b813513d6159c490824680af03cc07a805700a2065c01481230a9204d402a803d01c217940f040e180a2065c69e80f301ea03b401486f100aa00ec0708ffb035e015c2a481350246031420a840d02520f8c48d901e824703cc07a8057082a014478b802900aa00e437880e11ff603b40cb83fd0779015e014805501da00ec07a80f30a92151c30682770a0a19f42b1829308f2272c0a3812300ad09de2a3859704ed06be014805500a203b401d8d3d1e2e151c14b81af0c1a0b742b185830d0106be16880f30052015414b803d035e00e407a8549026a159c4f281a085a30b440288197005201540a380ca85a301440cb8d3d01e600a402a80ed00760a5c01e803901ea03142788567070a04a42f280d2852f3c5c1e4428f9d420f82142c51f0b523882135c5dd1572150430142698306073a033cf0300ce05ea12bc2631baa04243124247893a294c80f41ef8b0a160c7b441e7801a122a0e7c68b0eee195a096c5c70a6e0f82058c2ff03f208440588121051e0a44144834f0e2207bc0f340b1842203cc823409b816e123c09882d080f70e0445f4063825a03fc04d8f2300c600ac09680ff01f2026c79180b100f504b6791809b04fa04b204dcf1700a203cc58a809a83670b9c169419f80a206ca054c2690b52024c2ec4043888e02a423d8f130086098209fc619080a083c10e89c2812b18642e084050a6214bc7998ef91d3d00c6298844c80470a140e782a3024200c409f8095048e008c56d413f839e0a14151812100622c0c12b809596022bcc1d880948063170401885330546101404340319606095c550853316020e6472486c71aba00c457e83c3044e2bda018c51d1a363d92011c5330a3616a42838023052e15fc7c54023806209ac04e8023048a14cc28d85a90a0e155c580813f0b261b241dc8aa0827f146c2d485070a9a04fc13d8afb0c7a3ee420c8af8806309ac04e8023048a14cc28d85a90a0e19e42bf8d9f0ac21a7c2af8b01027e15c4569803115ee1454608805f033e2d2457c433b81c603bc1e34339954e3e6a199ced712190c764e0817a85af06143ca87e0844308442f881f9103107261108c7d05ae072463342d78d321c3c7138ae883930d4c2868d5518fe16546fc81c90e0e2fcc6ae8d69184240c449185f284431c3c57482211e2e319a110c0510d3208843ef821b042a3b6427687a084431c3c574802706a6354c63f80510b262cfc16b8c21044208e405c812b048a005c17dc19713510b5e2cb8593004e144c1a9895708b22b0c38385570ab209146ae8c7309de377c3228b550b3a17ac16b8ffc85d3246c3d042978a660cec23242099b8a0c9a0e3c8c507d21e4a0a4c23b129e08fa087c26305b60eea00ac5c10292043c7588357002905262238496821f41041ac835b06ae22942e08eb119de13ec27f800906e6111c006810f03a616540e48aa5156e1eec56383b9206208e456a410f86c22d9c5e98b0d19c2024412e81c706ca303c02c90311859028612b833880ff05f408740698aba0474377404d814235a200dcd691d661d3a00bcb21009a2eac00b8ab100362e7c01581c907a22df2026c0171562006c78b8b9e802f005c5d1804d171213a40fc82fa809b2eb428a83b900362e7c0e98bab0a3a36dc35a81c70eae2df46b485930065005e5d683b903a62eac048801700362e7c28a85a51366164c1e986c51741006e5d683b100d201342ca8bab0b262ac41a9801b173a21840e3802516fa146c0a4808680d32c841d8804d0b2a2eac6fc870b0d9a1c0c386859300a208540f8821b06a60824724806917120a5c5be851b0fbe2e841bd84d50f422e8c2c38ef480d319340138353007a08dc2998e75150607c45c483a500fe2e8c16e854c809b2c840348ab1009a2e2438e8bac809b01a45588091009a2eac1d98353038e37e400d8b7d0e162e7429986b50f8a218444d8b91004a28145d14069975a0ecc1a98069052e1932034cbad0a2601345d583b300420ba44ab864d08b21c2c12285590ab61b345d18b8900d2146c0288197138e273c6808b9109122e74766808085d32eb401e8e75150607c41048b88809b19ec3838d5d05d22eb41ba804d171200f44928ba300d21b5a174c1d3156101360e48b7c80370c745c4804d173e006c5d682e90e161b344bc83b100fd0c760b682fb838e2df2026c04d05ef021c28d86190ce90ba6289835507320ba41ab8ba5076a2ea4126839f17450ba61d88b9e80ff009428b87470dce29dc03f8697174501fe2df86e700fe24ca14bc6fb0e8e091414b8b89127a1b9a14bcb9f077e009428b8747048a156c02c85bf0ae61d4468b81dd059e1df4373416382c613320e1c333052e070a170c7491e3e01ba16fc1bd0aba0b8426e42dd8c1a158c13b42b1829e2dda152c9e71efd0a5e789844700221a9a06cc5971346136406c82c0850f1d8c1b4427585aa120211ec15f16d9081e5fa8c86808f0f7c1038069050e377c16e804684570314595873c83f7064c06a893083bf391c01685a903be09ac2618324836f188c50385ed09b906d6791862882f3160c4ea41639a0e13220abc2790626113a0a7c2550369045e0ca895081f72a4c07f80010c32) (ReplayFast.packedGroup 6 0x27820f5c9d308aa09220f0c00d001620240f589d31d5609220e7c97d1d522b320e6c24913fa05a20d8c5d5099209246178168835f0cf467640838f8617547ba8025010604bc2a2414384160afc0c9839b062e050c37641ad86661e8a0d5c91b0aa5069600789a882ff014424e416982d213620aec8cf060e1fba08fc91b02ba201408f415d90aa40ac48d8051093605747cf85af060e05fc3cd88fb0b7209a20bfc1af1c9d0576315815d0fba1fbc3f385df057206b4185415d80a20574727817f0e6e233c3d186ff0d160c1c767417f9c9e1ccc39580cf0e5e1db439183ff0b721c6c6e1843b05ea056418088a1016e08bc0d8415d918e23ec0bf8307039d047e02884ed13f2117442a862b023e1e6c45a88fb0fce05f449b868702221d54446411f8c560ffc0d2815d02221fbc3ec85df126e0ae422287d50e4e047c3af82a90fad06961ff862b1c321ccc397872b0eda033c0d2811f0fad06961ff8e190e661c8c4218815126e22ec5e0871a823f11bc75282f50616047c3f741a193ce09f20b9c2af075d05a611d81ef0e09054e2e383688287003c8274141801e014417d4137853a3c2a065c0a7001e032a07dc62d133102d601780b4811b36fc0cd8047808e3b6203fc5bd11cd01ae0cd84eb00d60004105807f026e3c5c73a859709da03d407d85ff08ce065c4be86a7011904de6df807f06220c3403584ed0b3208dc23585d51eea074208bcf0b021e0a7203fc00700d6066c1058dbf00fe3d8c25986610cbe0c6c08b813703a213b407a8eb1052904de000805705a613b423380e9032e25f404f8e6680ff001c035820b000236fc194807f1e2e39d42cb805709da1b2c07a827908ce065c4be832d011b11f45e1407f8002001c03f84b100d6166411b857907d501fe0038dbf065201fc046816900d613b407a84cb0b3233b42bf8a8913de0f247918e2709fe19b203fc19b000e01fc6df832900d63c5c27680f501f609e47dc847e811b01ac0cd803b041600042768ced011a11ca035c00700d5045e34181a481c30ffc070406b9b7e1f3c235806b1ec608b408b806f159614744be8f1f1a16273c107800d10463dd44158a32823f215442588530e36213208bcdbf0336045c186807f8d0605ca035cdbf05ea00043e7846b041601ac037811706360c3434a87c310aa214c3c4882f095a1a1c2dc807e80d701ac2e08aca822f36fc0cd820b04a6194406a877b1b3a048c0d241039b96032408b40e183c204da062c0071195030e1908385065502f62fe81d3160502b67b58598810b4034711821e8107300458181cd196501e6007831f02a901c627b8704801f02f4061832f00e2003c3c28e3918260842007c0c5017a0cbc038808501860624041817b1c72003c191807900a208541a8806f1e3e2b2a04fcec90edd02161978189017a030c041817b1c7201c40d0408380e20504823811d0282050c0078071018a001c0ad82ab01a2316a007c071065e031405e80c3000e06240288a690422086c71c86e50b0a040c0bd86e3001e050408e866908b63a6c039846503da034c01e812105f21d2a038c083057e027c038811b01c101c6041834b013e362c16580f7065e001c03886e308b63a6c6e9884b109a20bc427877110a501c6041834b0312027c05e80c3000e02140b5807102a5027e04182bf05960d2c079832f018a02f406180b70312175404f816b1c72157405681f71eea091c749824b102206ac08f40ad82d6080c4e982e6813f020c16580c50baa0afc1a580f7065e02f4003818904da13dc371811d1d8e027c034820101a23dd424588d919ce114c0ba409f84da047419786e3018a020c16585d501e6001c0688f7514c5020e06280bd01860144108821b1c720c642c2809f015a020a04fc0bd0186084471c809f065e08ac03985c484570cbc0c480bd0186084471c84f7018a039c763826d023a1b8c04f8051043616140f8800702b60dbc11582ff01a232b45a688d91b66309a115c0c5017a030c1088e3900a2086c2c2808381a6020c7374079828205340628189098208ac03c43878baa3dd40688cae870b382c288437b932e269a1bcc99704210d962c18a2886b314546b4431782d21312081c3170205057e0b5815e83df00040f743578a1a1b42173c45102f50b4652b85ea853b035424c40ef848a176a04fc0ef013d057e0af8708853308bc14c4295852e10e438f410f93a60a54087420786fe1ec20e8c20703a2306a14bc01703a207145c2429380ae388a13bc4df0ba10956028825509c23db4247849d0b0609dc31a8ebd0716198c1ce90430a0e08742cc427784ee0fcc7bb427784ee129c3d2427789461eba12bc8790ec601ba12ac59f07e60fc4249879d00022402129c6ed05bd091e20e8ec7004907f65ea859517a507b60fe81ed0c66098a0f0c68f087504e63fb8139084a370a081c58d0002040c78d41cf8b72073a0d7cf531cd501ae0ca88a500d60d620a7ceb10b8239bc2cc858106b600240df8aca810319c40408a84828f07242178016806f09541298036824719c45c6829d04ce1b52070c9fd1a061cc202bc0e10c2601442358d3d1e2e0b4c0918051032e03842348549138e1a9c2a388790c3e186402b8f1706d211fa084c14f0e8d03860288d3d032e3c5c2a480e10c2a0b2c4e382d312360424091ca15203d042630a83db0212)))) (q (q (q (ReplayFast.packedGroup 6 0x76413e81c5038501b61b48552802722ac151806d00a208d410d80ab056e242476983f30b06239c0098009002202ec0448a5b11f6341c1b184411205004e0288ed30b0604e40068013032e02fc0fa8231015e1d246a482f282730144769858312120d94063813902760f8423687a882771d8c1b985390edd04e609c88bb0c16035433f85f7040e1ec44818377081e124422b8e7b08ba1cbc39d8e34827303543fa8f6705320a1c55c40ab856e06b2036c051035e22ac151823504360adc0c18007122205743f7868b068e1bf437c86c10dea1d6403688e7095a08b409c890280db24443458183000e05741a386fd0d821fbc1fa84af07d201b409d890d1e0e23c4055813d117633b40868641016e08bc01982a505dd06be45582a300a203548018195097e3be4259821b056e239c1fa83e9121a23c467681af201a2e6418e421b856e1e8a109c00f080d080e0078a3083ab05f40c187dc82af01441a840419db20102083c107002a014416589a6820f14744e380150c3e3c5c28e8f1d1cee0b0c16582c900a20a2c08389d309b200441728fd1200e2fe2083c015020e083400a828b0a3a041c2a386390c3e3c5c78e8e771b9e37040ab84c9036b062429f869c82af014400a851d0c3e3c5c78e8e771b8201e416483e107b223cc2df874c820f005430f8f170a3a3c7473b805103aa1b1443682e8802b00540ab86291472147c713810682af005428e8f1d0369005600a861302ae19cc16985b482af11a400a8f171e3e1d2468580090b820f0c50d800d0016147402882e909021d24702809508d609d465f85470c7213240c4866b1d721b7c0ab81f782120f6200ac469042607dc10d8749043a080c1f083c3002908767b590411d0e0f0c3a941f79e463dac0fb421b9e3a229451c84fb07863dac64e421380a20ba47378599157202b4142857f1e923a1c28f8e1b00123e5456542039a3e3274198874883ef3ac471383c319a106d60838f17036907b647b846d039107ae20c84170049072e2f1809c838b16ac0a584c883530714567418b82b2046c0ad40b3816638720b7c187068905ae6e28276824b0a241a7880c816702cc2f48624819301440cb403380f2025428d80330a6215440928107019228e40b5859700de0b74719416b8a361f7c01941258a62015c2a7403380f2025428d8125020e05ac1498032824b049409fc079027d05ae0288079012a146c0b58f17138e34f409287a907c205bc2a885530a5e37041698a151ed904960288d3d032e146c4e38f17012a00a4076805514b60d4401c816f201a1544107852f043a049434085d282df014402b82e882d7014403c80950a36041c0648a3900de05ac14787a082d702546e041258b120f7429040798c3601e4028837d16de3aa203cc12503da186c0b7816b00f105be0f6826f005e014430d82a3012a146c2db8541201a15440d481f30a62087427386370bde23dc0f5818b03961e4c0b7879e83db186c28d82650a3600bc30d82cd01aa185a092c61b041d025604a81250c32083c0b583ce83d7242446788bb18061fba0e5c6071b721d9446488cb0fba1d04504418b8d36181c3b386ff031636e42b6878283171f6c4654125880a18647998125080a1864296900d0a06192c0e54125880a140c30c900d024a146c45f821d031504fe04382f7012b3a1c04a800d027d07862f68de880ef12f403b40d38a620004108833901a5073e28d81cf0cba07ca0e7c2d504f507364e08b9908c5072e25f8f6c80ef01dc2d541bd862a3c6a0d8c5030a0a13fc29a897c82d719840d44149801e37d20a1c3ed03c504ce45388a880e701cc53e821a80e701cc27a86130c2a015c043407380e616642c2825f0c7d038e007815481bb00bc03540bd801e1c52025ce231bd208cc7108684808b07fc4a88044805f020c00780f3058a0d2c15f82cb026600bc02581491a061f0c40a85d51c520bf4417404b810603dc10582c5057e0b2c0de8143083d00be041800f058a064c1a587c301ee03cc10582bf0596072c0d8802f101a050c40a885710a6215418480bc805f0b1401780830326038c1a5813303960afc10580f302d603dc40a825b1a0a3b1c05384111af618ec2aa82f10b06037402541cb810603dc162834b057e0b2c4be8dc1102a067416841b1858a020c1a580f30596072c31f81b083970afc162820b0106003c3bd81ba83633dd43d9416b8a0214140de8d0504b62052099c083001e064c07182c5005e082c1a582bf0676117c28285651a0a0bbc0b58344810704cc6e0808302660b1401782bf0596064c2338db51d0e072c2248f631cae211c275865b096633b45a98f8304c504ce02882cb058a020c348812d8b062782041c2c504160d2c15f82cb0326020c40a81cd049205a460487c3185e06c47ba838702660092020c1bb008204b2041c2c5102a0d2c162820b057e064c1248169185e0b3c00381cd023e2132017c34b058a0b2c01780f301fe020c6e08815033a276a0a4c59708c9020e00682bf106a014416582c50696082c004802f01e603fc0e582131f3a0dc438c881509ca3e14181819c805f0b1440a82cb0696082c15f8009037600bc16280f71b820674114897d0b2e1194168402f80120b2c15f82c506960034017881503d6160c10581e1039e06ec0f68835029218fc04141ed80a209248208e891df2) (ReplayFast.packedGroup 6 0x1e4581801b15b60944326401b800601c45798b010762008c56f8079160610e404e8aa10a3201f4381870b0e0e345c35a8d5d00ca2b4c3df808f003502b62d9898480fb01c45798ebb154101c6580800300662c0c03880030a3a0d740198b03013a097403e40719542145400f8003015a02741a4889f00e21882056cf1f0007000c7f4892320621ec457b86a915e9000e5808ad31fd2048400180ad15ea02c455040ad800602b455040d187620d5a058c0590a4a02c2060cdab09c502c61dc859503a6007c287855b06ea08e414d8751048a345c0ed8f2503e20b3c11184a115b502b62e3903103e21a24569409f83e21a4a03ec09d1542089c57b807115fa0f0c2e04071886e00cc5814001805e411c0388033157200bc038865d00d60004096826280e301c410589fd005e411c0c98de714d201f4129809b0cdd01f6017904700fa379c06e80710b2e27f400089e1013e0b840378e1d07c1027e0d889e1102a065c59d82410052042203ec0710b2e015c13a87ce80e300bc0568071005e29a46f3904701ba064c10589fd00fa094c318846c81371dec39e81be80fb00043028169102a042407a806f005a01f2038c02f14d2379c0c9820b00e2021c014800100fb33b43704071805e27f46f3819303f605a4084881480db146c32e81cf064e07cc2bf89a080c700bc166405fa01a01b41cb405d81aa00540a4404f82ea030201ec5830b5612fc6768033201a1d6c108818907be022c76c807d0f72387409d40378b72177c2308970806b1dd41a081830f45009e17a84d0803308fc08440038006018c6498b4f07660064326802718ba003c01b40278032003c5a780190256000c0318c930a320eac02c8c290766193412280d110f6096465985a900690066001806319262d3c1d9864d0006018c6498b4f0766006401387e30172027201ac0f90e320b8c35140279962000c0318c93169e0ecc00c80270a3201441aa864d0e061c1c122803704b2345c6ae8c5d003630a4490815f1c861c6200cc00300c6324c5a783b3013e1932001ccb11fd2000c00c8aff00a2048401e809d169e024404d8cab006a30a43578214806b01440fc8219024a096426783b68007145457f8c9307623684381870b0e0e3fa468b870d0d9a35744bc804f1852156c1ac8003006a0fbc793403599263fa4090803519320d9c291803d04b203441448f211966004441a40359fd204846cd805e800700d4001853d1931013e7f486a500332bfc65885150032324c1d8804f1b410066658836100e200642ac8c9b12463fa200cccb106c201c402e859315fe00643648fe901620962038c05d1962164c57f8019185208e402fc03d04b1017665883610b262bfc02e8c9b169e3fa44918c291b6e3a541ac405d996214542c98aff1ae21d440908fe900e2366c6148c9900be0172068c4390139027e122814080e30a2417f403d807a2bfc6498cb1003236ec027c70b009e2d3a01ecaff1fd232c401e85c7206207c46148c19169d00f60168aff0032326401e835b19620f0c5a783d7193500f6031802d204200f46538e87085232ca01ec06301ee048201dc0010279005601d8015073202bc0008f6d0b062cec0158b42807700541cc80bb0076003c01e80d68077062401e8001007601c409b8e731cea140c676833480e3082c01e82aa807701c401e8001041600ec1564071802a0e640bb403b81aa065c04f40158076003c01e8001032e005406b823b01aa2a240008197002a00f41dd4015802a00ec01e80af000201c403982ab041604dc101805701a20fda038c0e90075005601d801500e203a601e882b0556082c14e4071807a003c01d807101af21bc15540718002065c01e823b0482035454482b2802b02ec00080571a7a005425c872c807700044238d3d0076035c08284c3097205740388057002a1cb2038c0e90002065c0c4800f007a02bc2ea81ed02123ee414f823f00e2140c2d6810a82bb000406b803b01d2065c007803d0b0605ac37d815d02960c3c63c416b812a16620aec58307760422082c847000204142c18b3b00560f3a082c001015e278206bc03d102900ee00081971a7a003c0c480af047a1ea408281c9114600ec06b8a5d005623dc25c80570c52270c140403d800202bc4f08583007a05ac1f08a0f02b905ae00080af13c2022c1bc415d815e05740ce816b039203a400089e1132e1e1430e416b835a0576000805706f500f64cb8001007a08dc10881ff09560574074847308861e1408e802b035e039c02b8073138a0a9c0b581c0835f00f44cb821103fe057407484430056117405781ad109e20ec238848f079e09520d6c9971fcd05760c48997042200f41b681050a561f4c35b853b0c4e22ac0c4803d132e0db408287d30d6e14ec313821103fe035c0e480af11ed04f603981e8827704ec72c8f6c827714cc35b8369011606d40a5811d1c9904e669b8f6c8177015c2bb80af923604e405d8001015e25f40cb8dc101ea119c04a8bc2827301ac48d8012817700ac1af851d015f01ac37440ab848a3dd2044c3c32081021614c86be802708d445582a30026233c3748085042213ec28e8001011206540038dc108ce1f7412b88c71db2071c461822d1d4e232446889450e3502262c284fb0a3a146c000879301aa232c4d683f31db2022c1ef88c304ae0dfc1c180bb0bee)) (q (ReplayFast.packedGroup 6 0x26e1a98017016e2a7c57080210a2615a421c8423086a051c5788ae715d6169c1aa87030e1a346404d843d088e2b8c6bc80591581026e20489bf08de353c5724075827e034457640598ad22a7c029859300b200cc578807515a2027c3a78db31a2e1d442df86b880eb07e40b682172092154a02cc59515d9014e2b48a9f15c2014c56880210a2605b4001805909de15bc6b3864509e62bc409f8aed080219342fd8f4280b31dac57040538042144c02c8d69009a08e43a8812b048a02e468b80170e9e07743bd81f1059e026c0dd404981aa02140804045808a011e423884f07e60412022c0531b7e0114035819b008e0122022c045127101ce6a480df0bee01cc16d85b11ee6104c31840739a92037c2fb8263040a367c16c8074808b02fc2fb80df1a9219fc05380a5033636fc0398267040a011416c8630814b05fc05f80a50cfd02fe04280e708da064c6c190470052064402a815707a2196406d85ad0c8d02961058f6d02a615da042c07f01ee370203fc0a51d06021403f80dd123604f403f88a5017a2d0a03fc085014a3a0c48d807f020613b445288ab168604f203fc91b010a029474188a500fe3bd41d7813c80ff0214452845d1236029474180b7000e123c05f84b300fe0314428815d07ea16f404e40c590a205741fa807d016203e41ff843b0e421c94393872f0d86033c2698ed5021204945cb812080ff031403f815c818b1a5406b40bf92361754423857b1ee20502042c0a51d06065400380c7017e370423580e5097e031407180e10abe140428285630b3217e402485010abe296c1c587630109038e4528a74818b370423580050aa502f606e8012814b03d46e040a381fe02ba04cc14f00dd023e04780ed034a028c0f78690811f021c2ea8001012a1ba2045c189000e3f32040c6790101020e0078fb280bf13f402f407b805e411a039c673024501865a887cc80bf141403d405380d61a4a01dc2ed004f01cc0308053004e00ec0a2818900c6017c4a8407380c200ec15d8313108229fa030c0070541017e0458a7e80a700ec007808300c20b2403983228077009c01d8107000e003c0298057032228942bb811d0e59014e01d82c9004e01cc247800f01060a8c00380531eda0f640b581a909720c1409b862b0b7e333a029c00f192a160c67683e10c3e373c0da403b800e014c7b6803b0576003c0418a25023a0882029c03b004e003c0c480071812130c15d848f01060a8c108803d9082065c0b581a9035a16e407d403b804e003c0418007031200ec26184b9007a302443d815b091e0a8c69b83d9032e05ac09b85bb035100f6013803b0986175400780070312289466a887b007a0f0c81a82a0807b009c261800f0106062c25c81cb0816111c4c0403b801e21ec51280071eda009c19b80071eda160c3564027801e055401e80070aee00f4003802700be33b4007818902a2020c01d808f04be0b342c28a2100a611b435890110909014e0078189007a009c02f81510232020c01d825f0b0a33b410180bd00a60f341b58fa70741014e02989ee804f001c013403d800e00f4013c31f004d00f603c808f001e020c003818900760c8c4be82cd0cc6382c06a803d02a2121c1e58f6c811f003c3ff4027811e003c04181550312054408d83230592029415d82030546026407180c5119e048401388d081c7055413782f5021a0a8c1a188550dfa1d0437a884f1c6a07ac70c40998c3a04da047c00f010605540c4815102360c8c15d820310aa213c12a8495079604dc6ef87c880bf003c041818901c61fe419140518276061404781768093014442840458402043a020cd09008100de183803680171f4c371400581ea3c7c07b80e501e201bc29980050f620da40a9808b04ae012468487b90bee35240ec81b2800b03a407a8f1f01ee01bc29980f101ca001405f80c71c7e4034130800b02e6211a005c3c900ce1a02002c0e901ea3c7c07b806f0a66003c3bd81c1037e37ac10580450b2200140b9813c800b003c3bd8deb01ea3c7c07b806f0a6603c408881bf008a0014093800b01d2017c1e440059e3e03d407b806f0a66003c07881110ef606fc022800d001600141e48609079d01160788044800b03dc07880f51e3e01bc299800f0ef606fc02280f51e3e03dc0378533001e1dec0e08deb00ea03c40df820b0222003400580e9016e02542a0810d025205cc0eb87e31976001427583e508f60cac210400581323dbc3a2800502d10446299816e81d303d478f80f700de14cc07880e51236184c23485490ec60da47b683c90ac6019c4f68681040903864e0839304c1035e3f1888911be03a447080b902fa0444070408f8306023a028c14302ca0f9c06b403580a200d20d3c051034d06b602888b28267014409941a980a223ca0a1c051028501ce0288072832f0144769417780a20b5a0bac0511ed105ae02889ac82d3014433b416580a2078a0afc0511125057602889bc82830144487413d80a2059204cc051013104ee0288794826f0144475412d80a21e32092c0510f2104860288792821701443d2410980a21e3a082c0510f1103e6028879c81d301443cb40d780a21e62058c0510f35027602887a2811f01443c3407d80a21e0a038c1d3190d019656580331fda06a4578402387721b2200dc1e10c91000e001807115e62c041d8802315be) (ReplayFast.packedGroup 6 0x4c41fb8dc704ba074201dc03700622b2a01ccf1707920f3c6bf82a0806f00c4004802b006e00e401d8a0300ba214c40a884f10aa1f0c47b82b5095100ee01c800912fa00dc722803104163dd44128807034620ac5fd4039806e00c400d80090056004c19580150db60b8429f81ec806f00c401b803900123c5c3678e1d05c216040234039803601b4004803112fa008403787d1019226a400c8814806f00240008013005619fc0f64031803600c4020803b00720c8401b863705a501061a5801a807300bc01d832a806f00c403c80211e6a0024031802b00764034151801b05ea19e429785f7051a382c53386cf009e01dc28486d31f0a263459a8fa501e61dec20d8f11181615f2018c02f0dd1006e01a8ced001200c42988e570036205401b82491b361bea01bc021001238741e783c912fa00144c28a22803700c42988021001238741e4902d079e00ac01b801b002a058c76f401b806e008400480311c3a0f3c1e48597003600ac037807b01a6377c01d8829099100de0108009006238741e48597000202042888ddf01a500c603d802b04223b64150401b80560a84676800912fa018c01980ef102900260048283001200c401c8041010e0254105801b00de3c7c01b8279008a165c023c02b07c20a82022d049061a00840b882bd0b2e113c159817500be405a01bc039010e010400d806f1e3e00243098095209200c4000802b0042165c4d1832901b200dc52983e107860baa00dc0090072010410580870c26006c736801105820104004820b1cda41246f485490a8e0b1c0b0804b0c720d3434140418012082c01c8041036e01140c9807b01ce157412982731c090116004820b00820004609818d01ce01a2020cacb007300ac02b8ced054100c601880571f5100c601c8acb007201bc0bc8030807329cc004403180de00cc00490490a92010400080b30062184c78e8c4113460ca413c82b30072090a020c015010e01040188148808300540048a7300de0b1c0008ced12de0c940cc8f810739008e00a8022807f0054041403784f207da004c009006b00ac15040098b0633b42a38549006a0a2c31c8037007e0f6c01a803719da151c2a48583051618e41068be71a16002443286aa806f0f6c2c1802119da0f241c09017074e00d45f38ddf0c3e288c0694035804233b402b85490a8e160c01b8275090217fc31c8035079201bc1c08369008228bc0188224806b00d401b4039801a342a01bc02119da00cc2a48f55026a0e0419e403599da151c2a48583090218e42ff800504ea00cc02b8d0b0012236c3a486ab07c100ae01084bf091e08b448d802b12fa3704233840901463be410780dd031e02f442a8039006e01142dc88cf006a240a022cb1101222da201fc1e71a1500d608f82cf022a0c0439b86ff006900de01b88c907fe231a01bc03903aa00fc48188f50fd200dc482403f823e0ffc167862f11f623f4180873e8073048403e810b01f2284c058402b81ba1ba2010c021005e1ba401c85c114e9008601c80450f623db4035802b00fe008470281950cca00fa022c02b013100e6015804d00a600e4026802b008a34240108046808b014c1b4804480a733b4022404d808a33b4026891b008d0136023804512fa403401585831b82065404284bf01d6119c0e685c1138226fc0bd838d0a96399c14680b4808b211c08283e9109100e62e0806e805700e4015804d108e2d0c02680af1eda160c05d803900520324029807b008a20ac186844f04f200cc2cc4053809a02ec009404d89ae3db42c1804d00ae1662026c04d00a60154473802f009a230c151816680ab135c02688e280a7135c026825511c5013601c802b16a603fc01c802b005206440268057201a01e41ca83af0af611dc5c1404d89ae15da01cc05500721bac0268138802b009c00a404d81463702024c051008705ac0cb8f2f026500b60cb816b026617840d34023804e084a010c1950091007e00f819f00ae067200fc0af03550076428884907de0412001c003003e00740b68aca803b04fc02c801d15e22bac21b8016803f2a7c577851515a200745758097003e008400b8131019a0134327859515e204fc576402180422b8478f801f15de2b442ad8aed0b2a0dd401187510e8609145658d1703e2171c1d48ae3059e149435d859b04461f1c56c400380060074575809700422b845778043002e00b454f805915da142c2ca86530eae1b340298af104e2122456c405395de007457580970b2a194c029875680b3008478f8ae080a71b3438940438006007405b8a9f02aa1ca200ec09700422b845778043027e2a7c576850b0b2a014c00b801d00b2000c097805b15ca0f0c423405980422b84021805901122b9202cc02115c2010c28f80a915b2014c00b8a9f15de093c11340538086008457080530006041c562405380422b84021851f005a380c57281df15b22a7c577824b044d010e021802115c200b40298aef153e089c0898ae480a70914065806080872a7c00b8af100422b8457782b1044e2b94126842515cd0086577835300422bac02c843300c90086010807515e210b40e4809b0a260d4c54f809f15ca15645af8ae3008637cc576859b0b2a0304029852680eb0d4c2db805900c9008604f8ae50ab22a7c010835300ea2c7204fc3530ad2026c02c80650b6e2c7405680610c99))) (q (q (ReplayFast.packedGroup 5 0x4e00980170036246c44a401b825a004c1fa868d0bf600440108fc91112215444689e30bbe223c00e888509da063c22e87d51eea393c15c87330caa1d8400d40218bf63f241fa888913c6223c00e89f9110900760088855067e001c0ac87d5093e3dd4134401b8b2a180200cc46b09d9004677c8dc11236006c008801707ea0272008c4bf0966123c815801b08ba007472d801707ea004403e85bd0172006200dc19509d612cc00e8e5b123640ac042800b0042006c44481b911cd008663680170036238446f83ff03f9007e4fc808c803b379c002401b8fc602e444440018002007200cc0010189005e0008850802b00040cf40138002057a008c00102b9002e000855280130004349400585da00060108011002e00640198001002a00141e7806f0a66061c3e9814b001609f2002c0210022006401980011002005c00486cf000a0824189803e800b000401084b904050006008801700261f0c00c80330036001413e830d08ba0004122802b0b2621544278105030220ba00dc013002e000400c802b004200e40434013802e002400d80131fce0722009c0210032002400880170026007c1e7859700660014469807704f9007e28e827f13bd006e004802b0339004e00c80170026117400f80868027004c00c802b00a200cc2a08011001206f430e8fcf0085004e1088019002e004c0e48005006615040088009005609f40d082f510320122009c009002500666768034802f00bc10885850012005c01582a11db238742cc4017805e002400b801b01fa03ac1088585002200841e783c900ce00642cc84b7201a01e41cb81bd10810066015801b08ba002400b8027003200b442a401b80420f3c24782110012005c01382a3002200ac00d803d10aa361c26489d703ca05ac0cb81a702662e0c13585430bc1006e01582110b0a005c008859900f206f430e82a080330084013802b1b0d005e15d80118022009c017800900c600c4148801b002e16144c44017802229fc00d40118062006c004802b00520044000819304160b7c039846c8023084400d8017004600a401880090b0a05b4190832b0032004406140198c6e023c0498d26802300c400d832b064218dc1fd845d001200ac010848f1b8e01dc23682ad0382100c5f780110ef60062011c009004605340454017803600c406480370052005407a87c30556005c05c8814806f3f841058116805300c400d80370002064c105808707a20b7c01481fa806f00c400d80090056021c00a8fe106560c8415586370a22072426d85f711ed00c60188009005600dc01d819d1d4500ee004801b006200dc01d8815002a1f0c07a83eb052e) (ReplayFast.packedGroup 2 0x3600e801480070084007877b0016006c00680f501ee009c002800313622e9c2ea40038026214c2de82b500e2000a013c0e7153608fa005d00701ce002a010c0f701ea008c010401b8036008e23580148037006c07a80f70043002c565401b81e2003c00d8344803b004423585d4803707fc0044017858a)) (q (ReplayFast.packedGroup 1 0x60028017002a0014004800080070914001400b848a0072004c01f0011000e007877b01ea03dc00980210016000c00680610046214c2de80a100e1) (ReplayFast.packedGroup 0 0x2801509da0054000800500060064008800700161f0c05580b90049))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27739 : (runProg 6 (evenMask 217) (s27739,get4 s27739 0) p27739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h40 h70 h76 h82 h84 h86 h88 h100 h104 h106 h118 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u20 := (R (R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86) u100 100)
  have u42 := (R (R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100) u106 106)
  have good : Claims4 f s27739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5314 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1162 88),Z6428,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,Z7352,Z2095,Z2095⟩,Z3092⟩,⟨⟨(R u79 Z335 79),(R (R Z5522 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z6678,Z1343,Z1343⟩,⟨Z2331,Z7681,Z2331,Z2331⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z612 76),(R (R Z5780 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1510,(R Z6837 u118 118),Z1510,Z1510⟩,(R u113 Z2530 113),Z3620⟩,⟨⟨(R u15 Z762 15),(R Z6082 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1900,Z7058,Z1900,Z1900⟩,(R u127 Z2837 127),Z4757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5340 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1241,Z6484,Z1241,Z1241⟩,⟨(R u42 Z2144 42),Z7429,(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R Z3118 u128 128)⟩,⟨⟨Z429,(R (R Z5598 u36 36) u100 100),Z429,Z429⟩,⟨Z1393,(R Z6720 u70 70),Z1393,Z1393⟩,⟨(R u42 Z2359 42),Z7720,(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3322⟩,⟨⟨(R u79 Z657 79),Z5811,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1547 u86 86),(R Z6889 u70 70),(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R (R Z2593 u82 82) u118 118),Z3707⟩,⟨⟨Z917,Z6130,Z917,Z917⟩,⟨(R u40 Z1928 40),Z7109,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u49 Z2932 49),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5369 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1286 u81 81),Z6540,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2210,Z7587,Z2210,Z2210⟩,(R u127 Z3166 127)⟩,⟨⟨Z491,Z5700,Z491,Z491⟩,⟨Z1427,Z6767,Z1427,Z1427⟩,⟨Z2390,Z7756,Z2390,Z2390⟩,Z3456⟩,⟨⟨Z703,Z5982,Z703,Z703⟩,⟨(R Z1627 u24 24),(R Z6979 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2647,Z3762⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6248,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1944,Z7131,Z1944,Z1944⟩,Z2987,(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5393 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,Z6600,Z1315,Z1315⟩,⟨(R u42 Z2245 42),Z7642,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3222⟩,⟨⟨(R u76 Z593 76),(R (R Z5756 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1483,Z6819,Z1483,Z1483⟩,⟨Z2454,Z7841,Z2454,Z2454⟩,Z3557⟩,⟨⟨(R u79 Z743 79),(R Z6032 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7012 u70 70),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2739 113),Z3860⟩,⟨⟨Z1064,Z6292,Z1064,Z1064⟩,⟨(R Z2028 u104 104),(R Z7170 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3025 63),Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5318 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1216 88),Z6440,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7361,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3096⟩,⟨⟨(R u79 Z344 79),(R (R Z5542 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,Z6686,Z1369,Z1369⟩,⟨Z2344,(R Z7687 u118 118),Z2344,Z2344⟩,(R u63 Z3267 63)⟩,⟨⟨(R u76 Z616 76),(R (R Z5784 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1519,Z6862,Z1519,Z1519⟩,Z2541,Z3639⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6092 u70 70),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1907,Z7070,Z1907,Z1907⟩,(R u127 Z2847 127),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5348 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1256 u17 17),Z6494,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u42 Z2148 42),Z7441,(R u42 Z2148 42),(R u42 Z2148 42)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z441 65),(R (R Z5613 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,(R Z6730 u70 70),Z1398,Z1398⟩,⟨Z2364,Z7726,Z2364,Z2364⟩,Z3359⟩,⟨⟨Z669,Z5824,Z669,Z669⟩,⟨(R Z1551 u86 86),(R Z6900 u70 70),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u49 Z2608 49),Z3718⟩,⟨⟨(R u20 Z925 20),Z6148,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1932,Z7114,Z1932,Z1932⟩,(R u113 Z2947 113),Z4872⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1291,Z6552,Z1291,Z1291⟩,⟨Z2218,Z7626,Z2218,Z2218⟩,Z3186⟩,⟨⟨Z502,(R (R Z5712 u36 36) u100 100),Z502,Z502⟩,⟨(R u76 Z1436 76),Z6774,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2397 u106 106),Z7762,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3493⟩,⟨⟨Z710,Z5990,Z710,Z710⟩,⟨(R Z1631 u24 24),(R Z6984 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2684,Z3771⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z6262,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z7136,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z3002,(R (R Z5084 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5408 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z6616,Z1321,Z1321⟩,⟨(R u76 Z2278 76),Z7648,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R Z3229 u118 118) u128 128)⟩,⟨⟨(R u76 Z600 76),(R (R Z5762 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1493,Z6824,Z1493,Z1493⟩,⟨(R Z2502 u104 104),(R Z7849 u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R Z6050 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7026 u70 70),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R Z2750 u118 118),Z3866⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6330,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u40 Z2034 40),Z7306,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3049 127),(R (R Z5152 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5328 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6456,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2135 u97 97),Z7387,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3101⟩,⟨⟨(R u40 Z366 40),(R (R Z5547 u36 36) u100 100),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1376,Z6700,Z1376,Z1376⟩,⟨(R u42 Z2349 42),Z7693,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5788 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,Z6873,Z1530,Z1530⟩,(R u49 Z2546 49),Z3649⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z6100 u70 70),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1919 u97 97),Z7095,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2855,(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5354 u22 22) u86 86),Z88,Z88⟩,⟨Z1264,Z6514,Z1264,Z1264⟩,⟨(R u42 Z2152 42),Z7567,(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5663 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1405 20),Z6736,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2376,(R Z7730 u118 118),Z2376,Z2376⟩,Z3376⟩,⟨⟨Z689,Z5857,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6930 u70 70) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2623 113),Z3735⟩,⟨⟨Z937,Z6160,Z937,Z937⟩,⟨(R u40 Z1936 40),Z7118,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u113 Z2956 113),Z4879⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u18 Z1297 18),(R Z6564 u118 118),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2235,Z7633,Z2235,Z2235⟩,Z3195⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5716 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,Z6781,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7767,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3517⟩,⟨⟨(R Z719 u70 70),Z6008,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1655 u128 128),(R (R Z6990 u70 70) u118 118),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R Z2697 u84 84) u100 100),Z3810⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z6274,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1977,Z7159,Z1977,Z1977⟩,(R Z3012 u106 106),Z5088⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5412 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1330,Z6654,Z1330,Z1330⟩,⟨Z2300,Z7655,Z2300,Z2300⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z604 76),(R (R Z5766 u36 36) u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1497,Z6828,Z1497,Z1497⟩,(R u49 Z2511 49),Z3591⟩,⟨⟨(R u79 Z751 79),(R Z6058 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7031 u70 70),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R Z2777 u22 22),Z3875⟩,⟨⟨Z1129,Z6346,Z1129,Z1129⟩,⟨(R u40 Z2044 40),Z7333,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u127 Z3057 127),(R (R Z5156 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z5334 u22 22) u86 86),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6474,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2140 42),(R Z7395 u118 118),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3111⟩,⟨⟨Z406,Z5558,Z406,Z406⟩,⟨Z1388,(R Z6712 u118 118),Z1388,Z1388⟩,⟨(R u42 Z2353 42),Z7702,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3318⟩,⟨⟨(R u79 Z646 79),Z5803,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1538,Z6880,Z1538,Z1538⟩,(R u49 (R u18 Z2551 18) 49),Z3668⟩,⟨⟨(R u79 Z793 79),Z6112,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1924,Z7104,Z1924,Z1924⟩,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5362 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1280,Z6524,Z1280,Z1280⟩,⟨(R u42 Z2156 42),Z7577,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u42 Z478 42),(R (R Z5668 u36 36) u100 100),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1421,Z6745,Z1421,Z1421⟩,⟨Z2383,Z7745,Z2383,Z2383⟩,Z3417⟩,⟨⟨Z694,Z5960,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6971 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2634 113),Z3756⟩,⟨⟨Z963,Z6168,Z963,Z963⟩,⟨(R u40 Z1940 40),Z7123,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u42 Z2977 42),Z4897⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5385 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1305 18),Z6584,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2240,Z7638,Z2240,Z2240⟩,Z3201⟩,⟨⟨(R u79 Z550 79),Z5748,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,Z6806,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7833,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3536⟩,⟨⟨(R u15 Z726 15),Z6020,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u106 106),(R Z6998 u70 70),(R (R (R Z1759 u97 97) u100 100) u106 106),(R (R (R Z1759 u97 97) u100 100) u106 106)⟩,(R u49 Z2706 49),Z3823⟩,⟨⟨(R (R Z1045 u17 17) u22 22),Z6282,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2019,Z7163,Z2019,Z2019⟩,(R Z3016 u106 106),(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5443,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1338 u82 82),(R Z6668 u118 118),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2327,Z7677,Z2327,Z2327⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z608 76),(R (R Z5776 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1503,Z6833,Z1503,Z1503⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3615⟩,⟨⟨(R u79 Z755 79),(R Z6068 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1873,(R Z7035 u70 70),Z1873,Z1873⟩,(R u63 Z2815 63),Z3880⟩,⟨⟨(R u88 Z1156 88),Z6410,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z7341 u118 118),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,Z3068,Z5170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5315 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1171,Z6430,Z1171,Z1171⟩,⟨Z2096,Z7356,Z2096,Z2096⟩,Z3093⟩,⟨⟨(R u79 Z340 79),Z5523,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,Z6680,Z1345,Z1345⟩,⟨Z2338,Z7682,Z2338,Z2338⟩,(R u127 Z3262 127)⟩,⟨⟨(R u76 Z613 76),(R (R Z5781 u36 36) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1512,Z6838,Z1512,Z1512⟩,(R u113 Z2531 113),Z3632⟩,⟨⟨(R u15 Z766 15),(R Z6084 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,Z7062,Z1901,Z1901⟩,(R u127 Z2840 127),(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5341 u22 22) u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1242,(R Z6486 u118 118),Z1242,Z1242⟩,⟨(R u42 Z2145 42),Z7431,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u65 Z434 65),Z5606,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z6721 u70 70),Z1394,Z1394⟩,⟨(R u42 Z2360 42),Z7722,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3324⟩,⟨⟨(R u79 Z658 79),Z5812,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1548 u86 86),(R Z6890 u70 70),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2594,Z3710⟩,⟨⟨(R u20 Z922 20),Z6132,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1929,Z7110,Z1929,Z1929⟩,(R u113 Z2940 113),(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5371 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1287 u81 81),Z6546,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2211,Z7592,Z2211,Z2211⟩,Z3175⟩,⟨⟨(R u76 Z496 76),(R (R Z5708 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),Z6768,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2394,Z7758,Z2394,Z2394⟩,Z3458⟩,⟨⟨Z704,Z5984,Z704,Z704⟩,⟨(R Z1628 u24 24),(R (R Z6980 u70 70) u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u20 Z2665 20),Z3763⟩,⟨⟨(R Z969 u81 81),Z6250,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1955,Z7132,Z1955,Z1955⟩,Z2992,(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5404 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z6608,Z1317,Z1317⟩,⟨Z2248,Z7644,Z2248,Z2248⟩,(R (R Z3224 u118 118) u128 128)⟩,⟨⟨(R u76 Z594 76),(R (R Z5757 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1490,Z6820,Z1490,Z1490⟩,⟨(R u40 Z2469 40),(R Z7842 u118 118),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3559⟩,⟨⟨(R u79 Z744 79),(R Z6038 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z7013 u70 70),Z1765,Z1765⟩,(R u113 Z2743 113),Z3861⟩,⟨⟨Z1065,Z6304,Z1065,Z1065⟩,⟨Z2029,Z7171,Z2029,Z2029⟩,(R u63 Z3036 63),(R (R Z5148 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5323 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1217 88),Z6448,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7365,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3097⟩,⟨⟨(R u79 Z346 79),(R (R Z5543 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z6688,Z1370,Z1370⟩,⟨Z2345,Z7689,Z2345,Z2345⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z617 76),(R (R Z5785 u36 36) u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1526 u22 22),Z6869,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u49 Z2542 49),Z3641⟩,⟨⟨(R u79 Z786 79),(R (R Z6094 u70 70) u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z7071,Z1911,Z1911⟩,(R u127 Z2849 127),(R (R Z4790 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5350 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1259 u17 17),Z6496,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u42 Z2149 42),Z7448,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5615 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),Z6732,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u42 Z2366 42),Z7727,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3372⟩,⟨⟨Z671,Z5831,Z671,Z671⟩,⟨(R Z1552 u86 86),(R Z6920 u70 70),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u49 Z2610 49),Z3719⟩,⟨⟨Z934,Z6150,Z934,Z934⟩,⟨Z1933,Z7115,Z1933,Z1933⟩,(R u113 Z2952 113),Z4873⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),Z139,Z139⟩,⟨(R u18 Z1293 18),Z6556,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2223,Z7629,Z2223,Z2223⟩,Z3188⟩,⟨⟨(R Z510 u106 106),(R (R Z5713 u36 36) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1439 76),Z6776,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2399 u106 106),(R Z7764 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3495⟩,⟨⟨Z713,Z5992,Z713,Z713⟩,⟨(R u88 Z1643 88),(R Z6987 u70 70),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R Z2694 u100 100),Z3773⟩,⟨⟨(R u20 Z979 20),Z6264,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z7144,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3004,(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5409 u22 22) u86 86),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1324,Z6620,Z1324,Z1324⟩,⟨(R u76 Z2287 76),Z7649,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z601 76),(R (R Z5763 u36 36) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1494,Z6825,Z1494,Z1494⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7852 u118 118),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R Z6052 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z7027 u70 70),Z1809,Z1809⟩,Z2767,Z3868⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6336,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u40 Z2038 40),Z7320,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3050 127),(R (R Z5153 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5329 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6460,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u42 Z2137 42),Z7389,(R u42 Z2137 42),(R u42 Z2137 42)⟩,Z3105⟩,⟨⟨(R u88 Z385 88),(R (R Z5548 u36 36) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1381,(R Z6704 u118 118),Z1381,Z1381⟩,⟨Z2350,Z7694,Z2350,Z2350⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z630 15),Z5792,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1532,Z6875,Z1532,Z1532⟩,(R u49 Z2547 49),Z3661⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6106,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1920 u97 97),Z7096,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2859,(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5358 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1265,Z6516,Z1265,Z1265⟩,⟨(R u42 Z2153 42),Z7573,(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5664 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z6737,Z1407,Z1407⟩,⟨Z2377,Z7731,Z2377,Z2377⟩,Z3378⟩,⟨⟨Z690,Z5891,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6931 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2624 113),Z3737⟩,⟨⟨Z960,(R Z6162 u118 118),Z960,Z960⟩,⟨(R u40 Z1937 40),Z7119,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u113 Z2958 113),Z4880⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u18 Z1299 18),Z6566,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2236,Z7634,Z2236,Z2236⟩,Z3197⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5723,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1470,Z6782,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7768 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3521⟩,⟨⟨(R Z721 u70 70),Z6012,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1712,(R Z6993 u70 70),Z1712,Z1712⟩,(R (R Z2698 u84 84) u100 100),Z3813⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z6276,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u40 Z1978 40),Z7160,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3013,Z5102⟩⟩,⟨⟨⟨(R Z271 u22 22),(R (R Z5413 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1333,Z6656,Z1333,Z1333⟩,⟨Z2318,Z7662,Z2318,Z2318⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z605 76),(R (R Z5767 u36 36) u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1499,Z6829,Z1499,Z1499⟩,(R u49 Z2514 49),Z3602⟩,⟨⟨(R u79 Z752 79),(R Z6060 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7032 u70 70) u118 118),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R Z2778 u22 22),Z3876⟩,⟨⟨(R Z1151 u24 24),Z6348,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2045 40),Z7338,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u127 Z3061 127),Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5335 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6476,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u42 Z2141 42),Z7396,(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3112⟩,⟨⟨(R u1 Z414 1),Z5580,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z6713 u70 70),Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z7709,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3319⟩,⟨⟨(R u79 Z647 79),Z5804,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1539,(R Z6881 u118 118),Z1539,Z1539⟩,(R u113 Z2569 113),Z3690⟩,⟨⟨(R u79 Z794 79),Z6120,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z1925 40),Z7106,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2912,(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1282 u81 81),Z6532,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u42 Z2159 42),Z7583,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z480 u12 12),(R (R Z5670 u36 36) u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1423 76),(R Z6746 u118 118),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2384,(R Z7746 u118 118),Z2384,Z2384⟩,Z3418⟩,⟨⟨Z695,Z5966,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6972 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2635 113),Z3758⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6234,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1941,Z7125,Z1941,Z1941⟩,Z2978,Z4898⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5386 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1306 18),Z6588,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2241,Z7639,Z2241,Z2241⟩,Z3209⟩,⟨⟨(R u79 Z555 79),Z5752,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,Z6807,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7836,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3538⟩,⟨⟨(R u15 Z727 15),(R Z6024 u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R Z6999 u70 70) u118 118),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R (R Z1760 u97 97) u100 100) u106 106)⟩,(R u49 Z2707 49),Z3847⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6284,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),Z7164,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3017 u106 106),Z5136⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5509,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1339 u82 82),Z6672,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2328,Z7678,Z2328,Z2328⟩,(R u127 Z3258 127)⟩,⟨⟨(R u76 Z609 76),(R (R Z5777 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1504,Z6834,Z1504,Z1504⟩,(R u113 Z2525 113),Z3616⟩,⟨⟨(R u79 Z757 79),(R Z6070 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u33 33),(R (R Z7036 u70 70) u118 118),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u63 Z2824 63),Z3881⟩,⟨⟨(R u88 Z1158 88),Z6412,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z7342,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,Z3071,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5316 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1174,Z6432,Z1174,Z1174⟩,⟨Z2099,Z7359,Z2099,Z2099⟩,Z3094⟩,⟨⟨(R u79 Z341 79),(R (R Z5532 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z6682 u118 118),Z1364,Z1364⟩,⟨Z2340,Z7684,Z2340,Z2340⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨(R u76 Z614 76),(R (R Z5782 u36 36) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1513,Z6842,Z1513,Z1513⟩,(R u113 Z2534 113),Z3633⟩,⟨⟨(R u15 Z767 15),(R Z6086 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1905,Z7065,Z1905,Z1905⟩,(R u127 Z2841 127),Z4763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1247,(R Z6488 u118 118),Z1247,Z1247⟩,⟨(R u42 Z2146 42),Z7433,(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z437 65),Z5607,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R Z6725 u70 70),Z1395,Z1395⟩,⟨(R u42 Z2361 42),Z7723,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3326⟩,⟨⟨(R u79 Z659 79),Z5815,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1549,(R Z6896 u70 70),Z1549,Z1549⟩,(R u49 Z2597 49),Z3715⟩,⟨⟨(R u20 Z923 20),Z6136,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1930,Z7112,Z1930,Z1930⟩,(R u113 Z2943 113),(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5372 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,Z6548,Z1288,Z1288⟩,⟨Z2212,Z7596,Z2212,Z2212⟩,Z3177⟩,⟨⟨(R u76 Z497 76),(R (R Z5709 u36 36) u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1432 76),Z6769,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2395 u106 106),Z7759,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3488⟩,⟨⟨Z707,Z5986,Z707,Z707⟩,⟨Z1629,(R Z6981 u70 70),Z1629,Z1629⟩,(R Z2668 u36 36),Z3764⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z6254,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7133,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z2995,(R (R Z5079 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5405 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1318,Z6610,Z1318,Z1318⟩,⟨(R u42 Z2254 42),Z7646,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R (R Z3225 u118 118) u128 128)⟩,⟨⟨(R u76 Z595 76),(R (R Z5758 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1491,Z6821,Z1491,Z1491⟩,⟨Z2477,(R Z7844 u118 118),Z2477,Z2477⟩,Z3560⟩,⟨⟨(R u79 Z745 79),(R Z6040 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,(R (R Z7014 u70 70) u118 118),Z1785,Z1785⟩,(R u113 Z2744 113),Z3863⟩,⟨⟨Z1069,Z6310,Z1069,Z1069⟩,⟨(R u40 Z2032 40),(R Z7172 u118 118),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u63 Z3037 63),(R (R Z5149 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5325 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1218 88),Z6452,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7374,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3099⟩,⟨⟨Z349,(R (R Z5545 u36 36) u100 100),Z349,Z349⟩,⟨Z1371,Z6692,Z1371,Z1371⟩,⟨Z2347,Z7691,Z2347,Z2347⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,(R (R Z5786 u36 36) u100 100),Z618,Z618⟩,⟨Z1527,Z6871,Z1527,Z1527⟩,(R u49 Z2544 49),Z3642⟩,⟨⟨(R u79 Z787 79),(R (R Z6096 u70 70) u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,Z7079,Z1912,Z1912⟩,(R u127 Z2850 127),(R (R Z4816 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5352 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1260 u17 17),Z6504,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u42 Z2150 42),Z7476,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5653 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z6733,Z1401,Z1401⟩,⟨(R u42 Z2367 42),(R Z7728 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3373⟩,⟨⟨Z682,Z5832,Z682,Z682⟩,⟨Z1553,(R Z6922 u70 70),Z1553,Z1553⟩,(R u113 Z2621 113),Z3722⟩,⟨⟨Z935,Z6152,Z935,Z935⟩,⟨Z1934,(R Z7116 u118 118),Z1934,Z1934⟩,(R u113 Z2953 113),Z4874⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),Z141,Z141⟩,⟨Z1294,Z6560,Z1294,Z1294⟩,⟨Z2224,Z7631,Z2224,Z2224⟩,Z3192⟩,⟨⟨(R u15 Z525 15),(R (R Z5714 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1442 u84 84),(R Z6777 u118 118),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2400 u106 106),Z7765,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3496⟩,⟨⟨Z716,Z5996,Z716,Z716⟩,⟨(R u88 Z1646 88),(R Z6988 u70 70),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R Z2695 u84 84),Z3774⟩,⟨⟨(R u20 Z980 20),Z6270,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1975 u70 70) u118 118),Z7151,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,Z3006,(R (R Z5086 u22 22) u86 86)⟩⟩,⟨⟨⟨Z262,(R (R Z5410 u22 22) u86 86),Z262,Z262⟩,⟨Z1326,(R Z6624 u118 118),Z1326,Z1326⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7650 u118 118),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u76 Z602 76),(R (R Z5764 u36 36) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1495,Z6826,Z1495,Z1495⟩,(R (R Z2505 u104 104) u128 128),Z3578⟩,⟨⟨(R u79 Z749 79),(R Z6054 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z7029 u70 70) u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R Z2775 u22 22),Z3873⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6340,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u40 Z2039 40),Z7331,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3051 127),(R (R Z5154 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5330 u22 22) u36 36) u86 86) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6464,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2138 42),Z7392,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3106⟩,⟨⟨(R u88 Z396 88),(R (R Z5549 u36 36) u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1382,Z6708,Z1382,Z1382⟩,⟨Z2351,(R Z7695 u118 118),Z2351,Z2351⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z634 15),Z5793,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1533,Z6877,Z1533,Z1533⟩,(R u49 (R u18 Z2548 18) 49),Z3663⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z6108,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1922 u97 97),Z7097,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u40 Z2871 40),Z4855⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5359 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1273,Z6520,Z1273,Z1273⟩,⟨(R u42 Z2154 42),Z7575,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3153 127)⟩,⟨⟨Z455,(R (R Z5666 u36 36) u100 100),Z455,Z455⟩,⟨(R u20 Z1409 20),Z6738,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2378,Z7743,Z2378,Z2378⟩,Z3380⟩,⟨⟨Z691,Z5938,Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6966 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2632 113),Z3739⟩,⟨⟨Z961,(R Z6164 u118 118),Z961,Z961⟩,⟨(R u40 Z1938 40),Z7120,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z2961,Z4881⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u18 Z1302 18),Z6568,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2237,Z7635,Z2237,Z2237⟩,Z3198⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5724,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1471,Z6787,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7810 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3524⟩,⟨⟨(R Z722 u70 70),Z6016,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z6996 u70 70),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R (R Z2699 u84 84) u100 100),Z3816⟩,⟨⟨(R u20 Z990 20),Z6278,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2015,(R Z7161 u118 118),Z2015,Z2015⟩,(R Z3014 u106 106),(R (R Z5105 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5414 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1335 u82 82),Z6660,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2319,(R Z7665 u118 118),Z2319,Z2319⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z606 76),(R (R Z5774 u36 36) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1500,Z6830,Z1500,Z1500⟩,(R u49 Z2515 49),Z3613⟩,⟨⟨(R u79 Z753 79),(R Z6062 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u97 97),(R Z7033 u70 70),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2779 u22 22),Z3878⟩,⟨⟨(R Z1153 u24 24),Z6404,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2046 40),Z7339,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u127 Z3062 127),Z5161⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5336 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,Z6480,Z1235,Z1235⟩,⟨(R u42 Z2142 42),Z7422,(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3113⟩,⟨⟨(R u1 Z415 1),Z5583,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R Z6715 u70 70),Z1390,Z1390⟩,⟨(R u42 Z2355 42),(R Z7710 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3320⟩,⟨⟨(R u79 Z648 79),Z5807,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z6882,Z1542,Z1542⟩,(R u113 Z2570 113),Z3691⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z6124,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u40 Z1926 40),Z7107,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u49 Z2920 49),(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5364 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1283 u81 81),Z6536,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2189,Z7584,Z2189,Z2189⟩,(R u127 Z3164 127)⟩,⟨⟨(R u76 Z486 76),(R (R Z5671 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1424,Z6747,Z1424,Z1424⟩,⟨Z2388,Z7754,Z2388,Z2388⟩,Z3451⟩,⟨⟨Z696,Z5968,Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6974 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2636 113),Z3759⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6242,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1942,(R Z7126 u118 118),Z1942,Z1942⟩,(R u42 Z2981 42),Z4899⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5388 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u18 Z1308 18),Z6592,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2242,Z7640,Z2242,Z2242⟩,Z3210⟩,⟨⟨(R u79 Z556 79),(R (R Z5753 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,Z6817,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7839,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3543⟩,⟨⟨(R u15 Z731 15),Z6028,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z7000 u70 70),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R u49 Z2719 49),Z3854⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z6286 u118 118),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2025 u104 104),Z7166,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3018,(R (R Z5138 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z5510,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1340 u82 82),Z6674,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2329,Z7679,Z2329,Z2329⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 Z610 76),(R (R Z5778 u36 36) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1506,Z6835,Z1506,Z1506⟩,(R u113 Z2526 113),Z3618⟩,⟨⟨(R u15 Z760 15),(R Z6078 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u33 33),Z7056,(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R u63 Z2826 63),Z3882⟩,⟨⟨(R u88 Z1159 88),Z6416,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z7348,Z2083,Z2083⟩,Z3085,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1181,Z6436,Z1181,Z1181⟩,⟨(R Z2109 u33 33),(R Z7360 u118 118),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3095⟩,⟨⟨(R u79 Z343 79),Z5533,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z6684 u118 118),Z1366,Z1366⟩,⟨Z2341,Z7686,Z2341,Z2341⟩,(R u63 Z3265 63)⟩,⟨⟨(R u76 Z615 76),(R (R Z5783 u36 36) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1516,Z6847,Z1516,Z1516⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3635⟩,⟨⟨(R u15 Z768 15),(R Z6088 u70 70),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1906,Z7067,Z1906,Z1906⟩,(R u127 Z2846 127),Z4764⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5343 u22 22) u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1248,Z6492,Z1248,Z1248⟩,⟨(R u42 Z2147 42),Z7440,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R Z3122 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5609 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1396 20),(R Z6728 u70 70),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2362,Z7724,Z2362,Z2362⟩,Z3352⟩,⟨⟨(R u79 Z660 79),Z5816,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u86 86),(R Z6898 u70 70),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2598 49),Z3716⟩,⟨⟨(R u20 Z924 20),Z6140,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1931,Z7113,Z1931,Z1931⟩,(R u113 Z2946 113),Z4868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1290 18),Z6550,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2217,Z7624,Z2217,Z2217⟩,Z3182⟩,⟨⟨(R u76 Z499 76),(R (R Z5711 u36 36) u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1433,Z6773,Z1433,Z1433⟩,⟨(R Z2396 u106 106),(R Z7761 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3491⟩,⟨⟨Z709,Z5988,Z709,Z709⟩,⟨(R Z1630 u24 24),(R Z6982 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2678,Z3765⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z6256,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R (R Z1972 u70 70) u104 104),Z7134,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z2998,(R (R Z5083 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5406 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1320,Z6612,Z1320,Z1320⟩,⟨(R u76 Z2275 76),Z7647,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R Z3227 u118 118) u128 128)⟩,⟨⟨(R u76 Z599 76),(R (R Z5759 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1492,Z6823,Z1492,Z1492⟩,⟨(R (R Z2501 u104 104) u128 128),Z7845,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3563⟩,⟨⟨(R u79 Z746 79),(R Z6042 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7024 u70 70),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u113 Z2745 113),Z3864⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6312,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u40 Z2033 40),Z7304,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u127 Z3045 127),(R (R Z5151 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5327 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1228 88),Z6454,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7385,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3100⟩,⟨⟨Z353,(R (R Z5546 u36 36) u100 100),Z353,Z353⟩,⟨Z1375,(R Z6696 u118 118),Z1375,Z1375⟩,⟨Z2348,Z7692,Z2348,Z2348⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5787 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,(R Z6872 u118 118),Z1529,Z1529⟩,(R u49 (R u18 Z2545 18) 49),Z3644⟩,⟨⟨(R u79 Z788 79),(R Z6098 u70 70),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u97 97),Z7081,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 Z2852 127),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1262,Z6512,Z1262,Z1262⟩,⟨(R u42 Z2151 42),Z7487,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z449 65),Z5654,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),Z6735,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2368,Z7729,Z2368,Z2368⟩,Z3375⟩,⟨⟨Z688,Z5833,Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6929 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2622 113),Z3733⟩,⟨⟨Z936,Z6156,Z936,Z936⟩,⟨(R u40 Z1935 40),Z7117,(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R u113 Z2955 113),Z4875⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z1296 18),(R Z6562 u118 118),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2229,(R Z7632 u118 118),Z2229,Z2229⟩,Z3194⟩,⟨⟨(R u15 Z531 15),(R (R Z5715 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z6778,Z1447,Z1447⟩,⟨Z2401,(R Z7766 u118 118),Z2401,Z2401⟩,Z3510⟩,⟨⟨(R Z718 u70 70),Z6000,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u88 Z1649 88),(R Z6989 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R (R Z2696 u84 84) u100 100),Z3794⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z6272,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z7158,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,Z3009,(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5411 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1327,Z6628,Z1327,Z1327⟩,⟨Z2295,Z7651,Z2295,Z2295⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z603 76),(R (R Z5765 u36 36) u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1496,(R Z6827 u118 118),Z1496,Z1496⟩,(R u49 Z2510 49),Z3589⟩,⟨⟨(R u79 Z750 79),(R Z6056 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7030 u70 70),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R Z2776 u22 22),Z3874⟩,⟨⟨(R Z1075 u81 81),(R Z6342 u118 118),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 Z2040 40),Z7332,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3056 127),(R (R Z5155 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5331 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6472,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2139 42),Z7394,(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z3107⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5550 u36 36) u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1383,(R Z6710 u118 118),Z1383,Z1383⟩,⟨Z2352,Z7696,Z2352,Z2352⟩,Z3317⟩,⟨⟨(R u79 Z645 79),Z5794,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,Z6878,Z1536,Z1536⟩,(R u49 (R u18 Z2550 18) 49),Z3665⟩,⟨⟨(R u79 Z792 79),Z6110,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1923 u97 97),Z7102,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u88 Z2892 88),(R (R Z4859 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5361 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1274,Z6522,Z1274,Z1274⟩,⟨(R u42 Z2155 42),(R Z7576 u118 118),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3154 127)⟩,⟨⟨Z459,(R (R Z5667 u36 36) u100 100),Z459,Z459⟩,⟨(R u20 Z1412 20),Z6742,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2382,Z7744,Z2382,Z2382⟩,Z3405⟩,⟨⟨Z693,(R Z5956 u70 70),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6970 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2633 113),Z3741⟩,⟨⟨Z962,Z6166,Z962,Z962⟩,⟨(R u40 Z1939 40),Z7122,(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z2965,Z4890⟩⟩,⟨⟨⟨Z194,(R (R Z5384 u22 22) u86 86),Z194,Z194⟩,⟨(R u18 Z1303 18),Z6580,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2238,Z7637,Z2238,Z2238⟩,Z3200⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5741,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1478,Z6790,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7812,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3525⟩,⟨⟨(R Z723 u70 70),Z6018,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1757,(R Z6997 u70 70),Z1757,Z1757⟩,Z2700,Z3817⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z6280,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2016,Z7162,Z2016,Z2016⟩,(R Z3015 u106 106),(R (R Z5117 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R (R Z5421 u36 36) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1336 u82 82),Z6664,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2326,Z7673,Z2326,Z2326⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z607 76),(R (R Z5775 u36 36) u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1501,Z6831,Z1501,Z1501⟩,(R u49 Z2518 49),Z3614⟩,⟨⟨(R u79 Z754 79),(R Z6064 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R Z7034 u70 70) u118 118),Z1871,Z1871⟩,Z2806,Z3879⟩,⟨⟨(R Z1154 u24 24),Z6408,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2050 40),Z7340,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3063 127),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5339 u22 22) u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1236,Z6482,Z1236,Z1236⟩,⟨(R u42 Z2143 42),Z7423,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3117⟩,⟨⟨(R u1 Z426 1),Z5587,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R Z6719 u70 70),Z1392,Z1392⟩,⟨Z2358,Z7718,Z2358,Z2358⟩,Z3321⟩,⟨⟨(R u79 Z656 79),Z5808,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1545,(R Z6883 u118 118),Z1545,Z1545⟩,(R u113 Z2575 113),Z3697⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z6128,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u40 Z1927 40),Z7108,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u49 Z2921 49),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5368 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1285 u81 81),Z6538,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2191,Z7585,Z2191,Z2191⟩,(R u127 Z3165 127)⟩,⟨⟨(R u76 Z488 76),Z5679,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1426 76),Z6764,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2389,Z7755,Z2389,Z2389⟩,Z3452⟩,⟨⟨Z697,Z5972,Z697,Z697⟩,⟨Z1606,(R Z6977 u70 70),Z1606,Z1606⟩,Z2645,Z3760⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6246,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1943,Z7127,Z1943,Z1943⟩,(R u42 Z2984 42),(R (R Z5074 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5389 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1311,(R Z6596 u118 118),Z1311,Z1311⟩,⟨(R u42 Z2243 42),(R Z7641 u118 118),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3213⟩,⟨⟨(R u79 Z557 79),(R (R Z5755 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z6818,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7840 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3553⟩,⟨⟨(R u79 Z742 79),(R Z6030 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R Z7011 u70 70),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,(R u113 Z2738 113),Z3858⟩,⟨⟨Z1063,Z6290,Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z7169,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3024 63),Z5143⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z5511 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z6676,Z1341,Z1341⟩,⟨Z2330,(R Z7680 u118 118),Z2330,Z2330⟩,(R u127 Z3260 127)⟩,⟨⟨(R u76 Z611 76),(R (R Z5779 u36 36) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1507,Z6836,Z1507,Z1507⟩,(R u113 Z2527 113),Z3619⟩,⟨⟨(R u15 Z761 15),(R Z6080 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,Z7057,Z1899,Z1899⟩,(R u127 Z2834 127),Z3886⟩,⟨⟨(R u88 Z1161 88),Z6420,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2084 42),Z7350,(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3091,(R (R Z5313 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27739 ok27739)
