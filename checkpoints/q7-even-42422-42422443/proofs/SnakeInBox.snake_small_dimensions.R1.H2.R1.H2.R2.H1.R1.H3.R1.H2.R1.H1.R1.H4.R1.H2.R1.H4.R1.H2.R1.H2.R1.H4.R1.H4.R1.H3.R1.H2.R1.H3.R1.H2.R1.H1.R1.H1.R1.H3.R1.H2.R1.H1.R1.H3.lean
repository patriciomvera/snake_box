import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 1062926485121990668) (lf 57349)) (node (lf 6862972516324592599178) (lf 981902379597906006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 47834460741651) (lf 1135001672419541036) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974509) (lf 1004418177973239864) (lf 1974509) (lf 1974509))) (node (node (lf 109960357789828) (lf 3383707) (lf 972878685722312742) (lf 109960357789828)) (node (lf 4094074901) (lf 109956800512016) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357895706) (lf 100062001266742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122665) (lf 115455701016658) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 10939367452) (lf 9002956961756329164850) (lf 12013707411)) (node (lf 68723570860061) (lf 109956800512024) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976194) (lf 1117024657037197396) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1153060609204256988) (lf 7305676339897124077576) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736230924) (lf 900827139937992756) (lf 972888583340376132) (lf 85837127663781805736230924)) (node (lf 13490512069) (lf 113255335444508) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 1062972117002059788) (lf 15906726091) (lf 15906726091)) (node (lf 3473689) (lf 1098953083654569992) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1204363) (lf 3391835) (lf 801722104512135188) (lf 1204363)) (node (lf 11611234445) (lf 1879244816) (lf 11611234445) (lf 11611234445)) (node (lf 1089988771729391762) (lf 900815588623450158) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 122610311200828) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 100066497314832) (lf 990910676418134054) (lf 13624254603)) (node (lf 101717107957927) (lf 119853210615824) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 109957605916744) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284664) (lf 1062972122370768988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980840614172431630340) (lf 810742501865848876) (lf 8117450199120411656248) (lf 83418980840614172431630340)) (node (lf 565315) (lf 981902372551442456) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1004393985495842824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 828737102253850632) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 963877534855512118) (lf 1062957271447568452) (lf 1269903)) (node (lf 58829979639883) (lf 6715398563727063498796) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792233005) (lf 122610043224084) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375401) (lf 8707610877302113878028) (lf 3375401) (lf 3375401)))) (node (node (node (lf 565253) (lf 3195235) (lf 7453367392674450538516) (lf 565253)) (node (lf 16040452263) (lf 94560953008144) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 9150404814656219037748) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187076642734132) (lf 122608700686404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 94567463469188) (lf 10938974232) (lf 1062942977796046890) (lf 94567463469188)) (node (lf 3825655833) (lf 783720896249823256) (lf 3825655833) (lf 3825655833)) (node (lf 68725718556749) (lf 6443139148) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250203) (lf 8117197971152999383048) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 963877534184423468) (lf 1098997068683182136) (lf 14429642887)) (node (lf 125907571875973) (lf 963864884028997660) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 990866690986729480) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 74773770502152) (lf 17249018097) (lf 17249018097))) (node (node (lf 434181) (lf 107214866743354) (lf 8707854105766852788298) (lf 434181)) (node (lf 42336231399437) (lf 810742497369554988) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 1004418176765280294) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506487) (lf 8707691942095406694412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 118757188763668) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 1116987273641295888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136903762043081) (lf 1080962874132299828) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147447) (lf 1099000917913403462) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837190347636870) (lf 119859854393368) (lf 118759201669170) (lf 927837190347636870)) (node (lf 94905178124558541550665754) (lf 95663149137944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1135043453861691468) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 6272640657369000624136) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 927848737299611694) (lf 1062960569982206012) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 1116991671687872540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274569) (lf 1004403881369075724) (lf 7047274569) (lf 7047274569)) (node (lf 3178765) (lf 909801898499457032) (lf 3178765) (lf 3178765))) (node (node (lf 3825524745) (lf 136352529055820) (lf 1098999269853921372) (lf 3825524745)) (node (lf 13893198023) (lf 9298059827641410191404) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 122606955855914) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 972888579582279692) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 7231871355800711905300) (lf 155655)) (node (lf 8633913991695749628042) (lf 119859854442586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 1116987273641721900) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 101162049855544) (lf 7852679251) (lf 7852679251))) (node (node (lf 13422895236) (lf 3506559) (lf 118758396362790) (lf 13422895236)) (node (lf 101716973740181) (lf 117653516156944) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 1135007169977778230) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 1099000918718709842) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 117658683621404) (lf 990889781536456754) (lf 12013756563)) (node (lf 68723570745373) (lf 131948912148504) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 1080983764853325914) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 765686710423339016) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 981891933230809140) (lf 9002920942854914785348) (lf 778273)) (node (lf 119310502125705) (lf 119852807913500) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250187) (lf 1004403881905946644) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3244381) (lf 7231952420594004721684) (lf 1597587)) (node (lf 129753983303820) (lf 100059182202896) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045651) (lf 927837186387722286) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 129749620613180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 109964249595920) (lf 990883184466690086) (lf 13624369291)) (node (lf 135802102669479) (lf 95660598853656) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294605) (lf 981894676372734024) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056315) (lf 134148204068959) (lf 2056315) (lf 2056315))) (node (node (lf 12080816274) (lf 837764099630121004) (lf 972886383511781432) (lf 12080816274)) (node (lf 1614019) (lf 131948912312344) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 74773166522376) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 7748461248061741924360) (lf 2023647) (lf 2023647))) (node (node (lf 999887088542466190) (lf 1080963977066709046) (lf 972892981521170502) (lf 999887088542466190)) (node (lf 99740291179273090748661770) (lf 783720898799976492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824868412175078228012) (lf 122605479460884) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3309867) (lf 972870987395973132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 882786897804951572) (lf 10000375941)) (node (lf 1433773) (lf 5637373968) (lf 1433773) (lf 1433773)) (node (lf 103367511432038389123694614) (lf 900818887158333492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028069) (lf 909835982755938374) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 94567463469188) (lf 94562496643096) (lf 891806191687614506) (lf 94567463469188)) (node (lf 8120639541) (lf 900814488306286616) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983244) (lf 981902372551442508) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2072701) (lf 6124985639985762959368) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 107213927219244) (lf 891820483057057852) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 1135001672419213340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 122604674154504) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 7748515291257270468616) (lf 3187075) (lf 3187075))) (node (node (lf 3691372583) (lf 109964249694280) (lf 9003074068540780544074) (lf 3691372583)) (node (lf 59929625468997) (lf 7379517379178834346028) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 122606687420454) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 118756651532300) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 8707854076080038838292) (lf 11208351879)) (node (lf 1482805) (lf 900818886352863248) (lf 1482805) (lf 1482805)) (node (lf 136354006221000) (lf 981883681256456244) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130803) (lf 122610043666506) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 131954482479128) (lf 7305793456577180106802) (lf 10035172900632860393480)) (node (lf 138001260109979) (lf 98961147199512) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337444088922204) (lf 1080977167783460942) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105067245805) (lf 7231871349203642138632) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 14496366652) (lf 14698373275)) (node (lf 127008023109831) (lf 102260219002908) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 891789698409218060) (lf 8121098345) (lf 8121098345)) (node (lf 3375377) (lf 8117513223126915891208) (lf 3375377) (lf 3375377))) (node (node (lf 860217) (lf 981897981551394894) (lf 1062970465587101788) (lf 860217)) (node (lf 16040714383) (lf 981879282807177260) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 1004410480989077554) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 9002920912068589207564) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 747678908983590932) (lf 1138821)) (node (lf 7315234859) (lf 131952334995552) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222141603906) (lf 810743596075876398) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 108858027065404) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885804043) (lf 10938974224) (lf 972885282792177702) (lf 2885804043)) (node (lf 101167217918100) (lf 138546787221520) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407855771) (lf 1080966172667183162) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554777) (lf 14967046248) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944596496403) (lf 13087014940) (lf 990893079265771576) (lf 15944596496403)) (node (lf 11658900734476825231388) (lf 113256140750872) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1892547) (lf 1135043453861691488) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 7231925392399170682888) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1080962874132160564) (lf 9002956971651933814852) (lf 188431)) (node (lf 14564270217) (lf 138546787287068) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 1004410478975811604) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 8707529812508821061644) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 828743702276407316) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 113254932348944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 1080959575597416494) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1004413780731969604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 24740957921293) (lf 117660831105040) (lf 7231925411090868355114) (lf 24740957921293)) (node (lf 1107986675685277862) (lf 5100503064) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398229021) (lf 963883575726948428) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255332411) (lf 6272523563778688778248) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 900827139401121836) (lf 8707773031077955321912) (lf 1237015)) (node (lf 1613893) (lf 1135039055815114776) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 891787499385962504) (lf 893029) (lf 893029)) (node (lf 8658067569) (lf 8707691939896383438856) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 900827140340645946) (lf 8117513259410799607882) (lf 6509830173)) (node (lf 120410416439435) (lf 6715425585324827770924) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639725) (lf 801731999512805414) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506479) (lf 7453286323483111211020) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3309933) (lf 8117477200926966628372) (lf 1105927)) (node (lf 16107552940) (lf 810742494416699408) (lf 16107552940) (lf 16107552940)) (node (lf 135804250415303) (lf 981883680853688372) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863588) (lf 118760544133190) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973575) (lf 107214463729688) (lf 1098997067743658026) (lf 1140973575)) (node (lf 136901614297269) (lf 963864884028997656) (lf 136901614297269) (lf 136901614297269)) (node (lf 16913244378) (lf 119853210615884) (lf 16913244378) (lf 16913244378)) (node (lf 68727732019261) (lf 666607515668217864) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330428896601853558792) (lf 1135001675037114412) (lf 107759119401020) (lf 10330428896601853558792)) (node (lf 56630687899719) (lf 819754091852234780) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 1099000913752653832) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 8707745983091911983112) (lf 3252619) (lf 3252619))) (node (node (lf 819750800901554310) (lf 1117002671837872200) (lf 1098997070428012626) (lf 819750800901554310)) (node (lf 12249052438445024641036) (lf 9150404810258172526636) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449731119) (lf 122606955495466) (lf 7449731119) (lf 7449731119)) (node (lf 3326269) (lf 7453367388276404027404) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1140924423) (lf 3449251) (lf 765703200144965670) (lf 1140924423)) (node (lf 64325524299827) (lf 981883680853491728) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 1135006070466150452) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 122609103339594) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971768328) (lf 107214061027356) (lf 8117450195821876772914) (lf 1224996691971768328)) (node (lf 137451504287898) (lf 98962489376792) (lf 137451504287898) (lf 137451504287898)) (node (lf 1585337444088922144) (lf 981902372551442516) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719069) (lf 972868788104249352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 1080959579020197934) (lf 1062970465587003452) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 113254932774940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 945832893937762316) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 990910674404868104) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 117660831105108) (lf 1400875) (lf 1400875)) (node (lf 1687752) (lf 1135001672419475500) (lf 1687752) (lf 1687752)) (node (lf 1657395039200723052) (lf 122607492726834) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162443) (lf 9002956940865608237068) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 801722101559345172) (lf 1138823)) (node (lf 4094009357) (lf 138549404860512) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222074355730) (lf 9297969756748374245422) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 122609640030268) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 95668450738192) (lf 9002893904764476096550) (lf 5033517067)) (node (lf 1499191) (lf 6443139088) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 109957605851208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 134155385634932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46730922074117) (lf 138549404860444) (lf 7305793459875714990136) (lf 46730922074117)) (node (lf 1515681) (lf 6443139096) (lf 1515681) (lf 1515681)) (node (lf 1925283) (lf 630578720997998600) (lf 1925283) (lf 1925283)) (node (lf 2105595) (lf 8117369107938839773192) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 900827140072210486) (lf 1098997069488488516) (lf 1319067)) (node (lf 58829174317131) (lf 1135026961187029020) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722662989) (lf 1004413777510744084) (lf 62129722662989) (lf 62129722662989)) (node (lf 3227941) (lf 747674507984289804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3490145) (lf 118757188403220) (lf 106501)) (node (lf 11745452199) (lf 6442647568) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 819754093328646196) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 122610043617348) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 81000834017446539126980612) (lf 131952334995472) (lf 828755796904312874) (lf 81000834017446539126980612)) (node (lf 1515577) (lf 119852807454744) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 1117005965339246668) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 7305541231908302716936) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 927848737165393964) (lf 9002956965054864048184) (lf 5838921751)) (node (lf 97926681115943860034904130) (lf 900814488306286620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 945830694914506760) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 909801896486076424) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 107214866645050) (lf 118760812642378) (lf 1368227)) (node (lf 1053962173196812426) (lf 7600869300864496861228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 882796792805621798) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277107) (lf 7453313345080875483148) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 8117513229723985657876) (lf 2617368583)) (node (lf 11289920815357093109778) (lf 927836086473162768) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8191327264458147414166) (lf 1135006070465986612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 108858631249990) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301723143) (lf 10939367448) (lf 972878686527619122) (lf 5301723143)) (node (lf 1531963) (lf 1116987273641295896) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 136347495694412) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 8117233999950018412552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 945866977925742652) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 963869282075574300) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 1004393985764278284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 8707754990291166740488) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 119859854393420) (lf 1062964968028962898) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 900814488574951468) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 1004418177033715754) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 8707745985290935238668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 7231925408891845099558) (lf 40133852274697)) (node (lf 4094107701) (lf 1135006070465789968) (lf 4094107701) (lf 4094107701)) (node (lf 67626072694859) (lf 100061195894838) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577650871) (lf 118761349439570) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 107214597963804) (lf 909824988243640370) (lf 5570207763)) (node (lf 33539064504349) (lf 1080963973643681816) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 1080983764853276756) (lf 876647) (lf 876647)) (node (lf 1153060609606975724) (lf 9002758780282980319240) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 1135002774548742190) (lf 972886384317087812) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 6443073564) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 990868890211549196) (lf 7449960491) (lf 7449960491)) (node (lf 3293461) (lf 990866691792273416) (lf 3293461) (lf 3293461))) (node (node (lf 10994736881380184383498) (lf 131948912214083) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1966280) (lf 963864884029325356) (lf 1966280) (lf 1966280)) (node (lf 16175194349) (lf 882806688410271800) (lf 16175194349) (lf 16175194349)) (node (lf 3293515) (lf 1098997065730392076) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 1098955282677825548) (lf 90117)) (node (lf 8633913991695816810658) (lf 117658683703382) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63228026200147) (lf 963864884700430380) (lf 63228026200147) (lf 63228026200147)) (node (lf 2105585) (lf 118759604609080) (lf 2105585) (lf 2105585))) (node (node (lf 109960357789828) (lf 3408255) (lf 828753597881057318) (lf 109960357789828)) (node (lf 7852236853) (lf 109957605818384) (lf 7852236853) (lf 7852236853)) (node (lf 121510733439179) (lf 1080963973643927606) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 122609640210514) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 113262784528412) (lf 990910677223440434) (lf 14161191059)) (node (lf 33538661785629) (lf 5637767192) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 1135039055815114836) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 7453250292487068925960) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 927848737702264884) (lf 8117477227315245695044) (lf 270363)) (node (lf 119310502125765) (lf 963883575726948380) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 1004393986301149204) (lf 15906726059) (lf 15906726059)) (node (lf 3490073) (lf 9003074032256896827400) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3440987) (lf 8707664924895688933396) (lf 1335435)) (node (lf 15906218155) (lf 94560952975376) (lf 15906218155) (lf 15906218155)) (node (lf 1089990970752647314) (lf 95663149383726) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 6979838012) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 107214597963792) (lf 118758396723238) (lf 11476787339)) (node (lf 101717107957911) (lf 1135026961187029008) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 1080973869248577608) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521802424) (lf 1099000919389798492) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 83418980840616371454885892) (lf 878300894926897196) (lf 882806689014251576) (lf 83418980840616371454885892)) (node (lf 581699) (lf 117654187327512) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 828737104602660872) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 7231952413996934955016) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 981891933365026870) (lf 1098986069003403332) (lf 1826971)) (node (lf 50033081278475) (lf 7379481350381815316524) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824881924623630630956) (lf 990873288258060308) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162411) (lf 9002758782482003574796) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 7748515297854340235284) (lf 9463472261)) (node (lf 96218744414351) (lf 98959536390160) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 837768491838160948) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028083) (lf 1062957271447494724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9463480452) (lf 4496523288) (lf 7305793452179133595690) (lf 9463480452)) (node (lf 8120639543) (lf 810742494416699416) (lf 8120639543) (lf 8120639543)) (node (lf 51132995575837) (lf 131948912214092) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250171) (lf 630578721601978376) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 981879287706239020) (lf 990893080071340088) (lf 14429905047)) (node (lf 125357748953282) (lf 94564442800156) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449944167) (lf 990866691188293640) (lf 7449944167) (lf 7449944167)) (node (lf 2105593) (lf 1062924286098374664) (lf 2105593) (lf 2105593))) (node (node (lf 827445) (lf 1080966176089964602) (lf 9003002010946742485066) (lf 827445)) (node (lf 59929625469003) (lf 8855247897879028072492) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399366828) (lf 122610043371558) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3522871) (lf 882782497342455820) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 1062968269248233492) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 1135001672419213328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136354006221000) (lf 1135006070466052148) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986896951) (lf 945866978798223434) (lf 7986896951) (lf 7986896951))) (node (node (lf 9346855575561) (lf 10939531288) (lf 97863514685490) (lf 9346855575561)) (node (lf 94905178124558541550600218) (lf 819754091852234776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 963883575726997582) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 6567788562548890320904) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 95668451049518) (lf 115455700910140) (lf 14698111123)) (node (lf 118211393167559) (lf 100060658843676) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584161893) (lf 76972189777932) (lf 7584161893) (lf 7584161893)) (node (lf 3244301) (lf 8707773004689676255240) (lf 3244301) (lf 3244301))) (node (node (lf 7046897703) (lf 138551552344140) (lf 129756868477032) (lf 7046897703)) (node (lf 16040714443) (lf 927836086473424940) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 1062942977796333610) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 8117477196528920117260) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3162451) (lf 7748380189865518874644) (lf 155659)) (node (lf 1417261) (lf 1080983768276009050) (lf 1417261) (lf 1417261)) (node (lf 50033618214931) (lf 9298276000423524368428) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 122607895380024) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 3539327) (lf 91266444918822) (lf 1138699)) (node (lf 134702591025331) (lf 6443073552) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 102260219150394) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 120960775348316) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 117660831105052) (lf 1062947375842918450) (lf 14161240211)) (node (lf 11658617006051033448476) (lf 136347495530520) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1876131) (lf 1117012562409160794) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 8707628889501600137224) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 98966986031156) (lf 972892981386952772) (lf 221207)) (node (lf 14564270277) (lf 6443139100) (lf 14564270277) (lf 14564270277)) (node (lf 16846250155) (lf 81370236289044) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7748461254658811691028) (lf 7158066364012550996100)) (node (lf 1433647) (lf 102258473893904) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 963865983540953134) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 891820484734795844) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 10939367440) (lf 9003001991155533185062) (lf 13624500363)) (node (lf 135802102669463) (lf 98959536390168) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605909) (lf 1135017065582428232) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 134155384815720) (lf 8389615707) (lf 8389615707))) (node (node (lf 98966046916740) (lf 878304193461829676) (lf 891813888269008952) (lf 98966046916740)) (node (lf 1630403) (lf 136347495694360) (lf 1630403) (lf 1630403)) (node (lf 860261) (lf 122604673794056) (lf 860261) (lf 860261)) (node (lf 1958111) (lf 972878683709046792) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 1080971125167358006) (lf 118760544206918) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 783720899605282860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623227781164) (lf 1062930883168428052) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3326251) (lf 765688909446594572) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 8707745989688981749780) (lf 13221601413)) (node (lf 16174669997) (lf 6442680336) (lf 16174669997) (lf 16174669997)) (node (lf 119311441748167) (lf 8855337974269622157364) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028021) (lf 1004413780866187334) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11543879812) (lf 107213926793240) (lf 972892979642122282) (lf 11543879812)) (node (lf 66524279119897) (lf 94563100622872) (lf 66524279119897) (lf 66524279119897)) (node (lf 105181121531399715726917660) (lf 117654187327564) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727732084845) (lf 6272559592575707807752) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84626873552489231146975240) (lf 1116987276527599660) (lf 909834881834975292) (lf 84626873552489231146975240)) (node (lf 125357547602052) (lf 810743593928343580) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 1062924286098661384) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 972885280778911752) (lf 3195139) (lf 3195139))) (node (node (lf 6912663591) (lf 963880284506996808) (lf 990910679370924114) (lf 6912663591)) (node (lf 51132458639373) (lf 819749695282135084) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1062940778773078054) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 990868890009960460) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 9003001981259928535060) (lf 11208417415)) (node (lf 3825639475) (lf 98961147199504) (lf 3825639475) (lf 3825639475)) (node (lf 136354006221000) (lf 8855419039062914973748) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130791) (lf 990902975072010314) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224988445433233416) (lf 138549404860440) (lf 7453367409167124955186) (lf 1224988445433233416)) (node (lf 138001260044443) (lf 98961684070424) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585320401457348640) (lf 963883576398102606) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245789) (lf 7305658325498614562824) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 981886983751221386) (lf 981891932828155950) (lf 129756868476988) (lf 981886983751221386)) (node (lf 8486466157489772093634) (lf 109956263641116) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584161865) (lf 1004411577950584844) (lf 7584161865) (lf 7584161865)) (node (lf 3408145) (lf 945830695518486536) (lf 3408145) (lf 3408145))) (node (node (lf 860169) (lf 113262784675918) (lf 1098999263142936668) (lf 860169)) (node (lf 8781650092016033906830) (lf 94564443062316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 1004411580500721714) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 972892977628856332) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 9002758786880050085908) (lf 1204357)) (node (lf 33538124898317) (lf 131954482479200) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 810743596881182766) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332403) (lf 122608834625596) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033287691) (lf 13086457872) (lf 8117450189224807006246) (lf 5033287691)) (node (lf 134152768102578) (lf 113256140750864) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407790235) (lf 981886979791339578) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554745) (lf 129756868477023) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944596496389) (lf 131952334995484) (lf 101162049568824) (lf 15944596496389)) (node (lf 516155) (lf 1135020364117164056) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 122605479125012) (lf 1892515) (lf 1892515)) (node (lf 974943) (lf 7453286321284087955464) (lf 974943) (lf 974943))) (node (node (lf 778263) (lf 1135006070465912884) (lf 990910678431400004) (lf 778263)) (node (lf 972888033719779464) (lf 981902372551442460) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930667) (lf 891794096455729172) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 6272640659568023879692) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73733) (lf 3408225) (lf 9002839851673342902292) (lf 73733)) (node (lf 11142328850567594852390) (lf 5637341200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 1116988373153251374) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 945863680263340100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42333143965709) (lf 119859854393360) (lf 801734199140040746) (lf 42333143965709)) (node (lf 1107986675685277846) (lf 113254932381720) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605853) (lf 981897974504865868) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 6789032397843495747592) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 94568939356204) (lf 972892980581646392) (lf 3691192343)) (node (lf 46734412161093) (lf 783720896249823260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1004411577682149384) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 9002839845076273135624) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214797329) (lf 102265520750650) (lf 945866979402203210) (lf 2214797329)) (node (lf 1053962173398212802) (lf 6862999537914772619308) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 1004400584578973734) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522863) (lf 801717706465624076) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3342701) (lf 909808495569223700) (lf 1543577607)) (node (lf 1466419) (lf 819749693805658128) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 98962489573428) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298276040563618513076) (lf 122610043633734) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154255887) (lf 107214597963800) (lf 1062942977796407338) (lf 3154255887)) (node (lf 16711622839) (lf 981879282806915096) (lf 16711622839) (lf 16711622839)) (node (lf 16913244378) (lf 1080983764853276748) (lf 16913244378) (lf 16913244378)) (node (lf 70926889558125) (lf 7231790284410349322248) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598984) (lf 810743601377476654) (lf 1062957271447273532) (lf 10330428900450345598984)) (node (lf 56630687948871) (lf 900818886352863260) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 666609717040283660) (lf 16577781927) (lf 16577781927)) (node (lf 3260675) (lf 9002893888271801679880) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981531652258) (lf 113262784528460) (lf 990907373722501202) (lf 1035927981531652258)) (node (lf 12249124504285601153036) (lf 9297978762848117375020) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194347) (lf 882798991828877354) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 972885281047347212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677795335) (lf 3506553) (lf 7231889380094826070054) (lf 1677795335)) (node (lf 3557187605) (lf 98962489376784) (lf 3557187605) (lf 3557187605)) (node (lf 51133398278171) (lf 9150666023434607001652) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880247) (lf 1062960569982378058) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 98966985670684) (lf 882803390479368242) (lf 1204243)) (node (lf 137451504222362) (lf 1080962874132037656) (lf 137451504222362) (lf 137451504222362)) (node (lf 843877) (lf 117654187327572) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 8117315064743311228936) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 1080971124630487086) (lf 129749620686908) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 5637767196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1004418175020449804) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 118756383457288) (lf 3522833) (lf 3522833))) (node (node (lf 32438747504683) (lf 119859854393428) (lf 32438747504683) (lf 32438747504683)) (node (lf 16107815112) (lf 927836086876094508) (lf 16107815112) (lf 16107815112)) (node (lf 1657395039200723048) (lf 1062947375842844722) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3195211) (lf 990910674673303564) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 7231925398996240449556) (lf 1204359)) (node (lf 7315365933) (lf 1117024659922944112) (lf 7315365933) (lf 7315365933)) (node (lf 133605361377491) (lf 819750795330633774) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 14496292924) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 107214061027344) (lf 909818391173873702) (lf 9597722763)) (node (lf 31339772796967) (lf 131948912214032) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1080973869248512072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 120953259155548) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46732801155093) (lf 138551552344092) (lf 7453367412465659838520) (lf 46732801155093)) (node (lf 2105529) (lf 131948912214040) (lf 2105529) (lf 2105529)) (node (lf 1990851) (lf 1004379691844468744) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 801715507442368520) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 107214598144054) (lf 990899677141106756) (lf 1319063)) (node (lf 43435877294091) (lf 136347495694364) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930637) (lf 945837291984273428) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260709) (lf 7231871351402665394188) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 81370840268820) (lf 4630618117)) (node (lf 11745452175) (lf 131948911722512) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879316) (lf 819754093865517108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582258228) (lf 990899676537126980) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 81000834017453136398098442) (lf 131954482479120) (lf 882798990016872490) (lf 81000834017453136398098442)) (node (lf 3825655861) (lf 6442680344) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057741) (lf 1135020364117164108) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980598971) (lf 7453115184498247565320) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 94563637682220) (lf 990910677626093624) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 94563100622876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1004418174752014344) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 945830694041911304) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 963877535123947578) (lf 1062968272872112202) (lf 1400995)) (node (lf 8634058124478159274122) (lf 810742496564248620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167084) (lf 1004410480183771174) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309875) (lf 972878683977482252) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 945837292588253204) (lf 4764852231)) (node (lf 102816619602099) (lf 94563637493776) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 8043708256622689763380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 122608834904134) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5301985295) (lf 13086851096) (lf 828760194950823986) (lf 5301985295)) (node (lf 33539064487979) (lf 1135001672419213336) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 138546787385420) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 666607518621007880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 878304193596047406) (lf 118760812396604) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 981883680853491740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 765688908842614796) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326211) (lf 9002902895471056437256) (lf 3326211) (lf 3326211))) (node (node (lf 466983) (lf 10939531340) (lf 1098993765584797778) (lf 466983)) (node (lf 61028197556239) (lf 900814489917128748) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943823) (lf 118758665084970) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 9002893890470824935436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899086345) (lf 3506557) (lf 801732000116785190) (lf 4899086345)) (node (lf 33538930286613) (lf 100061195714576) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 100062001201206) (lf 50033349713947) (lf 50033349713947)) (node (lf 9150697582724241866934) (lf 122610043732050) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 102265520603164) (lf 8707773027779420438578) (lf 5570453523)) (node (lf 68723570860085) (lf 1116992771199516696) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 1135026961187029076) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 6789167505832317108232) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 878301994975412276) (lf 891820485338775620) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 131948912148508) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 76972794044428) (lf 7181262891) (lf 7181262891)) (node (lf 3326229) (lf 8707854069482969071624) (lf 3326229) (lf 3326229))) (node (node (lf 129204227498123) (lf 131954482479188) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728595) (lf 94564443127852) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 1004410481391730744) (lf 1974511) (lf 1974511)) (node (lf 3342667) (lf 990868890815528972) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 9003074034455920082956) (lf 155653)) (node (lf 8633859947400709554314) (lf 117660831187030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033483997203) (lf 981879283209945132) (lf 50033483997203) (lf 50033483997203)) (node (lf 1990771) (lf 122610043519032) (lf 1990771) (lf 1990771))) (node (node (lf 109960357789828) (lf 3441023) (lf 8707691956389057855526) (lf 109960357789828)) (node (lf 64325524299797) (lf 113254932774928) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 1135007169977679926) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515496) (lf 1062964968028889170) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 5637693468) (lf 118759202029618) (lf 12013723795)) (node (lf 68723570810925) (lf 119852807847960) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 1135043453861691476) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 972870987127537672) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 107214463991860) (lf 909834883848290372) (lf 270359)) (node (lf 14564270279) (lf 113256140750876) (lf 14564270279) (lf 14564270279)) (node (lf 16040943819) (lf 1004396185324437524) (lf 16040943819) (lf 16040943819)) (node (lf 3375389) (lf 6567707499954620760076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3539291) (lf 9002812830075578630164) (lf 1597579)) (node (lf 130303739125901) (lf 95660598820880) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929206034056095482002) (lf 95663954690094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 6980100156) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 102265520603152) (lf 1062968270456193062) (lf 13624270987)) (node (lf 135802102669491) (lf 138546787385360) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 8043744296414825070664) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315055288) (lf 129749620686943) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 98966046916740) (lf 819749701120606252) (lf 8707746009480191049784) (lf 98966046916740)) (node (lf 614467) (lf 119853210615832) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1004403881100640264) (lf 7315726437) (lf 7315726437)) (node (lf 2056415) (lf 7305739390291907379208) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 100066497658934) (lf 9003074065242245660740) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 783720898263105580) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016382146554406048989228) (lf 1004423673115541524) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3244331) (lf 765688906493804556) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 972885281584218132) (lf 10000343173)) (node (lf 131403384971407) (lf 109955994845200) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672278) (lf 8855274923874838855732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320629) (lf 1062972120760156228) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 94567463469188) (lf 13086457880) (lf 882798992432857130) (lf 94567463469188)) (node (lf 66524279136281) (lf 819749693805658136) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 136347495596108) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 8707493781512778776584) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 981891932693938220) (lf 8707854095871248138296) (lf 963870385950048390)) (node (lf 109964384813188) (lf 1080958476085461020) (lf 109964384813188) (lf 109964384813188)) (node (lf 7986815079) (lf 1004423672310235144) (lf 7986815079) (lf 7986815079)) (node (lf 2105585) (lf 1098953083654209544) (lf 2105585) (lf 2105585))) (node (node (lf 1315106070263595012) (lf 1080971125435793466) (lf 1062960569982451786) (lf 1315106070263595012)) (node (lf 51132458688525) (lf 9150395803058917769260) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 1004423674323501094) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 909804095509331980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 1098997066267262996) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 95663149137936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564376776) (lf 963869282746941492) (lf 14564376776) (lf 14564376776)) (node (lf 7986798647) (lf 1004418179181199434) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143082815497) (lf 13087014936) (lf 1062947375842558002) (lf 18143082815497)) (node (lf 102816351084699) (lf 837768490630152216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 981897974504915022) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 6789149491433807593480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 107214061338670) (lf 1098993765584617532) (lf 12550627467)) (node (lf 127007486189767) (lf 100061195714588) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 882782499154460684) (lf 8121032805) (lf 8121032805)) (node (lf 3293453) (lf 9002920909869565952008) (lf 3293453) (lf 3293453))) (node (node (lf 7046750217) (lf 113262784577614) (lf 134154915053672) (lf 7046750217)) (node (lf 13893197967) (lf 94563637755948) (lf 13893197967) (lf 13893197967)) (node (lf 8855513644349823500462) (lf 1062972119015325738) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 909804097522712588) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195219) (lf 972868788909555732) (lf 9518817189505810874372)) (node (lf 4094009387) (lf 1080983770423492698) (lf 4094009387) (lf 4094009387)) (node (lf 63227757748243) (lf 6715425586424339398702) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896979) (lf 107758515421244) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885787659) (lf 10938941456) (lf 1062940778772791334) (lf 2885787659)) (node (lf 134702322573461) (lf 131948912148496) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 102261024456762) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259417144) (lf 122610312216668) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 119859854393372) (lf 1098976173398753330) (lf 14161436819)) (node (lf 11658900734477227950124) (lf 138546787221528) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925351) (lf 9298276025712291807322) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 6789203534629336137736) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 107214464090164) (lf 8117513256112264724548) (lf 221199)) (node (lf 13490495625) (lf 131948912214044) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 122605479100436) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 972858892767887372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3342685) (lf 972878684514353172) (lf 1089541)) (node (lf 61026049810471) (lf 109955994812432) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 981880382318870574) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 1004411581708681284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 13086851088) (lf 1062940778773151782) (lf 1155085)) (node (lf 135801968418983) (lf 100059182235672) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 9298239987019668127816) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 5460866824533992112136) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966046916740) (lf 900814494413422636) (lf 972888582535069752) (lf 98966046916740)) (node (lf 1663171) (lf 138546787385368) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 882780300131205128) (lf 7852630117) (lf 7852630117)) (node (lf 1153058960071049438) (lf 8117396129536604045320) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 2214830105) (lf 1135007172595253302) (lf 1062958370959196230) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 9150368781461153497132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 1062972117538930708) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 8707628891700623392780) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 9002893894868871446548) (lf 13221666949)) (node (lf 1974447) (lf 136347495137296) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 98961684267060) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641205941) (lf 945864779774967878) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171471) (lf 95668450738200) (lf 118758665158698) (lf 1171471)) (node (lf 8120639513) (lf 927836086473162776) (lf 8120639513) (lf 8120639513)) (node (lf 16913244378) (lf 1080981565829988428) (lf 16913244378) (lf 16913244378)) (node (lf 68727732084829) (lf 6567707497755597504520) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330320810210796666888) (lf 1116987273641484332) (lf 118760409694268) (lf 10330320810210796666888)) (node (lf 1630279) (lf 95662612267036) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1062972116733624328) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 8117450172732132589576) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 981894683016511560) (lf 118761349513298) (lf 100617059360903)) (node (lf 59928551661581) (lf 819749695819005996) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 1062972118746890278) (lf 7584210991) (lf 7584210991)) (node (lf 3244349) (lf 76972793757708) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 1062930883168501780) (lf 13356032135)) (node (lf 4094074931) (lf 98961684070416) (lf 4094074931) (lf 4094074931)) (node (lf 16644776136) (lf 1080962874132398132) (lf 16644776136) (lf 16644776136)) (node (lf 16712130775) (lf 1004423676739420234) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784716) (lf 94568939094044) (lf 7748515314347014651954) (lf 1224996691971784716)) (node (lf 102816283967642) (lf 963869282075574296) (lf 102816283967642) (lf 102816283967642)) (node (lf 12987084341976450695200) (lf 981897974907617358) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 7453232278088559411208) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 95668451147822) (lf 134154915053628) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 109956800512028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032777) (lf 909804096918732812) (lf 8121032777) (lf 8121032777)) (node (lf 3440913) (lf 8707809033486695284744) (lf 3440913) (lf 3440913))) (node (node (lf 7046897673) (lf 1080977173353726030) (lf 1099008059235991656) (lf 7046897673)) (node (lf 16174932169) (lf 1080958476085723180) (lf 16174932169) (lf 16174932169)) (node (lf 13577380161132323242088) (lf 122610043469874) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342663) (lf 8117513225325939146764) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 6567806583544469602324) (lf 1335429)) (node (lf 59927477723179) (lf 136350381572192) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 8855247898978539700270) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 111057050353724) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885902347) (lf 94568939094032) (lf 882796793409601574) (lf 2885902347)) (node (lf 134152566751380) (lf 117653516222480) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029675210) (lf 109956800544840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775325369) (lf 129757339123820) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29139004497941) (lf 131954482479132) (lf 1062950674377441336) (lf 29139004497941)) (node (lf 516151) (lf 117653516222488) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 122608700391487) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 7748434226463977652232) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 1135014320561684532) (lf 118760409989188) (lf 778255)) (node (lf 1663051) (lf 117654187327516) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 1004411578487455764) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522847) (lf 6567788564747913576460) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 882786895388966932) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 117653515730960) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 1135002771931168814) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 1004418178778546244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 42334217707533) (lf 10939531280) (lf 7453313361573549899818) (lf 42334217707533)) (node (lf 1107986675685179542) (lf 5637373976) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555767885) (lf 113256140750924) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599027) (lf 630578718649188360) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 94563100811308) (lf 8117513249515194957880) (lf 5838675991)) (node (lf 55531042086981) (lf 810742494416699420) (lf 55531042086981) (lf 55531042086981)) (node (lf 958565) (lf 909801897895477256) (lf 958565) (lf 958565)) (node (lf 8658034801) (lf 882780298319200264) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830169) (lf 107214866579514) (lf 8707809069770579001418) (lf 6509830169)) (node (lf 981897982089117834) (lf 7379508371979579588652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091565) (lf 1004403883113906214) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162419) (lf 828739301277106188) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 8707773011286746021908) (lf 2617319431)) (node (lf 32439284441139) (lf 900814488306286608) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 1080962874132234292) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863540) (lf 990900776048754758) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5301739535) (lf 107214866432024) (lf 1098971775352242218) (lf 5301739535)) (node (lf 16711622837) (lf 94564442800152) (lf 16711622837) (lf 16711622837)) (node (lf 16913244378) (lf 1135026961187029068) (lf 16913244378) (lf 16913244378)) (node (lf 70926889558109) (lf 7748299118475156291592) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330428900450345582600) (lf 819750800632234030) (lf 1098986069003108412) (lf 10330428900450345582600)) (node (lf 47834057990151) (lf 98961147199516) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1004384090159480844) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 972886380290555912) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583015338118) (lf 13086916684) (lf 8707854110164899299410) (lf 1035923583015338118)) (node (lf 12249124504285601103884) (lf 837764093791649836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194343) (lf 1004410480452206634) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 8117450174931155845132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924421) (lf 3187075) (lf 765703203097755686) (lf 1140924421)) (node (lf 7852171315) (lf 1080962874132037648) (lf 7852171315) (lf 7852171315)) (node (lf 67626206978123) (lf 9298239976024551850036) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577781975) (lf 1062972121162809418) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 107214463729692) (lf 972888582132416562) (lf 1543675923)) (node (lf 1126002723126591642) (lf 1116991671687872536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 1080981565829988436) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 747672311913824264) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 1116988376039227438) (lf 134148204068924) (lf 51131384569877)) (node (lf 1646665) (lf 117653516156956) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 118756651819020) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 1062968268442927112) (lf 3178773) (lf 3178773))) (node (node (lf 10994736881380318609451) (lf 10939531348) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1966286) (lf 927836087681400876) (lf 1966286) (lf 1966286)) (node (lf 1657395039200706664) (lf 1099000916571226162) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3244363) (lf 118756651892748) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 7748434233061047418900) (lf 1335431)) (node (lf 7315234829) (lf 1117024662070427760) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970954113218) (lf 9150404811357684154414) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 14967046204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 98966985670672) (lf 945847188192903206) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 138546787287056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1135017065582264392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956054201) (lf 122610311299164) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46732801187861) (lf 783720904101576748) (lf 7748515317645549535288) (lf 46732801187861)) (node (lf 17181376672) (lf 136347495596056) (lf 17181376672) (lf 17181376672)) (node (lf 1990819) (lf 666607518017028104) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 8707664918298619166728) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 927848737836482614) (lf 8707854102468317904964) (lf 1319055)) (node (lf 58829979623499) (lf 138546787385372) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930605) (lf 1004418175557320724) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309861) (lf 972868788372684812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3539297) (lf 1062930883168141332) (lf 172037)) (node (lf 16040452267) (lf 136347495104528) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509764628) (lf 819754094670823476) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434528969722038816768052) (lf 1004423676336767044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000834017453136196747268) (lf 136352529055760) (lf 118758664798250) (lf 81000834017453136196747268)) (node (lf 31339772813337) (lf 131948911755288) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555702301) (lf 117653516222540) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315739) (lf 7748263089678137262088) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 107213927120940) (lf 118759604682808) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 927836086473162780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 118756383383560) (lf 16443547845) (lf 16443547845)) (node (lf 17249050865) (lf 118756383096840) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 981891933633462330) (lf 1098997069891141706) (lf 1466531)) (node (lf 51132458688581) (lf 7896017206044386557996) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080994218402152620) (lf 1004411579695415334) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359031) (lf 8117396131735627300876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 9002956945263654748180) (lf 4764917767)) (node (lf 100617462112403) (lf 94564442800144) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061472918) (lf 927840485727911988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 113262784528408) (lf 9002839868166017318962) (lf 13892706443)) (node (lf 33539064422427) (lf 810743593928343576) (lf 33539064422427) (lf 33539064422427)) (node (lf 778331) (lf 1117024657037197388) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 8707529810309797806088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127819) (lf 900827139535339566) (lf 990902974870536252) (lf 6107127819)) (node (lf 98531217785703672605851654) (lf 98962489376796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 801717705861644300) (lf 7584161895) (lf 7584161895)) (node (lf 3482023) (lf 7748542312855034740744) (lf 3482023) (lf 3482023))) (node (node (lf 319497) (lf 13087014988) (lf 120960775422044) (lf 319497)) (node (lf 12322920488879339945998) (lf 8855337969871575646252) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 122610043404330) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 891789699013197836) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4899151881) (lf 3539325) (lf 828753594928267302) (lf 4899151881)) (node (lf 3825639445) (lf 102260219002896) (lf 3825639445) (lf 3825639445)) (node (lf 104575551798932480008470554) (lf 1116992771199696950) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 107214866432028) (lf 972892980178993202) (lf 10134659219)) (node (lf 33539064438813) (lf 1080966172666970136) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 131948912312404) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 765686707470549000) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 837768497676632116) (lf 8707755023276515573828) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 136347495530524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 122604942589964) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 9003001974662858768392) (lf 3375385) (lf 3375385))) (node (node (lf 102816082649227) (lf 136352529055828) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 1080958476085788716) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952557) (lf 891813887665029176) (lf 17248952557) (lf 17248952557)) (node (lf 3391821) (lf 8707854071681992327180) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 6567788569145960087572) (lf 90119)) (node (lf 8633913990596238000266) (lf 1080981571400237142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227623530515) (lf 1080958476085887020) (lf 63227623530515) (lf 63227623530515)) (node (lf 8255348851) (lf 990893079467360312) (lf 8255348851) (lf 8255348851))) (node (node (lf 13422895238) (lf 3473791) (lf 882796790993616934) (lf 13422895238)) (node (lf 7852171285) (lf 5637767184) (lf 7852171285) (lf 7852171285)) (node (lf 121510733439131) (lf 981884780768084022) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 1062972121699680338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 13086916636) (lf 1098997068280528946) (lf 14161207443)) (node (lf 68723570810909) (lf 6443073560) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 981902372954128470) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 8117333079141820743688) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 963877534721294388) (lf 8707773037675025088580) (lf 270351)) (node (lf 13490512009) (lf 117653516222492) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1004400583371014164) (lf 16040943787) (lf 16040943787)) (node (lf 3391773) (lf 6789068428839538032652) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3178845) (lf 828743699323617300) (lf 1335443)) (node (lf 15906218125) (lf 98959536357392) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 1080959575597350958) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 14966128700) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 107214866432016) (lf 1098997067475222566) (lf 11476885643)) (node (lf 101717107859607) (lf 94560953008152) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 963880277863219272) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410180837560) (lf 129757338239080) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10000416900) (lf 878301994438541356) (lf 9002893914660080746552) (lf 10000416900)) (node (lf 680003) (lf 1135026961187029016) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 74771019038728) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 7453313342881852227592) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 107214598307894) (lf 909835983359918150) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 7600842279266732589100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630434348) (lf 81370840555540) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3260715) (lf 7231889365801174908940) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 8117450179329202356244) (lf 13221568645)) (node (lf 1071952929991475342) (lf 5100503056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248573974) (lf 9150422829054728552500) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664576181) (lf 1099000917779185732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11543879818) (lf 94568939094040) (lf 9002893906963499352106) (lf 11543879818)) (node (lf 3825639449) (lf 837764092583575576) (lf 3825639449) (lf 3825639449)) (node (lf 68725718491165) (lf 138546787287116) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 9002641686692668473352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 94568939520044) (lf 1062950674377801784) (lf 31337759301641)) (node (lf 1026930679425286276) (lf 1116987273641295900) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 74773770788872) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 7453367386077380771848) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1116994973108994106) (lf 1098989367538286666) (lf 1368103)) (node (lf 59928551710733) (lf 9297969755648862617644) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 91266445205542) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 945832893065166860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 990873288862040084) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 837768490630152208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644776150) (lf 8855401024664405458996) (lf 16644776150) (lf 16644776150)) (node (lf 7986667575) (lf 118760812568650) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 131952334995480) (lf 1098976173398392882) (lf 10035172900632860393480)) (node (lf 138001260109995) (lf 900818886352863256) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 113256140800078) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 747672308961034248) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 963865988708352046) (lf 120960775323708) (lf 14698111115)) (node (lf 127008023060679) (lf 102259682131996) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1004410478438940684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326221) (lf 972892977360420872) (lf 3326221) (lf 3326221))) (node (node (lf 466953) (lf 963883583041880142) (lf 1099008065946943596) (lf 466953)) (node (lf 16040714439) (lf 963864884029259820) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 882803389875388466) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 8707773006888699510796) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 8117315071340380995604) (lf 1106053)) (node (lf 3020251149) (lf 1135026965952036954) (lf 3020251149) (lf 3020251149)) (node (lf 63228026183699) (lf 810743595539005486) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896947) (lf 122608700391484) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033271307) (lf 13086425104) (lf 7748515307749944885286) (lf 5033271307)) (node (lf 134702591025301) (lf 136347495530512) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410684874907) (lf 102261024522298) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710125199416) (lf 14496366687) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1220629) (lf 10939531292) (lf 118759604322360) (lf 1220629)) (node (lf 95509714816837451367415836) (lf 113255335444504) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990887) (lf 1135039055815114848) (lf 1990887) (lf 1990887)) (node (lf 1007711) (lf 801715504489578504) (lf 1007711) (lf 1007711))) (node (node (lf 778267) (lf 1080962877555081268) (lf 945863680867319876) (lf 778267)) (node (lf 119310502109321) (lf 136347495596060) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 882786897200971796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 666609717644263436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8117396136133673811988) (lf 872488965)) (node (lf 61026049810447) (lf 5100470288) (lf 61026049810447) (lf 61026049810447)) (node (lf 46734814781461) (lf 95663954755630) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415221) (lf 909834883244310596) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 24740152582149) (lf 13086916624) (lf 1098969576328986662) (lf 24740152582149)) (node (lf 828762948696850582) (lf 109955994845208) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605901) (lf 113255335444556) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332443) (lf 6124949611188743929864) (lf 8255332443) (lf 8255332443))) (node (node (lf 12080816260) (lf 900814488306475052) (lf 8117477220718175928376) (lf 12080816260)) (node (lf 1728707) (lf 1117024657037197336) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1004410478170505224) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 828737105206640648) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 1135014320695902262) (lf 972892981789605962) (lf 2214830097)) (node (lf 129207314800843) (lf 9297942734051098345516) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 1099000914557960212) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440943) (lf 801717703512834060) (lf 3440943) (lf 3440943)))) (node (node (node (lf 882786900221427845) (lf 3260781) (lf 972888580119150612) (lf 882786900221427845)) (node (lf 1974445) (lf 783720896249823248) (lf 1974445) (lf 1974445)) (node (lf 119311441748119) (lf 963869282075770932) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 1004418178912763974) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973579) (lf 107214061027352) (lf 1062968270724628522) (lf 1140973579)) (node (lf 12416639157) (lf 94563637493784) (lf 12416639157) (lf 12416639157)) (node (lf 1810650) (lf 1135024762163740748) (lf 1810650) (lf 1810650)) (node (lf 68727732084797) (lf 6789068426640514777096) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330428900450345598996) (lf 1116999921515298860) (lf 990899676335603772) (lf 10330428900450345598996)) (node (lf 47834058006599) (lf 95663149137948) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1098953083654496264) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 882780300735184904) (lf 3227907) (lf 3227907))) (node (node (lf 127005875298439) (lf 109964249792584) (lf 1062968273408983122) (lf 127005875298439)) (node (lf 59929625468941) (lf 819749696624312364) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 1099000915765919782) (lf 7449927727) (lf 7449927727)) (node (lf 3277117) (lf 1062926485121630220) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1098959680724336660) (lf 1122313)) (node (lf 33538661834773) (lf 963869282075574288) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 1116991671688233012) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 111057654505546) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784712) (lf 95668450738204) (lf 972885283597484082) (lf 1224996691971784712)) (node (lf 137451504287914) (lf 981883680853491736) (lf 137451504287914) (lf 137451504287914)) (node (lf 12987084341976450695200) (lf 1117005965339394126) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 7748380183268449107976) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143888187405) (lf 107214061436974) (lf 120953259130940) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 109957605818396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 1004413776973873164) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 9002956938666584981512) (lf 3457297) (lf 3457297))) (node (node (lf 1333122668064718856) (lf 1117005970372755534) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16107815112) (lf 1116987273641558060) (lf 16107815112) (lf 16107815112)) (node (lf 1657386792662171752) (lf 1004423675128807474) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457353) (lf 945832894541742092) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 7231889370199221420052) (lf 1597573)) (node (lf 59926403964941) (lf 136352529055840) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 9150395804158429397038) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 115455096930364) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033385995) (lf 107213926793232) (lf 8707745999584586399782) (lf 5033385995)) (node (lf 134152768102548) (lf 119852807913488) (lf 134152768102548) (lf 134152768102548)) (node (lf 8191345281055680184474) (lf 981894675969966152) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283609) (lf 134154915053663) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46731190542357) (lf 136350381572124) (lf 1098979471933276216) (lf 46731190542357)) (node (lf 516143) (lf 119852807913496) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 14966128703) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 972875385174114312) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 878304194132918326) (lf 1062968272469459012) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 119853210615836) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792478765) (lf 909808494965243924) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178789) (lf 6789149493632830849036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 945837291111677972) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 119852807421968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 1135002771931267118) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 118760409915460) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42334217805837) (lf 13087014928) (lf 972878685990748202) (lf 42334217805837)) (node (lf 1107986125593821334) (lf 117653515763736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057749) (lf 1080977167783411788) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 7231754255613330292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 107213927055404) (lf 945857083797553208) (lf 5838659603)) (node (lf 46734412128261) (lf 819749693805658140) (lf 46734412128261) (lf 46734412128261)) (node (lf 827461) (lf 1004413776705437704) (lf 827461) (lf 827461)) (node (lf 8658034785) (lf 891787497708158984) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 927848738104918074) (lf 990910678834053194) (lf 6509830161)) (node (lf 1053955576127045770) (lf 810742496027377708) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104127590573) (lf 122606687060006) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227955) (lf 7231952416195958210572) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 972892978165727252) (lf 4764803079)) (node (lf 11289920813158069854226) (lf 94563100622864) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798002144061571270) (lf 1116991671688069172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117027414004498612) (lf 1004423676470984774) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301723147) (lf 109964249595928) (lf 828760191998033970) (lf 5301723147)) (node (lf 136351858475188) (lf 1080958476085461016) (lf 136351858475188) (lf 136351858475188)) (node (lf 2064605) (lf 131948912312396) (lf 2064605) (lf 2064605)) (node (lf 70926889492573) (lf 972858892499451912) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1269787) (lf 878301994572759086) (lf 108858631045180) (lf 1269787)) (node (lf 56630687883271) (lf 98961684070428) (lf 56630687883271) (lf 56630687883271)) (node (lf 1108016365720617126) (lf 747674510333100044) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293443) (lf 891787499989942280) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981061849222) (lf 117660831105100) (lf 9003002015344788996178) (lf 1035927981061849222)) (node (lf 1695823) (lf 837764094328520748) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1004411579963850794) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 882782499758440460) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1677860873) (lf 3391869) (lf 9002776811174164250662) (lf 1677860873)) (node (lf 64324987412501) (lf 1116991671687872528) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 9298276004821570879540) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781943) (lf 1099000918181838922) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 100066497314844) (lf 8117477217419641045042) (lf 3422724115)) (node (lf 33539064504365) (lf 100060658843672) (lf 33539064504365) (lf 33539064504365)) (node (lf 942181) (lf 119853210615892) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 8707610875103090622472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 1116999921649516590) (lf 7453376426261984362564) (lf 51131384569869)) (node (lf 57729259987013) (lf 119852807847964) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 122610043158540) (lf 7449960523) (lf 7449960523)) (node (lf 3277077) (lf 1098997065461956616) (lf 3277077) (lf 3277077))) (node (node (lf 10994736874783114616842) (lf 13087014996) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16107815112) (lf 9150512896649229615148) (lf 16107815112) (lf 16107815112)) (node (lf 16175194349) (lf 122607895019576) (lf 16175194349) (lf 16175194349)) (node (lf 3260747) (lf 1062968268711362572) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 972875385979420692) (lf 1597575)) (node (lf 59927477723149) (lf 1135039058432458864) (lf 59927477723149) (lf 59927477723149)) (node (lf 981902380672499858) (lf 837765193840148526) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 120952655151164) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 107214463729680) (lf 9002956955159259398182) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 117654187327504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 927851480038883400) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284696) (lf 1062970465587028060) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83417800140907063963435012) (lf 878297596391964716) (lf 972885284000137272) (lf 83417800140907063963435012)) (node (lf 1597507) (lf 138546787287064) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 1004384089891045384) (lf 1597603) (lf 1597603)) (node (lf 2105567) (lf 9002812823478508863496) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 107214598209590) (lf 9003002007648207601732) (lf 1269911)) (node (lf 50032947060747) (lf 6641611587432091074604) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129722466349) (lf 118757188689940) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326245) (lf 747674510937079820) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 1098959680723976212) (lf 4630683653)) (node (lf 11745419407) (lf 138546786795536) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 8855256909476329340980) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 107759119622212) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 81000834017453136398098436) (lf 138549404860432) (lf 93465468174378) (lf 81000834017453136398098436)) (node (lf 66524279136309) (lf 138546786828312) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 119852807913548) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 972854494452875272) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 963864889196724268) (lf 1062968271664152632) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 94563637493788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134156258156740) (lf 122610043125768) (lf 134156258156740) (lf 134156258156740)) (node (lf 2105597) (lf 990866690986704904) (lf 2105597) (lf 2105597))) (node (node (lf 434221) (lf 102265520914490) (lf 990902975675990090) (lf 434221)) (node (lf 59928551710789) (lf 8043591158634331406380) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399415980) (lf 1004413778718703654) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3424567) (lf 828739304229896204) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 990910675210174484) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 1080958476085461008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 98962489638964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1062972120894373958) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 13086916632) (lf 882803388063383602) (lf 13892968591)) (node (lf 67624059232299) (lf 95662612267032) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 1135039055815114828) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 9002677715489687502856) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 107214061273134) (lf 111057654333500) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 1080962874132037660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 828739303625916428) (lf 8121032807) (lf 8121032807)) (node (lf 3383707) (lf 972888579313844232) (lf 3383707) (lf 3383707))) (node (node (lf 860199) (lf 131954482479180) (lf 1062970472834891868) (lf 860199)) (node (lf 12322920488879339913230) (lf 9150485875051465343020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 1004423674591936554) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 7748542315054057996300) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9195012228) (lf 3359103) (lf 7231952430489609371686) (lf 9195012228)) (node (lf 7852204085) (lf 109956263641104) (lf 7852204085) (lf 7852204085)) (node (lf 104576584825608357357961242) (lf 963870381587464246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 1004423677276291154) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 109964249595932) (lf 945853785262669874) (lf 10403094675)) (node (lf 68723570860077) (lf 109956263641112) (lf 68723570860077) (lf 68723570860077)) (node (lf 942147) (lf 138546787385428) (lf 942147) (lf 942147)) (node (lf 1139548161054703836) (lf 7231889363602151653384) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 878304193998700596) (lf 7748542345840383574084) (lf 85837127663780156267462668)) (node (lf 1477237857281687560) (lf 138546787221532) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846266603) (lf 1062926485121916940) (lf 16846266603) (lf 16846266603)) (node (lf 3424537) (lf 1062924286098735112) (lf 3424537) (lf 3424537))) (node (node (lf 129205167055019) (lf 138551552344148) (lf 129205167055019) (lf 129205167055019)) (node (lf 63227757764691) (lf 1116987273641623596) (lf 63227757764691) (lf 63227757764691)) (node (lf 17248952557) (lf 1004411580903374904) (lf 17248952557) (lf 17248952557)) (node (lf 3457357) (lf 9003001976861882023948) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p31026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743ac87df24b23eec11380caa4b3420491f913f0a76447c190927f0eaa00843f191410a460f041e5912d22761804928833d06ea0ddc1f983e1225149462848507085a4962840d23f227e14ec88f83210eaa022c01080190fc6450429185090a06381492587d70e921fc441f880f1f76028404f912d216e15ec28083ab0752152423783d72102151c89483730a161424283850303ae108c22d480f8a461f8c8a087550a76447c92587df0eb21e7493f801924a244b493887d70e921e8c04580190a16140c107857b03be07dc4079080a4a3008400880ab216e083c92181c5244a40b291fc5910eaa1f8c29f8345871a0d12407c22b03a91d5693287e3228249ac2858509250248fc88f804700564a4c947902d007a14ec89f85230a0a140c92881d5216e08ac2ba8211038a1e5c3cd87490eaa1e8c0fb8099101e44b2949c6090c1644cc08690d8a5231b6421b863e901f203c1dc528fa4d649ca945c039043a0712942c5730b494a062858509050e09d481690d9008a0404015523fa50a1f8c8a085090a0a4a2c3cb874910164a0402180451f7640b41e083cb087244b489d923f07714a06945879d0eb21f7c020832124d61f8c8a085230a1614240159281205a10e419e837501014a367dd83c122594a06079879d0eb21f7c3cb874910160c843f191410a46040408190d92266182c2168415067a10fc940528b808249ac29181c524a2082c85b820f1f764a2602180c4a50b0104190926b0fc645049428043008a3eec81692470fbe1d643ce9243041e49c2942c04124d61f8c8a085230a16142401592850fbe1d643ce92710082443c943c283041a0712942c321248e0cfc816842d020644ca941c6db09e94a06284850306ea0ddc1b89128a4ff14ec020911ea4fb087c887527b867649e62d492778fb649d6435884ca4df179c128526b80ca49960ef9080a4b70a0c927c6db0c7d1f8e28485050a7214f489f911f0642493c92d926f0f2e49943a485730aea1f8c89690b7076e49ac0ef92511e560194840526f8a7a447c020852324de07140ef81eb21023cac0329273205a0a048875255a4aa1e8a939c04500fd49be29c926f227d496e29e911f064214e489f85230a12140c1ba837706fa44a4795806706de0f5c1f0912d077e496c938d251216d49be10d910ea4a3142c28181df24a1496e2b980990422496a927c53d223e01041908539227e148c937924f067649761ba925ca49f14e489f924f0116006428585030fae1d243d181df2102075411c822b243642da937c3bf079a49a689680a11f7549963ce87590fbe14f488f80410642148c932902d24d20cec1e68fbb24db0124061526b87ae0f84894854700ae0d72934c53d223e44f41ba837706fa44a47958067008a0202932c79d0eb21f7c3cb87490fe214f488f8041064244f429185090a06499489683bf06760dd41bb837d22523cac033836f07ae0ea40478fbb24cf010c04052658a7a447c284850524ce49941dc52678a7a447c0208321227a148c2848503067a0dd41bb837d22523cac1f0806706dd4996217843524c9203e40784370862499689d84832265203e4078865247e18fc36c913aa4c71d54432863ea4c30a0c887525f8cf2050c159525da27a0064008837d01063caa92dc3a90fe21d24425856b0b49496689984830845495e3f8925590ea1f5a929c5a90db6443a928d08104720752927c211043a42dc04f8fba868b00940088344a49b00640088080a4970c84923902d249300840088126a48f14cc01f8439067d0d2e28d85070695491621880f90245490e29a82870389116e33c814308b549060d8819709da1e344408830a47f11bc2419133064e182407c8416a47b048c91dc79b0eef21543bb52378902065c41088790f1d0d1e02583468b5704d432f81530d1a04be3c1883b10e504a635c8498811304bc0098128810f022400780868b4f0cb491b44f58b5613d42d3523981fa049291bc58d01560eda91ac32907160d1a919c6c305dd03fe04f8239040903f607f80fd03511c0627385e307d51bfe37f87190e0144be0de828d225d1fae41787eaa43f0ca490f52318e2e17cc43f922f9102215a916c8750fe148ae3a487e2a453040409547ff90ba1ffa913c8750f454896134812ca44714ec1a552218fca1fca90fc38b06894876001921b8aea07da90cc755101d21262a3835c8e9b1d3442452178206049a90ac021024d1ee63aa87b88fcb1d343f2521386520d12908c3290691483e194834aa41b16a4905c7f110ea212a904c7310be5481e194853d06951fe63ac87f88f6f1edc3d2c86b0f4948160da84db00ee13bc901c0f1240320dc3b7c85d0edd170e09e8141005516fe2e185050b7d04ee09f813b005547fe06980ee8ebf01b40eb475d8b9a1ce426e80d3036e13bc41888370ebe1d7440f876f10b6120407683c70be1196e144810104c5039e05880e68cab196c2838654a25f040430e8262a237446c89083c1225d446e1e283cb223544c68ff9131079a446a8ffc3c7078244928fec3cd229547ee8fd8fcf079645c28fdc3cd07923f2a8fcc37706fa3d5286ed0dd23f209fc13590e6a1bb09e486e51f9a3f24376141826d21b947e686b8275222d47de034806b035147d6025834aa3e7012409651f1806600f401c8eaca3df47bc7fb83cb23bd47be1e683c91fe5) (ReplayFast.packedGroup 6 0xf7a1d3c325074d0eae19283aa874b0c941d24417864e105a995c4db09d913a626d84e889d7136c275531983764c62911c32924454c46271931086930ca41a4412989c604a296cc1b925b147d619491f4a5c70cbc971528d8aaa4a32994c1b725494ade2bd92b6a50f0cb494352938c4e4a4a929c32d24a5491e1909246a51714c4945526b865a49aa1a5c04b06950d1e1948346a64f012c91a52eb809a487a1f5c4e707d508060dd8200840b06ec10242038376080a24ac4e309290d0e194834287770cb41dd43b5865a0ed21d9c32d0765196e0de865a883b0cbc20e41d78372075a0e9c1b903a507660dc81d8840f06ec103425f837a097a131c1bd04c510961978424883f0cbc20f41d1837207421b8c32b06e1117e272845e88bb139422e4267837a099a130c1bd04c109960de8264841306ec104436f86560dba1b5c32b06d50db6195836c876f0cb41db43b9865a0ee2211c32f0845115e272845688b3139422c449d89c6127224cc4e30931125e27184968937138c24d437386560dca96bc32f25ad4b1e0dd92c68a3f147c975445b89ca116a91fc1bd247d481e0269206a64b011496e8124a64701a40ea5321829e429e41a877f90e21dfa3c7c78f032d423e84790a6a63f00fc19e531d8a1e194a40ec83b10391efe43887bea63718f4809c33d0fbe219a805d00b20254c6611d80a304091e8694087a0a62f02d490253158aa61a82989c5ad0b661482988c16702514c3e032806d07250dce036855506e50cf6190833ca61b144400f81d4a6174c2c218842d20894c2e82b8439231510861978420a11f424421c900ca0174c2c8058439211d4c2e218842d20114c260ac817aa60f10c48c65305887210c48c748198e6e137c98283fd103e2084440887910622064276818508891e2e3ea878aa60b057c35983fd08fd4c0e35d82ee89e3136c2784349808e0d22980c4e508c54bfe806908902e23e7297ed19520c210d48ee52fb8baa174c29052f9836212e426d873709da1a1497bc83510df21c443752f589b606c425c84eca5e73d0476181711db54bc697892f302ea05dc75652f39db205c476052f19da23ad40b98f3ea4e701949394fe9877e0f347f452efa0d6467c21791d6a5630c8401f812125620cf2210c6270841427e39e85b50df1404e809909f085e4262976cdaf1d1210bc7235165a07e459421791548843043421052eb8a22007c0eb52e980ca01fa973c575011a14040fb88470f571f4c3d552e59dce3b240b88eaea5c7040c21152e1802e007c03f52df808a049c96ec01b00fd4b6e2728466a5b301940eb52d789c6139420e52d58aa6153c39652d3865e040c21052d18d760bc2967cf7108563d9a928c73d24a14b3639f831ca45f0cbc21047ada45e1eb2965c0d3046d4b2635d82f2a58f163405582068bbb17842ee8520a58b02340fc52c394fe2dac0588bd8a5834b048ca837b22f14b061be837923554afe95f92c11faa0efc7fe52c1a57e4b041de8fd8a5830f0c95fcfe71fc60f247e852bd8e421c6435252bb8e621b928cec3c50782467295cc03b25694ade04c81f8a56b14bc19f47df905e1f7a959d23b02411de64178778a5631f843bdc7d30ef53df67b48f7d085a3d32957c3c907963b12956d2ad086e10ac7b752ad9ed210c47be475f8aaa1d7a955c11d02f54aa639f86fca54f173418b80d304694a9626d873909dd4a8e296803310994a8629686db0b514a7e2988575011a4a2c0fb92270f2d4a76065873b0e594a6e19584e709ca0dca94cc09903ed1ed643a87b4a52f14d429891a4a52b148432185b8a5270434212429d862a0a72947c03506754a36150875ea50f02841da528191021eb293fc4db09de05e493ec83324e321e43c340cb8d6e1ad429040c7818e004406541d583720752935c0a1076d1d7e0dc875ea4d30634076526182b6120292ec5cd0be549662e681c9046d494e05083b8907320ec41c52518ba61cb2925c4e30d8a1cb291fc627021a098a899c6170a4219ac32b508184ee10e407b8122868b0d1489e484d8506086c0e2480f8086030a3f8d26122810d161a287e383d63caa3d1c46f0eb31b2426a4755a4fa3eea353c6bb0e591a8e353871b0d451d4693a87988e93205c440877c89ff1b641e785a8868b1d5427f8345223d13fe3f191410eb2182489984ff09fa1d5404580210a46142428387a3227610cc92c925d06721f5c3a487f10ea23eec050925322591d463ac84ff0fc645043d1913b0866148c3aa925924ba0ce43ed8751109a4204407912d247e02ac85b47a38fc645043ac860922661d5401085090a0e1e8c89680a124a2120c7dd8425007610fc3f191410c1244cc24184ff09f6148c284850507660f5c1f0912906ee0cf41ac90d9a4561f5a3d1c7e322821d6430590d90c1244cc27e875501160084291850b0a0e42047dd809f216e492c1df913f24fe49a488792870f2e1d243d181f905b2099c01085090a0e381421081430cf249341c3845ca4d30834887524b8eaa1f8c8a087590c1244cc27f84fd01160084284850724961f5c3a487f124a70eac2378422a47f1f8c8a0875909fa44fc91f8215221d48fe2919252a1030cc43f183c1101e14fa3acc755247e44fc29d911f21021d6485b809f01564a3292cc3cb077a49a23acd23f227e49fc3aa80110fc64504291910f250e)) (q (ReplayFast.packedGroup 6 0x2cc9d953ab90824eaa9f8c731036e12dc6395295835e1dc43c49294a7df06bc39c84b918e5496e92d93eda40203b29dac739036e4ed29f5c1b726ef4ddc07752b989b604d495c84f0a7d31e1c3bf814aa7bf4f7c0b1825ea7cf14e432953dfa47e4f7c13053e58362496a9f1c6ab0dcd4f863c187c097374f845cd84c719b14f8625f84bb16f94f7e3128498900b0f744028836a7bb040412f53db8286117299bd32b266e1b929ecc7c310fd4ce63999338a7af02c4430528f8272199c94753d58efe1e1a9e9c1ed0be54e8603b93a089df12fc27753d18ece1f829e7c74d0fb14f36025922280c7018c03f53cba66e4caa9e4c04724254e860d8811727424bd29e3c5050a2a195a9e2c81b10694f0e08b8178a78348049cd53bf904220ca9dec1b3277701dc07753b981aa03b29dbd37b06794ed62e580d510c14ece2cd8af4902f205c41884f0a72305649c853b18b9a49643d685f0a7230c049c853af8266054a8cec07723394eb630d92d29007208440153ab90ae17c29d4c56b00f64cf29d3c153274b4df407753a389e24e868538154a73f14f432b475d82be1acc3ae539d8e361c8437e48538ece214a63bc209045131ce9cb932898df040c0954c578ce21cb2623c397188317441ee46218c421cb260bc03b01792f162c582088d871b0c1794b618e8e1e5c0e24af581a617344304a7794ee2d8462b80b318de12f457a8c730c0617ec0d7824d049e305c5e280d301da1da43b79281106e496c9958c770e0e08d443a81f103e607246238c410d764b24177819903464b34152872c95eb02cc25e8739240a2bd22e7c3010b9d4e6e06980eca7331ccc9955397906e216c3b788312502034c2e6925d10ea07940775395893e4aa29c9c15927231ab4171538f8a7a48423f7c7ef106d4e360f982e2a717210c40d8446a71301e40775387a69617c29c2c1b700f24e0e27890a702a54e060259212a6ff054c9bec77f0ed94dee3cf87e0a6f301e40789377a40213c29bad2810ed14dce359839709014dc606d83dea6b31dcc0765081897e199243ec6c5093919960d880b126524d6441b818d0ede03b22e7c6ad02b20c4c25f87330362136c41888330f8a49c443282e305c205ec0be86e70dca420404685750c1603dc05985a51096489c3da879503ee095c33285cf10811e3e938878e8f171e2c43e536f9f520874867536d82be12029b5c06503a94da629d8342a6cf04d40a953658aaa0dc29b1c531043a4a2c3a885a8a6b306c49ac536182d21b1424d45f58e4e11722f7c5f50e0e17ba9afc6e70e1a17c29aec1f304694d6e41c84f0a6b34ca493e817ca6af20e43d853558ede03ba9a9c15902f94d460be934fa4fa4caa9a6c6b909354d2e9a284f0a693056c35583fd08fd4d1e2e585f2a68b20e442f534390021da29a0c56b24b94cfe2e88236a67b03bc3b985f2a67748643ee5339a6561b9c99bc86510654cd6994920101dd467609a919ca667004c917533190724caa997c7df0f214b2e3d58792a5731d6c41852b580ee02c40785203836e02d4901932a80c7018403181a8a53f1d5c3c85299832203ba94ad26902f94a469019328a51f065c422486181da17c43b9c77310c149fe00c807ea4f70d8c22e483b8d5620ea930c0d501dd496e3999251897e4caa921c10d0c4e0992920c00f003604b28cec77f02a54206372852d0dcd222e29c92949113136c9204887864249ea3aec4a30eb9206632f8818910b06c493f44ed8e6e13b2441c52d2521220629a925a89ff14b427f40e7835e039a43cc3c7233921de1e692b88d6f1adc9284875862e4b2a438c321256921ae10e929e90bb0c8494748498af64a6241dc4dd24c120be1918848900f00f492147d5807e420207fc1bb01fd08d618b8234875b0c941d6435986460d621afc32306bd0a7e18a829e846f0c5c11b4231862e08c21d4c325075108ce18b823286770c8419d433986420ce219fc321067d1056193841486b70c8c1ad435d86460d721b0c32306c11046193841088330c9c20c4413864e104a23ec4dd08f9120626e848087bb13841ee478d8faa1e323e5c7d50f951f0e3ea87c28f671f543d947738faa1dca0cbc83b032d1e2641d87888fa720ec403477190761dc23c1c83b0f0500363e9800c8fa31f4c3e8479f8fa61e7a3b3c7d30ecd1d5e41787568ecb20bc3b2485b90ba216a402c85d10091fbe42e87ee902b21c440a481b90e2206a432c87910ed208643c8820902721e440947fd90f21ff23e3c8790f8d210644088408eb722043ad481f9102207a40bc881102d200644088008f8b22043e247bd91021ef242ac85510c920ae42a882a8f9f21543e7482990d620a23fac86b0fe91f3643587cc8ec721ac3b1479590ea1e523a3c8750e8d202e43a880a8e2f221c38b487f91161c5a423c8830e2d211644487169087221438b484190fe1c5a280c8430a0120fe42085008f2b20fc2804793908e14023c8c8450a01065e3c981968f1b1e540cb47878f22065a3adc78d032d00363ad800c8eaf1d5c00647538ea600323a7c74f00191d2e3a5800c8e8f1d1c00644ef8362136c277883310f21e1c0ac817b10ee1ab4372883111021f1413b82e0909b14b4426532d809a483a170c31305c10b8e18982e288ff137423f444389be110a222c4df0889112626f8448888f137c22343df89c2) (ReplayFast.packedGroup 6 0x1e6c20a8417245a1de442a84df026a11bc92288830c7e18f40b7816d0d921b4c36586830cfe054c26a877d1a82207c420875b09020f6c234434180e60d0c023838b1eed01ce0258047009a004400783fb0a46141429e853b068201cc756843106a23e0c9568d511d8e3ddca40821d25161e5c3cc922d24ea3ae47b283b9076e1224a644351801e0044756843103d60d42765c4cf09ae1ae4a6686f89d7315cc1e38eb908d10d4628191ed20063e041a88ecaa997023c1e380b89d97003c0ee90af03aa08ac11c886b21a93ab62828ead20da41bc7c794cb08524a2c8338797245a3b2c82983b9076e12247c79061245a3b2c8298da929930f8ca6c4ecba9b611a2756c50303d63b7476f8ead2992077c76481d5045608e44358ecaa9b70f5c1f854d987f2535e301872d29ab11b43368464a99b1cec236546b8d92135a75cd46b0b4901ce0398eb903d65332234c08f0ae611a2a66cedd1dbe3ab430494c925161e6c42a88811da153261418ed09d7314142918503005a004400794c903d6182407c8327050e53347628597082a105c21f846f06e20ee475c8ebb0a8e15cc23885011d8221543ac863e8b2f0a1c408921910161e7c43188070c7e18f42af85970a0153361438609299a2044405877b0f3e218c92288070c7a15b405b8c94a99b533430480f9082e11bc1dc8f6308e2133c7bd54cd850e182407c94cd25161e5c3cd880b10aa105c31f888308de1b2426a8f70a9a7151c1bd805706b94b162ba82172589534615081d6a99f1aec37c54c9a99207ac76354c9a99207ac7c154c9805a07aca4080f925161e743bc812302e23d12a40c2811e8911a61e383a882430a8413140738a46532403991ed200604841a8c28122e9048607c802d25161e743bc812302e245d2039c0f90a4600b4304807323c63fd47b9821d050e534440384170f3611bc42a863f11061b2426a91dc80e703e428285230a0600b4008800f00e63dfc800828706a220443bd879f0242491440380b7299d0d4630480f9005a00440078415082e10fc2378371077246b48e28057011e11a2039c60901f214142918503064e5334761828700e611a4a688415082e10fc237837107723f747f2839f192a0d44231867d0ae6520428054d1850e2044405877b0f3e218c09088070c7e1684a67c07d192901ce07c80571fba0dc421f841510221dec039812088d30a1c30480f9064e1d1c0068863102211a2a66c60901f2087414388070f2e1e6c405885508d3105431e843f0cfa11a2a64d06d20de3e3c30494cb25161e6c42a863d299219f421f846320c1532e141903aa993182494587970f36202c42a84110c7e11bc36486d9099a419a959d2b32515531e1e6833aa98b193c37c540d8cf25032a61c5050a060f841b794c180320edaa5fc041038948360478573078e48341d447cd838a0c3c3e68798a97b00e40198eb6a96f03ec1368259296e07123d3c03d05b603dc0fc87a7244e1ee43cb825909ee07129fac28d27e952ee30d848325c552e601080c4a96f1ed43cb54b581f6185420b54b38a721962a58c3bf0ae616a2005c00b04b101660488059001952be28294ad8a2a1942a55c391010d52a63a38774a94f15d42d254a580320312a33c04328cd528e19f92770b49493e2188609249d52260339488a943010ca28549f87220fe2a4ec0130042030a27fc57509fd526e23883aa8ea31d442d2549980ca5222a4bc61b245d52563f58790a4c7498c3f45493a4aa0ceaa48c50d0b811e1e3df8786a91f14342dc548d8a72194428a85b8a91704041335489808a521e1c88080a90b04bc0a7542fa85e1eb443a54838a721bd4328548190aa18f2a3fc483083951f628a8652a8f7098412f850f28f3006c0ec5477811a02e2a3ac58d01560822a39c5750f2951c62bd83a8a8df004c907546d8a1a0eda9add35b0f811d2e3f2874aa8d70f5c2f383f2a8d3155403681d8a8cf0204a32c0190185518e33e846ca8c3192c236545f8a8e0d62a2ec48324a5516e1c58342a8b302642bd83aaa8af023c05e545588961192a29c53d06930e341a4545180ce0202a27c53d23e9513630d8650a89704343138266a89316042dc5447a4ea168aa1ed43d017151163d9887ea88718741305441811a02f2a1fc2db0aea4b12a1ec7630f3150ee37a8654a8730dec2a3805706bd50de29e838f069150d60e2863d10aa1e6aa19c61b25c550c603281d0a85f17342f8542d86261ab442046218c4a1882373c6ad0dcd50ae2c185b89883036c6204805836e035440284f0a85304d439b81b5029e1dfc41a84f0a84f05a43628498a66f1ccc99b542582b2508e35682e0a77306dc9dc5421836e13c2a0fc66702720a7aa0ec4bf02f9506e09a865f08891f1e3e38846a8331e7c3c9541784a650563158294a82720d441b886f10b61a3438885ec8f871f0c41e413b827600ac12e82b2a80b0b14a025411858a04cc330829ea81f05d40bb8f8ca68f15a49a3540d8286117aa05c4a5157d50260da8152a80f197c344540582664fea085d2bf10f2460c1e691c0820f042c08381a8a80746ec7fb83c1232d2e6625d84bd09462e62a00c38d008e02128f7d1ef23254ffe1c693c8a7fb12ec25e84b517214fee39b9383836a4e0a9d7c079275d4f7613493dd21b94fe6026812aa7ef160c10253f58c3a195a9f9c1af0e62))) (q (q (ReplayFast.packedGroup 6 0x538474184e51d22119c34d8e0b012203cc07c80fb1b5237c4146812b008a079c6a440919d222c5c411833d0fae0e246be8e5b00b21394a708e83064e138c273809119ca33c406b83550e8e024c04a80970f95024e27184e519e22ae409a84e719ca06d468b84d90f1a202495c870707ba0e6c65f40919d222c5c19e87d71afa396c02c94e11d06138c048809308e611ec74e8e710eb221da049cab910460e240da805909ca119c34d8e0b29c23a0c68b84d9012611c41ec84eb072220c46a481470eb5024e55c81b5101648ac02c94e11d060c9c68b84d901ae024c20a84fb06be0574308805d246d057627284a7170d024e193840906a5024674888231572016427284670d36382c0488da902920e446a4409180b2538474184e709ca338c2048ab9026a3a4458b8823067a1f5c1c48d7d1cb606d41938d1709b2138c087809100b6015c1ab814d0f2a1df42b8875b08f60ecc7384091821e2ae427384e519c604d47488b1710460cf43eb8389036a0164233869b29c23a0c1938d1709b21d1c0ae8de1029a1df43ad809301221f2e3e58e709bc3079c7054dc980be152c1ae4d7d870a208a1c4c05909ca119c34d8e0b29c23a0c19384e309ce33dc6798ce7081610241a98e5b06e60e246e481e11a910d4e27184e706aa0d4c3a3879501160e8c2b883bb1ce1208e2728822962f13941ba882388ca3a4202cc4e300b2208c72094e91ce20ef42678e9c962b012c91194fc904b0e2c1f847d589ca1f5202cc0591c82208e2728e910fab0e2c23240599d562c5c02080588f972c8c6f0477b836a1cdc99584b3a5ee1a3202cc0590cfa4b6c74840599d56016430495030a660cfc3ee88550c7212cc3648b151d3912ce23886d91ce253247534059aa063aac299833f0fba21543eb87b50fc22ae468b84e509b2138c741832f252637c46be860b0ef614cc19082770faa03dc31f863d035a056c959825904ae12cc23f83010266208c41287bf0f961e34a0880592725540e2718cbeaa030b342d554ff80ce4a6a58bc439085a2c5c6d454fd8e4a1c7c27186f9099933ee23886d919f552462819490a9f7314c5aa84a718a153e637a8b14a9ef14ec99654f187820cfa93cc33f26f652fa6bed4df1b5113fe10b84fe964f139427184e7076a0ecc010851508492c8e27184e7015616341dd4b218c3a099258bd4df1d052ae655c86c916422c5627184cc95732ae45908b150e4a1c7c27184cd01b22c1458183fd1d064b5c30d86f881b3138c2668ea70e4a1c7c06c8e41162639c41e38d7d289e1be2589c4e309ce0ed41d980110a0a483a06cd4e9077e39c206bc0d701b21d1a55ccab91642138c5898b270dea3aac74892eb1c82537c58b842d1d052c4ea648e7115722c5427394df16460ff47414ab989c6139ca648e7115722c9c589839716192ae66d494c91ce22c8427184e70dea3aac55c93cd1c8210e458b8b2396060e5c5874ab99c4e36a427184e71afa05c45588ab9072e2aca590cb211d3a138c93c8e9d09c62c8c5925279894a49e2590ce9d09c653c45938b21165953d627284e3299953ce1e5833ea9e353cca788088a9e7389c74e84e31b5205d455d8ab909462ac2a78c7250e3e53c437d4f039e0653cc59284bf164d53ce25384b3165953c6272864b08ce3a4293cc4b7162d2c8e2558b189643128458f487789c6139c94383b30b4e0ed4a648d7d0ae214346f080191d4e4a6c10b8e5b064614bca74927910ed2c5658a94ed1d3a13942718b2109422c8aa77c389293553b627184ce962b139458a54eb8362539c99554e989c6139c94394c91afa0f3475354e7a68a17caa72c36d06d6003c28192108207040c21254df89ca138ca6f54e38cfa4b6aa70c61b25ad537e081841ea9bb1394a6dd31b0cfa119aa6cc69b08cd533619792929ad735ac1b98d58a993138c27394a38b020ecaa4dc06706d9502e5c884a517114fde362816905e54d962b992e58a5e528a959c6130d5a0962956c06d26c9491626d84b70c6213b4783d2f70d113c0e55c940b157535063a086a48d4f1cf43534867811e0f14a4d4779843a201a2cbc275050e3b321a0c2190b2d05b60b6807306820d0a3bac3fb093e1dd2369c283043207121a0c047009a0e2c76b416d82da1b4c1a047778d7212523bac49508e20f1465f46d38862182407c8073008e00b414385350da6350492287750eee1de4405879b10ce105c403863f0416083c36485c10b06160478384711e053506369804b008e013497846d38a6a0a1c21880f900e6012c023804d005a00446a086d325e6491291ec5830b791b4e30487750ef2202c43386d29a833504403820f0432082c14385350862182419381df247a49143ba877910ce18fc31e86c90abe17042b88794a47b082c9728efd1d8f08e49fb4d418a6a0a1c218860901f23502756c6010b79165e1408171247a07121a8c581076d05b6023802d0022003c1a084310c1203e4143853502da3dfc94587970f36202c42a8417110618fc23787591ef105b629a82870862182407c816d06a23dec2cb8d418f2e1e6c40588550da7105c3d1863e8b2f201c105820f03be3c2c77b8239040a0f6e28681d486a30a1c218860901f205cc92287750eee202c3cd8417100e11bc238820f1ec63c2c0b7c58d077105b629a82870862182407c832725164acc2cb87970f3a) (ReplayFast.packedGroup 6 0x18e402a8dad03d6077c6a692731b9901563408055164618e433f8059088610242ad84e709ca0f646ce81df1b060dcc6ca8575011a00e429581eb1a3e0d541f883cd071a36422adcb23015a08a2204cb2700a9017602e83771b290d5619384e509c6139c5f48be317ce102c1aa8409253d110e3408055164618e433f80590a56138c27383b50766004401085050886156c912928a8dab1f843b394768ab715d4273879924ea156c2d24443879a4cb40f581df08851a0602a8b230c7219fc0568de5045237445918681167653b40bb8dde8d03138c1e784cf1bbd19fe10e820f1bc918e6a6480548aef48b423444439a5e49cc6dd440f86fa21721eec2b504c50e863308840869f0dd41f840d9a7a20cea038c747081e1e5202ad4ed00a9017627284e706ea0df41b680671a3d015602c807100aa36946cc80d91b5e36946c8805d1b5e36946c88433078a540a02ec3d90866149c01d94f30fba21543eb922b064a344c27284d909c611c423a8d9d065e4a4c6c3860b069e19fc34087950aee0e84422881d07ba110c222837700ba0d721eec4e509ce33ac2538b8287b3139427385490a8e360c1b98d94869f182c31c86dd1b1903666d083c509ca138c27380d91b3a11c41c583d91b2a3324659834f192d0f6627284e729c9036627284e325ae107c28380132469015602a807101b204dca6f87d51d321c9473d84290ee904de3ea8e6881b30154038805907b2537c09b83210a5200ec1e580d907ba399473b84270c120cfc3eb879509ca139c2a485471b7e0dcc72543dd80b214a436a81eb07b91b561e5803b084e219c92b833e87bb537ca558d3a81b3015403883d9026e0f2c01d80590a520c84a6f80d91cca3a242b9857b08663a1c6ec833f0fae1f7442a86d51a7621dc72783dd00be52646e048098efa054a1eed4df1cca023c74484fd07ba1d1a36ad4df0c02088c0f282510472370206cc05901b21b540f58d368dab01c406c8e7700aa0f6409b83cb007601642948427067e1f7442a84fd09ca202466084a50daa18e255cc40b06aa1d1a544d3d5029921de27284e729dd20261e5803b0a52109c19f87dd10aa1f5c405841707bb03cc40440d980aa01c41ec8137079600ec02c8529084e0cfc3eb880b09fa1c7c272872908e2036420b80f310ee37d40f58d51008a0e4423583dd0d4121de27e807100aa0f6409b8427079600ec02c8529067e1f5c4058471082e104407987dd10aa202443b86390dba07ac69548778d06138c66894291609202627280450daa489431e47cb81aa4faa36ac67d0a8b0e44235413789ca38c409b867d08d60e442a246cd89ca139c2a485471b760dcc716454580b207ac69741379c8e537c71a80590a4e345426c87cb1bd204dc2bd8dd503be07ac0f48dbb1a5e37ec2a1c065054208e40e84137885211c43048527064a219c3fb87f910aa48643c886390822105c2a185450a8e1b3436a813727151f2e214860901b2202c43186390dba383a1eec28902490f6602c81df00b213942738dc306e60f646e183dd08f707ac69f43ff89ca139c6e183731ca50f76022808580ca02121ecd2730725057627284e71b9e0dcc730410389ca138c08140d78202099202ac07100723a8ca6f8e7f0c1201642938e6d011e0154a7b8e3d085a0f0427284e309ce32f465f8caf067e102c1d080d70fad015604783251d46016475083c71d1a537c73f852709ca138c97587cb1c7a3514216837d10ba32f465f80550fad01c602c815d240e0f741ec80711c790156205874700aa395c02b8e8d0f96351202ac05109ca139c1b9836d1b8a0e1c02a8d4481af48b419280d7075101c61e0803b00b214a4a708e7f011e0c9427284e309ce01c465e8cbf195e0cfc204840b07421f5c06bc7470f2a01441aa80d680e311ec1e0803b00b214a4a708e7f011e0c942728e8d10123a842b983ff07fa101443b85a510961f2c3a38d4500e22a2243bc4e70ab7179c1fa43ff8ae614a419284e509c633241d583ff245a1fe43eb884b0f220cec2ad85a49013538473f847b101218ac2c888771572139423c83fd1996333c39986e110f620e497a8b74957311ec27284e3199233541ff84e31c422ddc1808307296e31441468dee90ef1644a708e7f09c6139c2da8ab907fa33446598b7710ee334a55cc4e509ce2dd46658cb1199a21de0d885cb10471ce423984ea901313942718be907fa2f9a23dc2191c410f661ee87251012208c23d83d88eb3138c256887688f7538473d803b0a520f1404784e30f9634ec1be833b0fc21d9c23d8759017a21de25c8cd087b30f141ec4823884e1dd2404c3c529c21c942718e3508e21dd466884b916ed1f2e272839108c91d661e2808f29c2139423884ad1c6a11ec294803b017a39ec3b387e106760dd4232447b84323862239d3450be10f76a708e651cda38c41e5842707b3138c65f8cc1094e2dca0aed4e109c636946cc8d9d08e205745c48427071336441a9c7d51b4105766d281771b19051e29580390389036623894b481af150494d8e56812f1874080828d04c90256150912e812714dca5f409189c6139c94340599d2201643ea8e4080b3389c29b804100b2538474180911d221394233869b1c16109c74e8b1704f2024c753821b038a1e743ef80d90675024e02c94e11d06024421394f91d39024629b804100b2)) (q (ReplayFast.packedGroup 6 0xf6623883c516ed0dce27284e316ea2e4c2518b9480bb513c02e4225844a031202ec15d02060c8c27984e309ce1dd41b9852907b2015402e839929be107c6bb8e951cf637b40208615084a1e543eb833b077e4a1c73444258ae215cc3e38e68883f0f6402e815d012244bc15081e91c090ffe145826287b302441ec84e509c60ffc30d842500264ba21ffc3d906e60d4c0ae8529007e024473d80f90d9a35dc1a08e1c87b3057423d437382ba38e20d3d40b171505760f481a700aa110c0ae8d60834f0dcc1a981a70a5607ac01e94e107b250dc71a8e0f1ace03e41a043d99a7603e41ec437383d2110c1b943d99a560d0468d4373834e358402a80370a520d4c1b980f9068237da1b9c1a702060ddc29494e11ae6015401b8353067a1f843cf80550a52538470c8281043252fa0d3c44303d2057604881eb1a4a010c03294868123370c0ae805500ba3564a6f8dc101220dcc6e7842d085236ec58a8dc48123370c0ae805d00aa35640d394df1b8214ac08183d91b9e18240488dbb06ee0104a6e40919b9e537c6e087250e3e138c0488b15279a36fc6e28dcd0dee33ea0d3c1a71b9e0a0c6db41a7834e1ca42218db5056a09ac43b415d82ba373c1eccdc306e74b6c34d81e91b6905761a9810307b236ec1bb80410a520cf43ee885506e637046e1860902ba0a146db43d98faa370a1b9cdc306e60f641c58dba87b30dcc1ba84e509c60cbc9498db306a6370c294804129c24b5c6e7860504ee536a1b9c3531b86040c1b98dbb0a5201041bb83731b761394271832f252636cc23194e125ae19f46e7860504ee4c6a1b9c4e509c64b5c20f8507002648421a9c35306e6139426c83ff1c7253641ec43ffa9c213942178e7b29b20ffa26cc35329c214042178e7b09b207a4700450186a60dcc71c84d903d237ea26cc4e50d3615121a9c52b06e6040c19184f309ca138c27383531b76391c14384311c6a0cbc949841f25ae37a407980210036143c3028515077638c40f58d2f25b20a640ea82570f72140411c857b1ba90d4e01e852b06e6043c081832309e6139427184e708720ddc9768dcf065e4a4c20f92d71bea03cc010801b0a1e181428a8273077639dc1a982570532075a1a9c7bb0f721f7c280833b052a0d4a1ffce0103da34ea1eccd2f03da37ea1b9c3d90a0e4b5c29e83730a7653f21ecc34903d61f5469f437386e63a8c2188e7e86e710dc2158e888207040c0f58b0482bb538c31e410387b2384c1ec8103103a1842081c3d902062e0c287852b00aa057401e834129c22c9c2178e2d07fe110c58b415d89ca138c07980f9084a2c9a081cb830a2205741b9810307b30e1c1ec437389ca138c304860b164e4a4c1b941039b7a05742938b830a1e1434279856110ce015402e861102061f1c5938e4b064e1e542bd85731bae136472f486790ce36f4032815d0ac21ed41438c5b03a2149c5c1850d09e608e46eb8be917ce38b25f4c4e309ce0c843ca857b0766392a2b0cdbd0a4e1f5c4318561007a0a1c1ff80851c5a10e419e856d0c792f9e04283fe97072e0c1b98be710cd2e0ea7f8dbd00ca069c394825317060acc0eb4b83a9fe36f496c936b0ac200f4139852b045636f440e86110472375c107808d038a1e5c91387b503ee13f462d481d9b7a1b36032804300fd15866de927300b913ce2a085490a8e13cc3668b0529fe15845c183728ac315042a485470d9a2c14a7f8be70ac220725f3d4ff17cd2e0e1368e1290bb0a84131801b29a11b3627985470a921b340ae828310b90dce27284e706e51b362a3854907fe110c3664877a25e36ca366c5470a9207b440e456189e6151c13c8e12810b0e3c023808489e7151c27986cd0a921f541ff44f38a8e15245f484f3087210bc5c1815c89e721dc2a3854907fe13cc0ae869b0ac1316e14c82a11bd603dc12b4561a5b60ffa279cbe9007e13cc27d856097d3151c2a483ff10ee13cc27d805d29be110c0208b2702ba10b42b0c5610abe4c6a5f3cdbd00ca53425c1d4e1164d0dce6f583731b652c9e27284e71b820dcc7274b17871e1c7c39494370d424c02582c4e509ce34cc1b98d2090ef15242a3886783d2207242ece1309ca139c1b98db6903b13942738dff06e636d2308c4e509ce35aa2a1c09f0409136611280fe88871a6c96d43d989ca139ca4d405d80ba0e646d6439d854209821ccc4e7071318041fa435389c6139c1ce839918b5017602a8d550a8601641a9805d07110d4e30884431b5e207402c83d90a560c943c887df06a6364402083bf0675110e02a8d5500b2110c02e84d90a7a3642221c61100b214ac02a8d550886140c282853d1b2201043e38d99077e0cec3eb922710ba361411081df01fe360a42ec211109207ac11581df1a3e4dac6c147c789c6139c05083ba8c2315cc2ba8d991646361226cc37500ba0d1c6c84443888601546aa805909b247d46c844d989b2150e0488d9889b30104193852b07b2344c26c83bf06761f5c3f087db244e48b43ca879f24ea184430686151b0e150c6c2809904224adc42483a9075607142d2888705f6057c17085d10bd61f1a2a1c1e903be07ac6c48d830a86347a40ec4e509c618243058d9d299a361a3bac3771c711a060db92908cff1494a394639894634322adc21302ee02f2221d4e11b3910269e7833a86ab18d4681405580b2) (q (ReplayFast.packedGroup 6 0xca41c94d7d8a9a371269bc7371af90dce39b8d3706e54a6e0db929a90f318c425b933682174afc0858879079e0f2c8c3529b816612f49a85293a48650326e1c1351b86501a928c72f24a14a461b1845ea4f30ff482b526b8afa16e286bd02704e6435a92cc5b70a411b8643286e081d303a4995517d821a108a6ddc25b22fa0bc26c3c05f1b751e260db8d8682ff1e240bf524f802a008c0615245801e519291bc19b0569393e39187271c9d2e6e894913d06ee447a373c4bf0dcd1fbe8a38fbf079a448a1bfc7ef06fd18e631c8b9aa46b06d46d94b9b9736344231ccb9b19c22e6c31c515b9f92456c1e0914ca44b0f0482552238c3a098a90dd169229a0df479e52158a9a0daa347ce610d1d47e62c283b6813b027404d81a8a393003c00880e0a35b161c10251a595760474578517d833e0aca72fc1431cbe0ada064c049242a0322853c2c5214d38b625c8e2ca29f129c0ad8888996312fc9a78cb09ccb161c10142cb85963992853c72f214d44c62ce859f18b1429e0d681170c623c1a802d005283d42060e4941ea00b4f84a044ba781a62e9a7adc50f0a2a1792783c1330cc239024a0c32f065650344a0413f85660ac409f81d482cb05941024d918e66045425f8d909d5720d4995417b898a05ea753c38508bd3a760ac82f925553a66853932a99a706d46694e9184b60bc2744c1b9037a0ac2743c5870a8536460d6932b106a20cc3bf92711b22053a741c7230e3a1be273dc57d0b79176e2ef85da9cef12e408b84eb1ce3429c0a64d2fa2c234bc8a94e6d802e00940644e69a27e447c1e68fba9ccb046c31a8e409cc30cbc19584569cbf06f419786270a41232e46388cb0a41253e4a5894f0a4125264a389490a41396e0da811726424bd272bcd3f15862b3c08e8aa68d1f170c22e468b8d1e1c1434543d987b213aa729c3cf1fa537ee22e8dfb08ad2fa6051820497cf338431a8c5890072f9c4018be89c9f12740cf845e902f04cc40b4e4b8236045c5a5478b836a04cc716417b8dca1e2c0bd4e478c6e29da373d3cb0dcd375605b8dd49c8352143444e398e6e13c271ac0b3167138b699084ea9c4f050c15b41558e5e055270ec1390889386670e8e1916bd387608a811718c1386608d8b8c9a7f386469f8b349c33045408b8bba9c2701dca024e0f85a61a821ecd27d07b1382e39c8df69c0b0c5433393d9283d380639984b7265537fe3a481528bdb06d42f64dfb827a108a6fbc133270537d612d92d09be302dc25e8df0903b04cc40e4df1836237b617e93528937126c24a8163245d37ae39b8dd69bcb197c2234dd7836a375a6f0c73909e1377e099814e9bbb1ce42744dd98f7e0a7a6ebd35b282135de9608d769bab04540bf4dd180820cfa6e7c0fd0289373633082c50d1917b639c85ed09e137161b185e49b8704bc0a94dc18e724e0a6dfd1311f823edc1df8fb88d971b2c4204dbd9efe3d841e38ec29b77152c1b04db7877e21c26dac16902c2108a6d9c7371b5f054c09786889b5b050c15a4da99efe46841bc91ac9b43511c3cc40e9a40203a26cec7bd053d36668e29001078246822cbd1e31fea0f348ca4183822a052a0c0c5971dbe09cc78f417f82fe060c0c04d958e461c74a6241558d1e21cc3c1815182aa06140a84d91831605ea6c6c2870872136217dc73305f53626000833a9b0f1cdc2594c9d8b3a167c64e4d8587fa040a6c1c06d03a935f63198f0709e10d5631983549aef3dcc8fc8f4a9ae73d6c7c083771ea535ae15b82d69ac341243dd906e9ab31cdc6aac1b509e1354600794a48fdf1fbc2784d4d86f60df48be4d49977630043198bfe896712cc2784d3f82362cfa69dc69b08d902fe330868c817702fc00180ba9a6f4bdc27845ed906e216c2f64d339f8a0efc7e14d2f87823f3a695c09f0189048ea5481229a4b18dc31a8c0a9a4346948e483c12009347e1f1926a9a3704d49c1406780ce0dba0aec0f702b9345e00c82049a2b006c13347a78c2a52da137c26f0f4d344e0da93a29a1b06d495c4cfb83664de2678c1af2569339610b92e6910f14bc443455b811a156a671c285249d0d0601c834099a71cbc9224ccf877e4d92666c5cd285d32c60d8941c89df06cc9d742fb85f613ba394c1b10e5115860db856089b314dc26c441f894e107a657c03b29e10176294805c992f00eca794c5b8a5e52c2623c215287d2fa606d8c4697cf057c9b94b93861242025c1c4ad269113b626d84ec964f0c5c92c4b158a6e2c52582c21716091d66261875896470104a5e4b178602509207fc22101fd2c56020833a881f14a42074b05811a486a55cc483077121de33c93da90cf18741458656903b198414e481780fa0b04a0447c7850209b480f47bb886610e483347758c4209923b0c1b9065615540654729894e4caa38fc71f07920efc8ae471fa29e0f0c8a546f78972417a308cf1704da3cf22edc5db0a41158606993ed265115162ce87310be10f7e06a85cb07bd140630e865089e702a424583b889b3010493c447b813e081a231c73b0d3d110e2519328884b01dc52d441f82b60f660d8817c86e71cdca03415d8c16095a081c737036a205ca0d405d86ee4c7a02ac1030646138c273815d29c201746bb8e7b00aa00dca768e8d02e60dcc1ec8e6916460ed4a648ddd01163a5410b83cf017a2ddc5b88ab90ec1) (ReplayFast.packedGroup 6 0x6168319197085e473a05fc7370ada0b0c0e480bf096621b40c28d9c812315d42d4408596e6331c25f8cc080b3214ca20405580aa38f43ea8e8c80ab010402a8e2104360e64750405580b207ac0ef8d4500aa02447518def1b4a0d4c14394350ada40ac74680851c7936969398da49bdf182c3048def29ea39fa20bc0f90862182420b501da2024094216901ca20310e42179100aaaf14eca2455558cda115a9a8c2d5063917862f0872c82cf06c49a8416382ce058aa8fc0432a3d554e05283b69b17387c70684351b1555461c19544aa9f14e42dc554d82d21b14178554b9d0a10bc72155498cda118493d55479096529aaa2c53d068554be19685392a5d058e0b1802aaa8754c474555419c6e10b42198e7909063a2aa9fc045242d54f635c849c90fb05a443e46bd8d7a1b04290553b8896364a99dc533267554e600a8027024d54de27084db19cd54d611c8d828007138426e8002aa6710cc7455531886e367aa97c5810a4154b601d951724ae0cea2bdc4e109ba02642bd83acaa5714342de4827aa32209ca8e55298896398aa93c01b024d54969518e0ca507086c95043a7843e4a0a001c7e724561fd43eb83a700060ceaa8bc4e109ba545aa91c4332a3b137426d951ca67710b419e933b2a43137426f86090821547e050802aaa37137426f842d0c12546c438551d8db21322a8dd33b0821546627084dd0ae60e92a2fc4e109be517aa8bc08f074d545626e84df01f2104a413d22d104d544e02b835aaa2315cc1d544479bc24f14223550f8db614b42d1544581b65112a86c6430c92176aa84c66f0e5954060d980772a0105be055816e80db01b4a84550b8cda1a828fbd1f703b1430e86190c506f63bfa71ac0b51c6929a6573807714d154262aa836eaa0f01f403d8a26aa0b19d422e55038c420982a1ac535286953fe834904b077a4152723c6311c8d187e311861f0e5953f6338872d0c46117aa7cccc7189a18cc66254f3835a06bc5174a7f95fe01dc53f46198c32185c39654f1835e0c24058817ca7af06bc9eb533f81b64cfa2e8c5d1039221d23a4c117029e1d2422254ef8cd619a429052598b624962989c741262619a432186a09bcb04d46f254eba6964972a74c6b90d6a1c8423084630c9237ec1b380caa9cb1cfc16a92aaa9c71ce4a1054e187620faa3d6c5690e6a034c92e87ad164d51461c394508d0b1cd4a108835106e21bc42d86850e2217caa6fc64308c553760e4829ea9b7173406993a88aa3154439654d9884e10cc8ed54cd8372091aa5cd2c7048d4b9e39a92e6a88b174462094b9046d48ee27083170ba2511411b411fa476047aa64d19b0856463aa56c539295a16eaa14c61b083924c6a1491a2925b24b4498802a895712ac31892eea98b013490954bf8b120ecaa5ec68b10e620e46ac54b98fa61ec202ac05500b152de111923ca9631ce4a7554a9886a10bc7f654a5887240aaa4dc56b0bdd338e2968ce29033128440c53b78bee4eda40ec2c510394dc62e893709b5b19e46d64d838aaa360a68fc5851a3d01c61938070a7630c5c9d8531ba6363782932d2652279521e0f481db214552168c98ff3078246da36ac6d5067539c60da8e70a1834304a3bc21b28ed434e8699000a8ef08741088fa49cbf397c22d547383be50a2a38c36310ed51968b481df2111511e0329392a87f1324414c8290fb550de25884bd19ed50be7cd817120113eae10c820d27a2077c7d55429a3b610bc8375425885a10e40ef905aa69f40240ef93052345421e84381df22a142668d181df2131402680481df20913e8e7d181df20053e6e7cd81df1fad42ae8f581df2155424e84981df2335404e299803f0872404c32050cfa69e433a854d2f103d63b9c97993cd02e2077480844738e7211cc6ee4ef39de607ac0ee90a8a83b4c34841541b8a9e074a965c57b25962122a05c46d1aed501ea068466a16b15cc2ba90b4a7c33dcc0ef8ef09c5b06c408b8e2c9e0b21ac78250cfa19e083c7fb4ef79dee42b40ee8f7e9def07ac0ef8ef68bcb15341f385e4a5af15a496b53db83ba428a9ecc79f03894f5604c9470a7a308641068f92a17b3f2410790bc9d6308347585311a6220d429e7c433084e3dba779cef303be3de29e6c1dd1f3d4ede29d8e7a9d5f3abc0ef8ec2a057024c29b8041276d40a68149033085a40aa958c0f9085e4ac29bdc09326f62c529e5c29725720a4a9c5c52b23d9420e841938b03d2076c77a538ba7163cba841c1e703d6077484153af9e9e077c77453a38a5614c429b91a0a66f083499b53938a9e07529c5c1df1dc944e62db8d94a24f449c21c842f2271449e893843122394e1e9c38ed31daa10b476f5387a70e10e42178f6ea70f3d4c2188f48a6f3012490b5373802652e29b7cf0903be3b829b2c6090c7d3b9e9b28f4103be3b9a9b2c1dd03d6422a1ecc4bd03620f629adc12705294d4e327864725f541d60f581dd20e9434e10790d2a69f08449b7517d8c4e45f29a4c03d1da54cde04c826ea6431c8c38e86fca6371ce4a734fa783e63e9a65fc4a7197d4c0608b81ad1e0f0b1478352ed843a3f32860cfcf041e4302973c5670be54b6e82c842d208d4afe95f8466a5af3774960d3450bdd4afe72784cea573040409352b58e724e1a37bc1170ded4ace0d693c2a557192c3504165a60605949684dc58656))))) (q (q (q (ReplayFast.packedGroup 6 0x564acc878f27855666195832f026604d4acbc9a7281a2812acac9d70f1a50344cd55938b2217c2ac8c8a3281a22c2ac7c569296156360cc831cab171efca085589ab12285c39c8a1cab131cd439b8a1293073bcc36f8ee691a325ec4c188d101aa1e32ac3c8f9281a242aac2c77101dd3ac67588eb4ab071cd4ac0c5692a0155fe196832f0eed55f69f282fb0b9d3b4e76984c5097e27da769c907096e244247fc9071da623fa730c4610cda39827e2c21b1f8955ee08e863702f555e60598680aaef178c195832d01be0faaabad1d3085e419a8e5c32b065a175c1f54f6986520cbc8e59193085e417a769c8c506ea007c19480171126020403c8f691da63d342178ed89da710ac2138ed29ed30ca41978ed51ed210d47a4557386560cb42e285cb07d62792ab8c329065a042c4ea556faad61992ab3c32b065a034c06a9566aadb128c4ea556b86560cbc099813513e11c0606f8700aad3096c1cc49f1933e50344f8556793ca1c044b255658c461072ab1c59b104555860da92510f862072aafc4c516f1557629c85bcaab70a0c81255598e5a123487f54f58de61bb43965137a062448c217913686a30f841a840bf8cc202fa0b3c159097a0bf405b816686ff15b41bf4b89894612f425a8b88a67312fc0d89338a9d700e40208fd08d8f121436354cf8afa15fc39654c382660b14a044e5f86ce19e472f54bfa0ca09d480f547d84fe09e48b653b59c322af408e8af2a5271cec35252118a0a51f2878c61b084543be393871d0d4943b632186490a413a8e3a18ea2a1d719b433c82d6a1d31cfca6750b1811e02e2788c03f0675002e16d800b03f138e637a954e9bff04d46ff8de49c6b484c03983429c4f15ac39c94ea907f06dc71c47eb8fd601ec03e8a228fd7295403b8ac88eaf19e4713440d890645f21a0c341079a10349da87ea8803015c2a38327005e14940468575107e1e443f28757080250e23f5cf11072243ba206c3cd0682103487745499c6a2952206c3cd06820f1c87592110a92103400c80110fd6020c78845498a92151c83c806d21d11fae23283cd06820f3c87892110a4a0f1c875840d015642c42ba8021003210fc87690e9064650e43f687e503ca1eac41f90790c0a4a4c78a87eaa1db0f341a083c721d637a61f083f0881b48441e68341081a41e404381e51e211faea0681d0881b0d041e683c721d60f3c87891091bd2103496a860307f110369088341079a0f1c875806d21d2071ca5f87a9244e1e5c2068f1100ca020c022928b20360a0486f440d8fd6151c1918525079e0f341a090f1078e43ac017805729a650e41eb94450b4e0ed48588483011a3394876840d0ead52fe1e6834125264dac78893b583d64842949c341079a08ac11c8b05216148461e6834121e544262c48489077101b61f0806ca2070bc4a3a50ff8c3e108a87cc489297d3c4e24584ce868343e4a628341204243e41e383cf03d63c4a87cc38b071a4a4c78b50f5a9860f84908800f002251b41b750e787c20dba1a0d0e7068207ac88243418682004c90f4341a76a439c1e383cf068243e487a9103068543d61c58341a21243d487381eb21fe03e4298834121c5533629e8658a1eb4ed41e383cf21e944269da90e7078e0f3c87c910921ce43f4218910725265512884d0e728b6440e1c5921300e607ac87f50f983d6442478a90f8a1eb43d478a9102a76b439c2838343252707ac9495359a456534a949c38b2209439e1e383cf27fe439c7894f198c363c5624184229e270d0c9e492130a0a3c64789801100e62ae478a50e787163c5a80cc27505060a1c80c5025a04a09cc14090e6a04b40fc13690248f0f04cc3c3881ca4df06bc0598af482fb0564180817ca24f4a4c92f4c978a0a145432c4c57811e05dc1e280bc988f10cc64b4b1f988e09b49138797251513962728c56963b18841334b1989863a72369c5070b710f6e11f81d4830f14d436940f184720f6c07f40eb81d6061c078478d862a04cc3c64b0f833e0bc2409d32b087a204c4194aeb89460e5c240d32b277e1202332c665163653d45758a33161e2b3c55a80b1163206bc9cd876f106e13aa575caeb16312c3ea668665963228cc55a81af0cca2b3c57592a50e7209249cb8ae095d7449c55a46658cca082c937466594662ad43328b1f17262c62332cb1914662ad40589359163a06bc581859f097a4a949da88230cca20cc58785c506061ff406f8aeb07a653947d6839529aa53e61c283eaa6b32c0c51994f916364d645678ab51632167c25e856926e953e65198ab526b22b3c05881af163238e441b876f273653d61268ae0a9cf07840f2868ca6b3533439a856914662ad40d7824915c2034c58180b326b24972a66c24f1635510635d92a8a6a31d0c9a854358a06143c32c4d1783a607442868d16a6eb4b0499453318c0216fa8f6c7392661449e25e8b02a203072406985cd10ea4dd40775029859e36b27d6c2d50c961a8a751c2d30cde1a92750c5cd0e72539ca714e8d890a107273fd12720512f9e16382cd14ed236ea7c8e4717cd23668be940c871f0e3c9e4402b91b623640154e3d8e4e511c15a4e218b020ee26e7cdcf035137be390845e9b4b08347d64d9d8a5e14a429991ec9a8b145c28485b88b5306eca6644b390ee360c6d643998cde0aca1a9c1c9176100de01b81710179) (ReplayFast.packedGroup 6 0x56248e5878e90432084014832f017e005c09388032afe127ca9e81a103321ae427182d9100a146c195832d0e7e0c7415c82cf04ce4b8409692bf07d61cb43c7865d25ea20d443794150d112086014832f017e005c09388032afe127ca9e81a102ae0b64402851b0a120cac19686572b524afc23383eb281a1e3c26d873703624bd4419883d24e22c64468889e8f1f22dc059878e900702fcabf849f2a7a06840ab8313100a27dc45795670e6e55bc44446b18e6a49ba1d0c329065a0cbc8c191b1085e41420afc80506560cbc35840bf900a0e8405f8a0902be093c4a2415f93b222cc45e93cd12d502fe401880507421cdc41093cd108e2064012824f02be1acc00b80c512921cdc014801f004a005c49b891f112e25040db892715d602fc49c83ed12592526986802505b2145c104832b065e25a44af89d703e650344a4899a92d34c3401282d90a2e08244b789691136384c467496f83e622f4ac8894983924f4483848bd836e20fc05a93c0908f009416c85170412093c00b89d512ca24f40f988af018a4c3490180b503ba3e4a3aec3ed0eb92086250956c90070e844fb93cd12de009416c851704122774254851b0a120ca42888017100627ac1f688b7139e093c1998949018a02d47d3475d88da272a38bc3fd1c391ac632f866113e10e86ac48313100a0cac19780cd13aa27744ef95b113b222b440c84db09421acc99483a113ad1006330899a819b2014195832f13a222f4abb80cd13f6284c50689731176206426d815f01a606dc503883f281a20f44d5878d11d103364e888bd2aee562418988050802137435980cd2b2e27dc4b79419116e1c5c42384a901a61dbc42d88210be24db41e395ab01d903360af86b309ba55dcac48313100a0cac19684a309d220f441c86b1108a17142e683eb12ca226c0668819036e25a43c688ce8d63197c33089690eba5642200c313100a0ca4195832d065e27cc504896b12ee22cc25a84db09d2034c75085cd036e1584418883710464a04420876f078e0f3411a86b101de45dc200917e93a30f5c1fa497786560cbc32f866114010e86a0688310742266a45ed589062620144f289eb13da27a426d881909421accadb84e90cc220e442285cd279a2582402c9e1117a25dc40285170a12146c288894f142e06dc4fe84b5049e2874ad7882292ef285c4f089fd096a06dc27588370ede02d49cd89772aee4ee44f74805917a201450e851b0a12145c288894f13a2092c4bb49d1900a287450b89e113fa12d40db84eb106e1dbc418880106520cac19680d301de03b41e683c722ee31044f7918507da0dec4e84495865a0cbc26b8494900b285c39c95af13c227f425a81b709d620dc3b795bb12ee55dc4f78805078e4ee2addc739036e31ca3c4c56d05861e2294dc329065a042c4ee47298e6e1ca2931c313062e256a481c0d501a6240cabb88f08a4f149c931882e84f74a6c059827b110937561818dd4ab7306b40d98892ab2f0cac197865f0cc2565a4f3c8dd026a279aa01c0d501a6500a470c32d065e2382984c301261156de195832f133a50344f3559186560cbcac8496986560cbc4ab940d12d156d60cc82f2ab670cac197865f0cc2561aaadc2ed05de066438c831caa8f092c4674a01940250344d146e18dc220caa42c6bb0df547b68f6885e8f6f18543db54198b961734a01c9eb2aee25ba4e9c0d501a6274a9f0c1b327b701dc880501f9fbe0f3430091b49fc3098caad4fd3816615827b4c029003e009400b802a90770e5c41d4ed383461cb2238c329065e11c47b4842b086a462a238c329065a0cbc822904f20ae417c23884271da50ac633782b08f6f03ec16d82590f6e4ada7aac849077e489caa3441989be137420c400d801a1fec1d64b618072023c5b04f178a6215cca0c81c49da727ccabf8ed313fd3bc630085b89b8b0a0c14090649363500c4d89181078e3f4a4e4d485139246041e28fd2961f009400b80c293630efc4d849cba5c204b24e4c3bd07963f824d8c3cd1fc118462b983bf0b4904b6194832b1aee04b228fc25b05620abc3908b0e88171ce40588884825b04b428f83a3a7c207ac9ed412d874604b40f48f72825b04b41678f2a874704b4167826b83ce07ac89e412d865204b47a5832903d64652096cdc504d626041d1812d04da07ac8b443a39b8a09ac1d181eb03ce077489e82a1214504b6096840a8747146c014801704c60e8c095840b865e43f480f842f13910e8e4c0826d04e640e4096c029002e04b2135cdc51302146c014826b04c61842135c26b1e5614dc0208dc5130218446e2832b065e50344e5832d1ebe3d9c7aa851b00520c7c15082651de20b6402f89b108160ff419e87d724561d1c1d18dc884d70cbc7b38dc51302146c014832b04d63c5c1318265281a0b644e589b107fa2722ad8c5cd0b96274e4af957713a556be2e685cb13de55dc4bb5573834255caad6c4d7021556ae0d988e4ab530ca419795a7a6164664832842f23a1569605a80eaaa7b0cb4197953cab4706dc07655a181a64fb60db93ed26554efe3008228970712fc0d8873317064efc995559fa032409299ec73501aa172c2b4933cab3b0aa40eb559b836e208a9e6d577139b09341fa48e191c221f446a49b1865a0cbc4d8887d13994f0e0f593cc8f1f06bc4f589c111ca27dc27080d50626)) (q (ReplayFast.packedGroup 6 0x19640148017024e4f3400f83290a220cbc13181d92016042c15e829b11ea407408b901a8217146c01482b9019a142432c8017024e0ca419789af11f225ec31b830722c9033605f8743279a146c01480250a2e1aec18e819903360bcc17882050446272c98686f90d22192c1ee40bf861e0cbc19680bf10fa0cd40bf810b036a201439b80290652005c1958127120e56cc12c84ed106a1dfc3df886f0d1a1a249858467281a23e4a0881e5298502fe06680bf13690cd606680bf136a00a40bf8017024e042c0da88050e6e0334194832b065a0cbc43e89d5099e045c25c86f720b2411c233842d281a3c1c4cd430f82fe0b34402425984b2128425c890c84b324442568a0882ff03347b4415f8052005c09388fe82172774066c15f08f2042c0af851b0a12033432884d7061d033608580cd02be02fc402851b00521424194832d065e05fc32b825922fe46242188635208225fc8f984af1fa2452c19b892284b30334127815f019a042c284851b02fe195c19a89cb06662014014801f004a005c1968923125a18d41c891c703d63d920bfc10b019a057c05f832d065e096418783a102fe12c4495417f817e03340858259100a12bc4e0839702fe26dc4188801049631044ad43a186520cb410583351cda3f448a5833786520cb410f8601230d0cd6105832d065e0cd4736901e866b082c194832d085a39b43008400861f0ca4196832f230646c421691c284b3042c0af80bf0a1200941948017065a0cbc12c918323620e8419a833727ea43dc8ae87a70432082c0628fe284b318ac13486c90216057c05f880506520cb437a8259230e452c24a86b31fa213140bf8835102a10f40b8830f0f9e1e6c94544c5817e0cb419784c48d67042c05f8805065a0cbc05683d10ffe20dc0bf84c5938212c643e84ce892b0ca4196820b043e39b47e842598dea042c196832f04b246d4196832f02160f345878fde84b3057c37a810b004a005c196842f04b241541e680c31f1509660af8337066a1bd408580bf0a120cb49fa825922c243ec3d3820b043239b47f3425982160cb41e68259041639b47e24259879a09a408580bf092a03ec30a82590f721e6c0494495865a2c3c7d8410b82be042c23cc49f092a55fc23c410b817e0cb4197810b10fa27041cb89b7065e0cb443e80bf11fa201439b84e9106e1dbc25880b3114d12c69dc88a6895f1aec84f4397819a55dc05f8805114e256c45e824f1255042e06680bf0eba042c46e839711c1042e40280cd0eba12bc0af810b09620e5c6c295b689630cac19786b3134512be504839713d5042e40286610e6e13a4a028dd7106a21bca7340cd819a284c066832f065a02fc4e2887d141a24540ad815f095220140128329002e1cdc26780c3117612c40598fd5085e2212066c0bf065a0cbc066849f099e21f447e89c10216256cabb83f4821720142e6958e819b03346a2832d0652042a23cc4c50982246a08cd11b1f79033628480cd0d760464a5b93032592066439f92cd10ce1bea08cd441019b55fc0af80bf137a12a423c8119019a1bfa08cc329065a0cbc8d8918d077e4752066c62b02be02fcabf89bd0952201439a832b065e0ff44dd84af062a1984066859f0b321c7c9ce845f02622354162868910e621b43c187bd053a1e9c08c803302a1033619680cd238111e60af84a9017e146c01485090a2e0cac19785910b7a089c10584b107fa11e44dd940d04cd12c6194832d065e46c48c683c11fd911e60af84a9100a1cd405f8329065a0ff425783150cc2033487b918322ba53ac19a87a6819b137423c8397136e55dc066895a895f0cac19789bb281a265a255c7210df5125625a84a91411057e24a815f13fe0cbc19680bf137221f44f98329120e12c44fb84cf0362042c4fd85090b2252dc41195732591125640293cd12ca22bc127893d117a27da0afc0bf1372201439784ab065e0cb443e89f3095e1aac26e815f13ee241c39488311066207c432883b27c627941849577127a259418b8495108112ae197832d10fa1b241948591099a042e587810a892b173412789fa819b17349d540bf817e033448344019a423fa48c483c71fb502fe200849509822014318851b0a1202fc32880290652005c19784ab024e4bba255c0bf09ad100624a880506560cbc4ea89dd095650342008029003e009400b832b065e50344cd802b058a334a359d40d0957119c4e54495817e033448d417f8e6e13a2066c51b0a1202fc328880500520ca400b832f092a1354066817f13b2275409384aa82ff033418086ad017e125426a84c50a361424328880502fe033418088050e5e1ab40ac89f703621b9c6588591015a1e320bfc72f06520cb419786312386475c8cf86e5078210bc0bf887a819b02fc24a8025002e278c50786b3019a030c300878c898b131426384c313fd13164f184c513a9125605f84950d521e3a38fc329065a1c7c8b09153077a45c23c7c0bf0a12009428b801701863bc43c6c0bf09ae2014194832d253655c408581b113c60c0443c40bf817e55fc24f953d02ae0c4c402878f1222224c39b81b7265620f448188c509b60cac1978d0d0f1a561a3c7c025017e005ca9e815706262014014801f10061e3c4ee88ad0e6e06c497a89d3107a00ac26d832b065e3434aca478f817e55fc24f953d03420b6440288210e6e) (ReplayFast.packedGroup 6 0xbf447944af83723b9a013c027095e2732284d08503be451a268d3c31d5d131600e801500fd12be06f85e30b5111e62da81a3a49e08a2013c1b9004e00740d143f78e6216743714027919a009c4ac84af12a60bdc48e824f12e2226423c82b907ee06f40dc81b300ee13144aa875705a6259c4ba865f026a1cd46d744c5804e25642578953003a005403f889900ee06f40dc82551dc6077c78d44af88f20b3c4aa88cd02660b544ba866105720fdc44c81b300ee36cc4b644979e120b6c78d4479837a11e44a98495aa720a4223cc02712b20be447743f7837a18ac1fb90dd0526254a1fbc2b9066e18ac0138959037a0fdc4a9829505aa0b3c087897512aa2334099801d0376005444c807f00ee052c3be87bd103a504416d81df1e11052e0d9807702950fde1418337803a06e40d1c01500fe3b9a013c1bd037623bc01382ed03320bbc38c831d119a06e40cf8721056e255419b897905aa25d48538962804f06f40dd851d0a16254c98182ed033206840d1802707ee19640de902487ef005491c402792a606f40138015024a4062040c16901010cde0de81bb26050cbe0d89250865b06b458b84bf0f9220e49cc42f18e421c6cac682f0829f1984099877f0f7e21bc0a7881d0d120cae08794168653162c2a142f58d221a5c39641cb814249b20c0c5f70bfa1862096c435085e44d2074c7270e3a1a7a05fc66b0aad02060de81bb0d8a0bd2014c1b1097a02cc0744025893a125c35c84d6803f007c79a837b22a1007e1bc83771e81005e00f801708f22394acc81ca803f04b400bc0bf003e02040148017004a23944c689f705aa244409392e1116e045c03b8ece804b0094332956b115e01dc0c04025a79a009419488cf118a4fbc4474329817e0ca416a93cd25c25072194c0250e720cdc00f8081130e04d472d88f4863f14cc19e430fa27e084485b41cb804a02040c08dc1116d060601280810366054c3c0877f0ede20d40778de12805057e0db8af4827301f476d401f9396007c0378017017e00a4134812b0a364f34986908305a61a6c7f08ee6825b04b4012873911524f34a7181b7272e257200fc9cb04d24f349868139003e0e44841401f803e005c1874139817e146c01482d30d36098c9708180825b00942f380bf003e005c1ba83f72aee4c3404184c5025a226c2b590831dea0b4c0e488a2825b009439c808129c606dc41b876f025a03bc06988ce825b06dc03c9299270900ae1bd9118804b04b4012815f010200ac19b93cd116e228c458889b111e04e40e49004825b00ac012812d039604b40158337004a02045038a1311d2199c09c9409279a1df44b987bd29b9072e19b808107da072ca018a0511ca04e40d993a6839702040db93cd039625844f388dd01a64e94a0441cba79a06dc93087690ede4a0441b85d109d6257c25a8964825b00ac19b802502be02044d589a1134e234c09a81b728121e041f6876f24c22672015c025003e057c28881d7017e005c041812d0056266424a869b05aa25ec2688ee68057005c00f8083004a057c28881d7010200ac0e58ee503924f344ae41cb802e007c041812d0a22075c05f851b00521a6c9e6895d05aa072413189811df209d4771402b802e007c041812d004a057c28881d7017e0ca4195802b0d3635cc18f81cb1eae077c775431f86524eba0e5c025003e057c28881d7065e0ddc77a8f6b039610b418f8f7f0c0227ea18fc32f1ed610b4304832d1ec214cc05f867d00520c7c1df85730f2a1f5c4319247195e18f476d8ec304d247ca015c025002e007c0418494804b11e40af8509004a23a403b88ba804b0cdc014801f004a005c1f684af005601dc456450991a601dc45144af81024f342578077116222dc457889b036a12d40e484eb0f86507a257c8dd111e237c47288cf036e12d42e8935709d511e623c84af11ad06060148329002e0cbc0959387030226120afc0bf05a6057a268c32906560a0c6b944c580fa12be03d888e892b0204194832b08e23c8a23cc07d00ee22a2238cf2506ee3cba1d0c37906fa44aa066c6670e2d02069e680cd06ea0202187c0832105078639c830e819b033446b80cd0052007c01280170742239444788df036e0fb401588dd096a13ac418883725021dbc28b85110a12146c06680d508e2232c07781e1267e551a238c0b501d90f7637a85c087430334472888f11d2538c0db8739106e4e5c42d88cf2aee237418785cb27a50e5ea8584650d45033697080cc866f398405f40cd819a04b219ac73b2555033615c80cd02bf02fc3a193cd02bd0af60cd831c819b4f340669263057a02fc23095b90582265c4d088a3133e255c47c84df026a01dc0698159022e2a22187c0d526ed0af69e68081a61a007c00b80810572420a12cc7230df505fe1be90c882bf0c740cd930d0215033615c93cd017e1d0c066831d03360b04986899f021719bc15a40cd8572033405f8743279a0cbc196887d0052007c1948511002e049c085831d04b213440cd815f022e411caba956903b2078c807415f8052005c09380cd065e0cb443e84d108e202fc3a1831d03564f3448d88f1121a24440af88931c02118441a88311216206c94083fd026a1114388866710ea23e40e3851e82170ae4066832f065a21f4195810b281a0b1c4ca88f51312261c5c1898c8217146c15c80cd0a12))) (q (q (ReplayFast.packedGroup 6 0xf3c6b3487987920f2c6c0475989c61d645c58b7909522e5a3acc4e30eb2053c660436fa4260d0c007850306dd21ce0f481e71b790bc63999384857b0b3c1788dbb05661c6415e43998e860af41cc464d802249fa322c64d0c8a1472436cd8310ed2186080828d0255002e305852d0db615d431f8863244e1ed40054847a7ee099a338c671027a116211ac2350e1a4e32421c0b124b517ce39c85f2907b034c3e1483b897a3f4a410d27129e120760599294900b05a43628e90900702ac2c682048fff186c6da92d08903056c0d884808f8706dc99a4225813e0892338c45710ee19c4131424ba58e092ca3a47a7a92a0d723d0c6b90df11e3e35584a5108220c49cc478d8e4e1c7435047898976558a3c3c04d18dd15462a68550802f005c8764783802e49623aec0172a3d1af600b86bc82c7005c0b14729802e53a238fc01726251c5e00b94ee8def005ca8646e7802e4d4a2edc0170bb504ee00b813a8bbb005c2ee46e3802e4bea2e8c0172539170e00b888a8b53005c89940cb802e032a290c0170b85147600b8520856306f40dc82d10561146683a936e8a2f19b42308d408a273e5c0ef8fbe85bb06c416e45118e624eca285c6610f1112be0da8e26892f0f04a96422f836a08ba24ac6231d19061e01c818688f314cc623433784463b1a17fc66929bd0b7e1c090f485bb1ccc373426f835a39da117c4b509d508b61838d908347137c702415f841a09ba0a7c4c3286d02060d69250804702d42cf8860803b1ce40af4015837a06ec0409303004e0c5c0dc8497066e005400e89bf121e22d416e82db035e0be40e480d3131636c428b8a150f0e238a00ec023029e136c00e8015066e125c0de81bb01024c0c01383171386244c45c82dd05b60be4069898f0a2e286c3c388e68047068c39c80270b9a053c19b85911046008c455890102ee2bd2011c023029e009c2e685911046089c39c84bd0b52224200ec47900450056011801d049e005200ec337037a06ec0409303137e243c4d282f9003a262a00ac337037a06ec0409303045a00544e189a905f2263c00ec2cf0929005639c822d029e0cdc0de81bb01024c0c0138015095e228200ac01d0372005403f822f114a0be484182cf113908be39c84af004d08b60de81b911ee244c17f87570e72230448b88912b0224220d1c1a30045053e0db81b11121008e24b822d128e008c26d88ed036206f40dd8081260624a40ac8027062e144416d82df0a2e231c4a58737092a0ae416789250cc2053c3c3822f108512560de8494818306c49524023845a251c47681b10046009c37181bd03721d5c49f82ff118e252c0ed81dd03be1cdc2d54023802a008c060889511da06e47cc80b3126508b624b81bd037602049818027004606e400a81f311f626fc285820f0422030445290c11f32034c116860113861ce49eb450b837a06ec0409303004e07cc2888517138e229445e89b2892f17440138497049e23b44a3889501a6142c28987b1046a1c1c01489328a27093c44a850b004e034c47681b12b09142e28e850b0a32144c03b88ca8c7b1ae49544497837a06ec0409303003a005437b8497137e243c508833705f2262c28b807f0c7a28542b48f088def009c11582508dc707244924497837a06ec0409303004e125c4e188a50b9a1ce4953928110ae564c0d14497803a005403f81b9037618f47708efd03be125a31ec1b9037641d20d1c1bb034511e60dd8479010117462e8820b037a06ec0409303004606e400a80c10dc63eac7d245d1841606f40dd80812606009c01180150182174448788910c7a144428b8917117a240231ec1bb1f4a02d448045d183760bf47d280b1016e22aa17fc1bd037218f2040c0270ba20bfc1278081117e287c372c1b7098b1ce4257d39729c5020626282ff049e174437288b90dee282c04089c3095e0c0448946f7836e129439981b9095e420c37b898f060e244a37bc2b90a2e0b3c50d88e71352053c75546e58ba20bfc26286e50dee009c2e6888d036a558c45546f7897622aa372c0270e6606e40db939726524f9424f85a9015a260c57a45a9804e034c2e681bb045216442f8885f0ee24ef446042ff8ba2009c18b81bd003a06e40dd80150dee0bfc4a888950dca1ccc06981b700fe12bc2d48925039204cc7718ee105b624a40408943229e23b22d4c51d037a142c28c81b90a261d5c49f85a9129e18f616982b08b5304d439982cd0cbe36cca0486dd1d310bfe00e80150b521bdc00e80150e2e01fc01181bb002a030431e8eb105fe1b8a38bc027037a008c0dc81bb002a0bbc17680c10e42067c9e882b70e2e07244d64717804e0c240e488f68def1bdc44a88bf0e2e0c2444846f780ee1b9438b86f711d51c5e03784ae8def0c2446046e58a3a142c28c851311951b8e47d80b111491ace39984f08c7b254445f802303760054060891901623ac20f7c1c9164e1e840f74497837a06ec24b45d1943222d419b88e30c7a01dc4a3824f0ba118f6184890e8ba3286419b863d1316145c50a88b5003a0054508873100fe238c0d985d08c7b0c1c48745d18372420c15c8027037a15a42d58ef5140607243ab89a48b5301fc257454384960fd228fd48724c9146e2b485f283c306cc03b81e08a2f06f416a84948a23144428b8929060623ea28bc2f705f223b2288c92112fa) (ReplayFast.packedGroup 6 0x1cd4a0949ed860e55ea3a4c1350e9127ae39a934693d314bc7aa49e79cbe21da4f2c325259504ee744813a8c733c0c166863893c713045ce49e1916e27545c549df85020a0c81942b3a326466421b9044855f0acc0dc82ae927310ac49c9190876b0ecc1da89dd8a1a276600c81d482c7058c0d449d79e460f3479849d58986131c67f49d38f8e40e413990e0939f1bfc3d084ce8c671cbc319868691430f1c45049cd939a3aec1df8ec4939b0f341e08f62926f4bbc49b9307119922de9fe89cc820f041c45b49cd810a12dc25c8b7e8dc31ccc370932a9397094c58b44e589ca1cb216ec30105b9271e38b89550dd21cb24e2c0a9076926d64da8bfe9387121426649c1979e07245d549bf9b06420a4dec6b90e5926be4d789029377360c1d149b9a6f63cd24c7c98f136f07a40f38f40934b26940f481db211526d656c8117168d1f8e3f1913c936736840e249af8e3e19ac19a49ad8eae360ca0649ab864a3c5a4d4c489099921b64368756934f42840ef91dc934b41f40ef91129347443c10c8fba934308647fa81df1f39267e21095a6933b0ba40848266931f3c840f5911282c30bcc0b088e105dd194629c8650841b42f410c820d1f51235629c898e82c7058c46a499b81b648ea4cccf2d03d6450a4cad2811329102629484090add265e07e8126932b072499f44ad8e56334466084ad16f11cae5c4872a931f1864328498d814244222e0c5150b8122be45795050a3919d633a85568fab19d43ea498ba0fe077c8914989a0e6077c86249878436084485f497d92fa3c2a4c2c21104363bf24c1c2690ca9260686082191b49237e46f8fc892ff140c287865092fb08347a141458556051246ec8dd22d525ee759821d1e6125e610c8fc092ef086c10e8fb492e725cc6994975a8ee434a4b9c3c723f925c60ea90828eab1d5489f496f9dce086c77b496d914e074a4b5c6190c420a524b4c6250525259e53b8ae927f6314a4b2c1b314950ace48d82b292c71cd434649619c962aa408e8adc92bf186432b495dab4e19924adc0a107d525661de91ba92af116433d49558e2e1a7a4a9c8bb0b75060629c81810cb1254630c93e6929f187c917494b9c324ed458d46839fea1a0c7fc48cb8e86232a081c10314ed252630c86570a0619ea4a3c06b03a122b645388ac8d4351e4131449b89361072322c91b0e590b4616886450d41251633782d10669250e39d88aa92834dcc8f9493f836e34da49ec8a703ad19c691f8670927310d44664937919a10e497744e589ca19d428e49338a2a081a496c4391ff124ae236950b08c91f561b385568b83141c2e044a58faa12842528a9c9253005c3c64927885e10e47f849258c3e248e083922e9243489482a491f9f123e441df8f8a923b10e421b9192923719dc339851c9233162439649179ce2355248ac6930d321cb2489c5830a39040e5798c67020631b232dc6210cb5244688791690d0645b2487d167086a40e2486cda91a9a3d441bb8f5882ff430c486817f1e0124361bb83791e11242e2e086b50a39242638b86a0920f02dc05a8a4491eb007c47a9148920723e4390833491ff154cace48cf9e86233c8b948fd889e23ee01284ce91f3192c47bc73b0df11c6639087190d410f7629c83dc91eb455c1be8f3691e7445c143902691e31bbc30c48ef87d60fd2476c2a128d123ae45381d8818b028406248e99a821a8c29c871691cf239c4748a27023a2882474c1170236290a473ca3314da045452448e5807242c2471c28722d9238631082628923124476942eb85d608220b5c6b902d5228604788a091bf086c46ec2191fed235ea5f828704e6441a46ac0a907710dfe9fb917c857b1cdc0db807b06fd09be0c5826e84b7096c15e48d38a6e3742468c2391005233e0f6911480d701ac03481a8821b0434313812084ef14cc98f415d84ee0572466c8cd119e41742199042919f109c214904c919b4b6c83548cb8cde383a463c569059a1a2a460c8c117ba2f642cd8be0918b0a1ca5248c1993a326c2d08cac917f19b423086a480c70e1c1c8845c80ab0154031455180aa15420c0c05503010bd602a82f4917b0154a8148bb80aa533a45cc0552ab122de02a90fe916b0154a7a48b380aa373a458c0551639178602a85e0915f0154a7e477580aa1dd204ec0550139187e02a861e8c33015430c48ad80aa47da455c0552a111a9e02a86a691530154a6b462180aa1882083c055020d1ade02a86b6914f015496a45d180aa174207ec05501f91cb602a872c835301540d448a580aa48e2271cb9909c5228e0e4944491434a2c01c943c913f03543e1489d8a961e5244dc2390451226603b8a6c826f182433f4055826e53b402a48978a1e195a197c5cf065d2256010820691274c3c0eb489184220242447c23904420942446c529007e0cfa444c00f2a4d21e639c85f08fab2a5c25b8aa28eb306fc5f244e389c62dfc2528b7689c7129c25f8cd4826f04dc27187590e571cac25c8cbe8e572ddc2508b7289cf145428385bc826f04dc27383f48e4b14ec2de413789c6139c39283b30e56180473a8137111d1cae30083c3077a39143ea8e948e4b1804395872510f2163c444888d111e39d41de8e44911f0f241e18e30911b012c445c2211a5522264448d81078a39d2444c3cf078635ba43cc4e309ce4a1c58988791c8a)) (q (ReplayFast.packedGroup 6 0x16c4272922f11be4bf46b3890f149614ac0e287970f3648ac3e78d6f062205c4a5448df95ea40ac690914c80bf0b541348223052a0dfcad3805e86ff0dfca25405f8416088c1248a0707ea0f5c18d822715ea237c26784d7108e1b24302902b14024bfc8bc805f2331237e4e483e311be27fc4584a07971e281cad384cf27ee512a334c66905ad24b649683c1209e10e48de41638b020f940b14fc198222d5c6308c5f107629b2503ca07171d267e4cf959e971f308c5438c79198a1eb46614af5971e2e345b28b4f0f5a2922334c24906360e4400a8a0b07ea3f0434f8fb90cd219ac3368af5245e569c6318c1116ae318453693f318993f063498bdd1176311a293c569231d017e02f85268e9330f46328af116ba199c3a44fb981d22384acf4fb78f8e51927d8c0ab05ce08227d5c3c1079a47127d4c1430cf239b4a064ef59dea16920b5c1d3114e1aec0e981d1128e229c00c801b02d53e9e9578f51079e3ada066d3c5019924c6498930520b610b48244fa5971602c454c48958b160b9c44a88b09f3b1af424e4f9794ba02cc5a14f93951602c45bc4843836e210a7c5c8b72abe336a31fc5a10c7d241e1d784ce8a93152496144718026253a1b6c36b06da0e8628694c0805700ac1d084708a93241c2a44f77849e031a7b4cf630d4d3d961f281a89ec700542e985d512513d6609982f09eab0d941b48464974f49845d380ee92fb26144be4f4d8b0a494a78bc1b7273125a64b48eae9e2b36b42324f0b8aea1d424adc3cd1e99026e04d895a9e073b5c21c8f76925b24b47c649d793ae3aca015d12300563c8a780c57525c93bd693b833a9dd7246c91b44a5894a2a6275dcebb1dd60f2c1e691449dd73f041e48fbc9dcb2f9c57482c916153b8e39b87ca9dc306bc51c4921836e06c451042bb85762482763d12303d63c8a04ec09d01853aee8929121079e3eda3a8c5310ea20712758cf33050e3b3a0fdc1fb01853abe149948b052d07ee05081fb0b1d3aae00783709d333a6405b80b514913a665b980b1150d3a561618af69d23041413147f1a8fa1fc2746ceb303d63efa744c5e30e02037ca5c45cf8b9e4f9273bcbeb17c635649a289ea9ceb4dec88f4e7197de0b345654e6d820e06a249bc93715b20b0c5624e61a47a39ec1234e5f8bc6392a702c3bf236d1f8e3f181e91c09392e06f824698fb0b0463e49dd8472345c12d820313ba0802722d2cd03324b2268bc2391a2d38c639685510cf536862c18743063a2ddc4bcd5b5116125de4bb89791b41389e08282669c3b4fdc267464180ee06cc99e463b8c8213dc31d4e0fa6fa052a705c24d1b0538160f38f7281af035c86e4dd7813e08f48d64dd1a3da17ba6e7cac300ee29423a0c0c711b90fde3a09083257a3a8c126896c860b0c141fb85449b8316742f743f78e1a0fda0a0c4b303a2360c0e981412a0936ee2b58f2e9b67173495a4db197ce2b641648ac28bdb17342f64da99e42086c7984da5820a09926d0cfb5043a445215dcbe705920aea6c8c60111b931de154944726d61cb42868cad0d761ba463b4d85a85e421a6c0c0f701f243f26b9c27321bd35be8bc8dc92121359e8229057084e417a487c90f2299358684881df23293536215918a99a74bb48b948df9c42334ca2448dd91ba087446f4d45a01635149a7900a829f053c5c54981a8ee26026a2d42528e5350608e811b156134de0ef90969a672bd42a689c695d716c45754d2b8e721cc467f4d219a423f540ba8f889a4305dc0b890469a1b292c0e24cd58dde1ba4322447d82b611f2669c507108d32fe39a950099630a040494cad8a064c72490c92114ed24e646c8466926f0b341608bd08fab1f5406548cd926e233421b893896c319bc34f4ae3879a3e7208cd11b02322d841de8fb892430b34571491f923e24841e383cd20810ece2c283b2892312443324c9d9572145478a449198be30ec7058c60820f12440834109a446041608481050351326e2b489ef1ab12bee2c283b885770aec57d4a159c721bd490847bb9ac21eec50a4c4f9602312408a8b6c988f14e432180150bb6271a4dec73f137924667ad86188b0b161448c4be1a422553a0a8c151036a3a625eecc972a9d2ece455893c973b0bfc2ee89c68ba300542e84b998b16161c48a4b89858e1992571c2c315c52dde33788ba915f140ca4745f58bea22ba5b0d11b1f6d2c9e2db89089497010452547bb9ac21eec21a91ea963b1cec484406787c251b40334b198e761bea589c38711dd2c3eaa6816e95eb0bfc3c14aeb8b6e271a551cff302e2417a54bd1f922121cb2544d19520c210e48f24a4b807200f47c44a4582de5534a3a4a1f8cc204cc91a4a1d88ba115c09e8f18943754bc50cc70107e9271e39d89c6942f4dec8c94a15a34610dc8cd4a1396f615a45be4a118a721bbc45d85bc941f33142b48cc2941b140ca9546d38a2a1b4a505c01325b928262b48a8e940f4dec1594a05940a0a041369020940b438c139903a9407259c627813515d12806815919489032cd45e38301176509c62538480801709c40054749835a1d224eac4bd13a92246298889087ff18741ff49ff8e7e52124cec73725e90e6616983988c4b18944ce49fd890614141dc80210a0e108a4fdc0150a3927de143948093e7137c947400d864a00324f8c32516c109ee25e827a93df) (q (ReplayFast.packedGroup 6 0x29e452182dd14cd1b1e3ea8a768d7f29d43ea8a430d7e29ca256c8df09591afe0d884f0883b1074ad346b194ee304c5ae8c6d18a61ac453946898e6e1a2234ed05f118a4782098c6e90dde191c09844a98dde246432b414f8e5612a40a74675a9f20fd2314c2a3054a0ba61748ed3035117962f282830c473e040ee90ae8bcb0a0c2e2c1eb03be3be22abd02b22a1153e0ef8ec88a43360c0e8941b00d20faa255c5cd1089121e2ed836884b31c7412c43ef820a22c2083ca8b19ae2c1c665958319b102fe38d84aa80bf02fc083848700be2f7434d801507de1bdc575405f890e02fc083869b00be2f741c98539002a16c46994487820e02fc32586930d3222ecaa741a7a622528a083c107017e14e40d386570caa16c402f824911e214841fc410788da02fc0d383850a72219c00a810705ad069e0d380bf00be5234239c0150dd2191c3778783114e0e8a1b4c3690ce907360ee9094834f02fc00a831b08ce523429c85b10dd2191c1fa85db09c904c64538782820f119c29c8757281a186ca2687830b62153c66a40e989e63d9205fc3f9049202fc0e68107002a03a457584d6820f073434e8695034e041c18c8461017e0ae4044849f002a088c2c883f509ae133c2db86ed116a4fdc2e283e90bb62c04314959f07f6121c2488749035211cc0988af31c5a2d7a0e6c1a7020e0b5a0d3c3f90492069a0b1c1cd02c5069e0d380bf09ae017c00a85b70b621bb4379891b0e5a14862f28392834f0b4c0d3441b85020a0c82641a7834e041c111838508ce1d5c19c940c834f041c05f82a91b06071c24f82230b22119c18d940d11760bb420d872d114e17140d38a770a422bcc6368c1514ea06d4275935710e91486239873518263334539441b8dda188c363410780be0c6418d8249059e1afc16a846d020e092402f89bb0725041e05f84d704920c64167831b05aa119c08380150b6e02fc37985b108ce17b4267805f044e0e141fa855708360a2422f804f033e14841d888fc8aaf1bcc37685b10b6e0e141fa8467099e106c2f686290aad106e2db841b089a155e3c185db0aad30e600a85b701961bea174c1a905d2369261bc6b92ac92e3e0b88ffa932307ac4c84b0184be22f4130810507d23d6a500c61f25a527bea6c918f0852468a4f0cf7d03d647ac8cd842d23a5267e144808893234f3c7a484291ea512b662f8b57097a31320a7c72b029e12b24aacb0100ee2a02176d3f722fa0bb246fc8df096a12e45aa48df96ba130c62942ed85de0bb43118db4919b15a42f748998ad24972254c4ad0952130c5cb47d58ad227ba042c9e101091eee44481d08f5b397c1fa41a785420754920959e817f017c18c831b017e0b3c0d382490d7d0ade15b83928d7f0e8c0e88625001e006c9ad41a7817e0b54167826904920c6c18c805f002a089c105846708da0dd408381a70d7e3bcc4cf84c1096a30dc6448aa51a1e1eb468841a786320c6c12480bf059e0b54233810708da0dd4134805f002a082c0d386bf8b6e1bec35ac7230fa9069e4668ee71de61b748159098820f360c0e989472836154c0cf81a1020e117a05fc0bf0492069c53b82b901121ad43dd856915e631b453a8b5f0e6e4e8235acfc118990d9e98781d0856f0d941fa41a7817e017c11182d7034e0adc16b846718861d5c44c833998ee45f20d3c0bf05ae017c0d382b791be0e8a0d3c249017e0b5c18d805f002a088c113846708da050c33c8c4306ea0adc0d385b70df6032c35c83671271069e46683391de63b9c36e8fa30796426205fc2490636017c00a82d3017e069c2db84a58b6225520d3c8af03a60e8a05fc22306320b4c2c88249034e12945c7831b00be005435f86b50b6e1bec39180cb02d602fa35ac8af03a63bcc77388b7140227545ae44a59876317c6088c6114da072439c8ccc834f0b4c11181a7171e30e20d3c2d304920c6c02f8223044e069c37d89ff0d6a098461c40bf817e3d541fa41a78cca22bc0e980892b3e12940d3432f98da29d45af899118ea0cbc62248df8542237a63bd3f72485310e1508c398112567a466ccff153a30d46828d030ad23a820d3c1a71de518960e989470c4a229a252d3f727bd069e252807725e2069a35fc2ef05da022435f8db511992e3e1bf889981122332248c4911132199257acee704da0a0c8868a0f83d63c7a19cc3391dcd281e05980ea940729ac62c8c55181e30e439880d32761280662c8b550602310a4e4ccc5141e330c5438cbf19790ce614190ab0382070c84c83390fc21d9c7d1855b20ee077c86a499fa6f6424c84c90871f36061c36e81770f36259e3e78310925b077c80348df91be0a0c136910691bf45b413a90e080bf017c339c375010d17b6390872709c9017e043805f059e0e441c3887700de005411182270416164415c831b04920b4c992864d07ea17b4a1d85390caa195c4338c770b62335433982b707c604c44e48fb712cd17b61fa82d30c9a282c167932500de0ae42f68a771406237cad3894f288e0f8c4968d6091bf28042b48c608bdb0b4cacf899f054a19942f688df07c62bec9fb877491bf37148ad45ed984633046618a0f0bd9017e02f80868cd3397c3af870082c70fd40b1870080bf4b7c124943106360e1c1c88015044e082c334826905aa282c32683f507ae017c29c948d0c8e1bd437485db0d92) (ReplayFast.packedGroup 6 0xaec0a7913a895b17fc2da85f912a112a61f781030a7200542548bdd0b621c5c94944a98b5e23a21f7c103002a0fbc124824f17c216c4966819b0a72195c2d484a908ce186c94843ef8206005434b869107de2f74374872d0dee0fd21f7c5b50bf21864a5941038c020054081874307de16c459343ef82061a8c12482270b22022425684d704be0fbc1c885f491e701dc0a648efa492485c0948e2091435234aa786970d2222ea379c04d279512b6044825f0959035e06b825e85a316c43798b2685630ac41684895a7ba097a38ed2450e3904c60dc813080cf0e1c03347f1843a2282005c21500151f5639c9340848701a412143698bbe0da22c6c58d1f61161e11380c6848b161c12247d18376244a3d3c739272d1e3e38d89488f0713743c7475d86461e9a168c66f05a11b1e0cc88a48d7f0c544f946b1802a26ba0a8c73702a11a76174817702ea3e1a31cc303060e30022faca67133117b60588b5c8a470c247e543ef96ba2d7c2f68b4a85d3409c88881731f69058e92f8466820b0414a7b816305d24b7c3f18393059e1d7c1d142e982060fd41c2863907ea0f8c2c08391020604142df8a0d0e7e222492484671c421ae44de86fb08a619e407481d70632420a157c9e1132227ba0fec0b314b504160b185f50206041416785bf0e7e48f429d85230b060a5415782690d92139c1ba82510632345c11e823b112a0fbc17486fb05b207f41728b1315724a2402a95a7005a3584a32833d0fc21f444d0830c8cf70fd431cc70104a10abe0b18295020617d450684e70b7e0e141fa81050b060b3c39f8251063208f438088950c721bec33d845301d104161fa8163052a040c2fa82cf141a139c12883190cd2037c0828847055d18e644a872c8beb0a5c0b145ed8b9a138c95a41638112058a197c93103d64e1a174c39307ea0f9c1b18e3082c7164408185bf09ce17b42fa80c704a2058c16b82bb0922268c233838b0b7e4b340cc8a0d1cfe48fc225844d07ea4b4438085e3258e26f41574163820616fc39f82510b22139c2f685f514ee031c31c831905d2058c233820d247a08ec29d892312ba569c4e48b5718be3a6425e832e82c719e43ab88bb047216f429d81628c73040c12885910bea29dc06385bf259a066c0ce86391222083411c89a08c73119c33c925f1b5a08e41208339116a19d494881a68beb29dc6d885f48bdb567c12f83f505ae0a8c152873f0bd9058e00a820d07ea0e441c28e5f009e0a9c0b145f595862f0464d8bc285d30a8c15282e907e917b6128831905d3178c06f82e889c706d449044d381622eda220c0b5148509161228be8865f199462f8a6d0e6e481216ec42d26c90abea518e210bc60abc72542b589c62662157c01903ad097e13f89df11e5041e38d85ec82070ad411181070a76040c36985b924d6097c477831b02c22464acf82490b221ac415c8a7704160b7419786c7107d097e083853b020649acaab88af04920e343ae93232105040e083853b056a09242c8873f0b62110496681ab033600541c585f50fe229dc3588103059a0aba083c10704be22bc02f82b504924904992897084cb20fc2b492c0820f097c369805f056a089c111824906ea18e4313806f14161934132955b27ee098c26984b30d3a041c47e42658da60994acf84d70d3918e636988af0b2218e4aad93f7070a0e44841893903a518e631c86b10d7e06dc16e4639a1ba09941c8801b12e1097e02f82b5044609242c8873f0b6216dc96681ab0332066c964863904be1afc86e9243070a0e44841940728f51afe53b86b10e6e13c41578be702061afc3ea8385224e384c61f42af95e636cc56e425f802a17d43138a0b04be0abc71e877484bf0aec12f87828beb05042fa4783ab3e040a31cc089056b0ad402f838b056a110436982cf115e0c6c02f853b0b7249ac477891b05290ad614b92df056a0a5c12488af210622240ea44e39d8e0f2c74641079c4218e42718119020d19de96f8627937e0e4a15ac5b7052e4cb4966819b0446391414b82930492189c39086b912d20ad49398d8312720e4a313d2cd033606641118e450b6e1cfc12480150c4e1e0c7578677114e0ad2313c6fb052618847ad850f0c4e00541f18f9d099d299e0f392f08d3b082c256869d16ae317c6308a6d2af23132476c5e307e909fe13e827904fe40fa471c1a100491bb61c5805e8beb17d435a8d7d09c9110602f838b14ce1bb42d888ef00be14ec2c882b9049223b4471810394ee1ac439b86bf107e20d43ea881b0206319c5798de50882279e03b938291db279c43b88ed10d9238e6e288e294cf1bb416b4957808e05b449ecf6b03be3bba376c8ef0dda1cfc61c850f13fe0b3c02f853b12ae0a52376c05f0716017c29d920f0dda0b3c39f805f001e011c49e83a28f6f43448e891bd0f6e441a4ddc9f10a6a10c46c091a91ece3fac4dd91ae93e341840f58ed69377015c4f849199232098248dd5570446246a4abd46f04cd246e2bf83810eba06840d282f31176512c4ab41618afe48cc0b08919854a22ea47ed1670506478246fc8df29f5238e471903891df53dc02f48df894612f45ad475d8eba0fe2290c75f0e021482422c381071621da121c24303a11d761c088ee889f113c2268e6c8e9340d414391548e5719840998dae8d3b1a74159471d802a52743ae42dd94e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aaa123c2470e010adea7f82b7208e0f0c820494989be1374664482990520cfa49fc3191d2124ce29d893301fa22d20fec1fd17c9083610687ac9267237c30085390d460412314c6291d212176283850310b924c639984bb262d1eb63d6876091ab1bd446a4137864e04da40bc38707f11d863b08aa68d0b15a43424761902e2d145a18761169224c459d42f18e662524178481794822d0c3b08b490e6606d427888370ede01dc126893e8f1720dc0c893548ec329045a1893300ee254c5a3878b16720fe43b08b370266205c160877d1bee1ef4382829f0392093459947618e7e0b4c33788ab11be1a9c38c8465128a19246d68761224d1e2e4a98b47148201dc5a181b50f162d1439c94e3106a20dc3bf876f277a06449c1814d058234fc4a28b368f17254c5a38a4100ee2d0c59f81b50f1611845a089590efe20d44ab84ea92b304d45a181b5029a4d9c69f82b90d611e2e4a98b4716862cfc7d68ea3166a34fc59b82c70f16255e25a8b3a92a70b3452080771686254639b894fa7f625260c893ea8967118416984b2927f47fc5994933954e24cc5a149398e724d2c4f54933967e24e44998b44927329040da873929c620dc3b78077272e498459985e3167924ce5a181b50bae290459e80d500ee03bc3b78837045e2cea498ca4109761ccc0db932b106e216c2cd87890e1a1b8431588cd168e232c5538b3700ee0b046fb49238e1a566a490c7370e66302a48dc5812ab90d4e1a98b9e92332fbc5f68e77159507e62ba81f891472b3456288a31581244e7ed86db1f85036601d80d9182d2446163940891fb2b8c85248d9a3de2364729919691bf021c3f148d987960f247fb48938e5a0a9445e406180c2038202fc05f112614e446c86ef0dd222d407e93b7241e1cb400788ff0c0209441fa80df1cc1236602f9330916b18041fc405f9126017c0819544915b1c041f581a1033a06946f788ac915f0e2c07e489786d21af2449c60107f20b5408248678552074a02fc60100bd05e60d780b302f11f462368ea708cd06065e5818103922e923dbc1eb055d162e2c582048f5b1eb4a078aa28f5b40e47e4817322cd1c2e1e191808beb0a8c2fa81a88ddb05c47ec46878e161a1a2efc6a3252619622e1c0a703510abe4e682ae87731a5c34888bb0b8622842ef86e905e90bae0f481e71e9d02a605483b91da50b4637a82d0814f029c769858b05d51b2e808909d085e425234fc8d924bd19de1c593808ce3391c6928bc68c4f1bc43758ed28bff4484096902e895b02a41db4493895a26621dcc493077117e628188968beb029c17289331b49178650285568b6b0a0481545af9b3a4a5a288c3c912b114060ed90948917122c4e244c19f560f1c8c24401896e0a0c2004247a55a091c72f9214896f25cc69744a989523f5c80083c91ff512a625491a1079647a2254c3cf079a466a252c9811a2e25ba248c5e90d9511ce0d68ee088c753cc2718b7885ff41b41e68f8e856f0f241df9050855f3d447a383c71d6d099e43b867084b3197c49f418195962fbc5e58deb17d503f607e818104ce040c34d82ff0dd21a4c34c8539002a22ec48a8b9d0dc609420c0c10304ce03f434986990a720b540c0895281fb099c25280fd08c619ac39d8b61112611cc33682ff0d92040c33e82b906ea0964037864d14164c94944922f1f722574ad382b7189a30ec5368133016a3e8c7cd80eb2026383a12cc0fd04ce1294231866b0e762d8444983a281fb099c252810308e6180423083910d2a1cec15c82d304a20c6425489ff1632096435c9565117a0944157849115ea567c11f80fd0256003c50681d6895323b445a44a58c02121e08185be88e70b5413343ef97d62f8c52b8ee317dd0ade6a28bba84cf0adc25481030c02094413382d70a720fd491e8a110552397a133c267056e12a408186010a720944167864707de224c3e887ac87df040c50642b782061804a5684a884cf040c3008251020a0e140818015141a139c50d4227888a05345ba81171979073e215911c82c3136c26f84e119d5005e00b87170bc1053e46f8b5c8277073c09d41318262317c63884c118a504c60988c4d096e3162098c4b50976318a094c1eb2075040e0818131049e0c6c02f8161044e14ec124920f291a003c02385b108e6523437a8867002a195c2d4850f0c360754779814f0252067c6b5422785aa1a4c5ee88bb188e0fd20b0c103049e017c29d831b0262005408284a5049e0414081831b02621a7c33686d304460b5402f853b24d616e40b0891905a6092445781d32892089c105859129ee483c009894f2b3e0e0450182670cca31846318c1114da06cc288807712ad099e023959f13761edc8b641318206093c376410387de14e40818223002a16bc15b94f7241e0a44009861d0a0216c40988e45259a3bac13342b78c0216bc1f78103044652342d881310a72523432380150a3a1bbc2438467056e282c1fa85db1c8a335445892df0521121e00a851d090e0fd22d7c601020616bc1f782490522192caa7857f0a7249ac6d088a10026282c90786268b5f040c1f7864b240e09244508676895b079c0f48f7887df0fbc254c60102090fbe111810305260a5c080878d0e321d0c46589790639040e1f781030a72005425484ad142a2f842d892cd0492066432b85a90a1e186c30e813f0252) (ReplayFast.packedGroup 6 0xa0401e87cc923b14bc1df9493109104a60948ed1295640e2476c211294d15de2bb879691d310cc4ef41fd9d3207f43b044ab862e12aa04ec04b01391d2e2ec88ec8d131bd4450408d811a1d2a313c6610d1111461c28465070a0fc41f389eb0896114447d862709ad227637586f1114d222e29c88e90dc60bd23dac7b5207a3e440bb906891032aac03b8a42864f0c9c07c812290e729fc03d807d145d00de1e3803690a72c3c9634847878e4a1201bc21f0ae6023c9508853006d1ed63da817502e23ff23dacfcf02e645c23d7c7af02ea05cc7e647af971e45ba3bdc1711ffa1b6c7ff4703892a569a343c73927d9182698d87110ef5168e159891d086a47822a5ca091519084e81a8213202d150e2c08eac8a834934033451b86462272260c2a7128d062e0c5883324e24aca21fc3070ec110566ec87ae873f21cc6df439b976e0c1c5f84357843240021a5d54512550ca623389d2853304cc0e480d300ee039c3b687690f7e4a0414f8711046d076639a851a839b1c0c343415f90aa22020aec2a107fd05264fe920f0022004c64e41218a622044405879f10c60d5c0e2408b811601fc16f8fdd0b224ffc76180571fea0e2caa28e3524260d0c8018fef0022004c282850713fa0a1c1db922f1ff60f5c21f8149100e048426841498f2e1e6c915885506c213ec4414121841623444ba407f89820f1c016807f04363f3203fc4c1077e0f1c0168fd700fe022e7c792eb1fe901fe7fa838b28b64ffcaa292131c6a0fc428185071d86400c00780131fde0f5c9178807087e112c3cb8fdd0e0248ac02b83610a9607547cf402d80fe00b429884c1077e0d2c0249049011605240e2879924ea1e6c42a87970f6a48ac09091a300863d3c007857322a2338ca87918f0bce46541fc83f506ea0e141eb917b0e02015c6e4835b06ba425421f854108420764879829902b9048609084c1077e0d2c03f80492092010c7a7857303ce0774891909522a20a2c19490f3266e4312090c34b09820efc090814984364542090c4c1077e0d2c03f8049209215cc09090f30186431404c815f22a1048603f802d0a6213041df834b00260124824808b038a1e5c91380431e9e187459082d9256e43140909123029208845614121869613041df807f0026010c7a781210399030e11080c680ff13041df834b00fe09a4044904901170a048a8407f89820efc1a580c30116491403f40c38422222c862408b8a6213041df834b1e9e00cc0e2879924ea1e5c91685430186022c2b984d7099e1b2423785a3075a179c4e843578b424d921a5c67700960d2c5209060869719dc20a944f23ca012c2608325007a201c3cb922b06ae4734907938127fe0d2c282837507023dcc8d58057073e1d1c04c839b219a372407f90a2873f3dcc07980f7245e108c0ee910510ee428c07f884686af130431f8431073e0d5a20ac21b22d10d5e30480f9050e00f4192880713561e5c2a0880b0e8e1054028843f06ae46ac1c083708a8713041e383bf0786466c7fd867723b913062a18fe50b22130457592eb23712bae82985431fca1644260821d15d646cc9ff8f6123720e2ca2d954507e2484c2328503238e0f5c007843f0896201c8d387010f2e015c91583610a96075484d4aeb9c6a0e2c8dc48e18de2135a454c5fb07f1150e4709185079246fc5339053018e527492291b915c63d8457591c709ae1bc4375915f0502150c1ba83f111520fe22a1c20b205610bc8d981dd0c3648bc84d844b114e150c0ea4aeb91c246148dc80c70416299c829915f19621e6c42a828108721b6c462863b06ea518a571c39128cd2a9e7658aa389ae1bc437594d50e59299e0248a41a93a049a470c677237118fe143852d0c1210c420b881110161e7c431863f100d1e3e393878e8c2314bc308424781be091a363c1a10d8d0f6e39388e080d301a41ed40dd81ba5382239c1b108e527ce2c189f28f4f06dc3d341fb83f6031a50dc52f1de9257e29e895e8f071ccc3c14a1588da237a508c78b27f51a7649994b685d31a741748fbd02e240ba507c2230a7248f2501c103116927fe37480168ee703bc3b985f293e7088c98c49ef9f16021228ad45d09061454a4e842293bf277c83249eb870a37a24efd4ab13be3b7a4f0c04328a1277e0f5906e8e97015c3a594389153175c4544897912e13924e6c26708412726a1a9314938f07a44c546ed8dda412a314c1df138d18863108628938f271c10e821b1f31271e84682191f41271687789c6937f160439249bb9642097a433c7210e36229c43348e18e360a9447049af8e862d824d1c1031205242e4378dcc8f47192c2e0c73b139d15f695e90ef17650ca6110832887574a2c3cb922d0ae6023c1d587a326c50f7637a83dd0b8252442be890b29050ca611c80ff13ba345c1948e87192e250c9e348038472088440149a19eae079c895490b8a72242c17a447188e2483a485c57f1215266616c947484ef10e413b499182e21d824bcc2cf25b10896021822492e701949334971870a01b24b4d25516091d8e8868a0f2956441a05ec48302dd024604687a50ec649d496280bd060202424aecbb1176a2f1c5e08a511eb22b0a2d4c72d05ea4f1c2d449599b5a360c893495787c20e4a33ac67507f11d2670291de8a871c042a1441d9bf6107220dc41b0e91254e1a192130a06)) (q (ReplayFast.packedGroup 6 0xc7c29684e125d605b45af8da3043a1de490687971cd648ac5dac2df071e395474d94d31a852d7e29692eb09c2516c0a49213071e141c009922f089608745da852d09c208743bc920d0f2e39bc72493591a6905b6011831f0b5614b497584e109be2d7c218821d0ef2484c1c78e81241a1e5c0b68e6324560b7c5d4d4391c992d7e71a8d9a8db316ac0118433085210dc5af86d91c664bac6cd4b5f886654c4a628e368db30c7c1e785ab0db214b42708b5f17524bac6c982df17392ed69068d969753137c26d8e2b0896332a5afcba91b1e38fc26f81df1b722d7ca1c8bb1a93234b25afc0390fda1e7c5af4ba9a5d60e3c6d381eb1a392e766cb86bd843a483218fc001063e390c7498001071e3a940f58d4a863f0004749802300020c7c72e86bd28aa3a125c7c44b07c2058235ec001063e39742d58533085a1af44f58e72863f0004752803b0b5614cc011800109ba136c1bb8b3d092e4cec2198e731d0a3a7c2418ca88047000418f8b8f1c86008c7524b8f80020e2c749431f863e0e2c1c68b6096eb0f3ca8e4b619d1e07ac69e47499c92052472a431f86ea2d8471f803b063e1d2472c87d724561c2c6a383911d1d2d8601181eb1a5a0e4471b4b5f909a3832011c31f00460dd42d58533092e00ec0008b5f1ce6397459e84331d3e120c2674b5f8a66125c01d83cd0e921f5c3ee922b1056517c72484e72a463952273c4dd09b6120c668447989b6330218fc02306ea16ac2998497070a0c7c00085ab09c21374a998e931cce120c1e683e119650c7e2d58533092e00ec00084e109ba0c7c3ee8e931cce20ac1e6951d07c23a2c2418cb280470dd42d5803b2676000474287490fae48ac0118e4d070a39e2011c37528be3a02000c5ab0b0e280c45a837516c22d7c2998023000200ec24b8a652676398c2c085bd1d0224cc1c881eb1a7100061ba84e109be35c4216933b2a42000401a880d1a321f941c3835b1ad1008e2c388b516c2008c07e8d5f1aea0e446bd81ed1a31008e2d58a03116a2d845af84e714ca16fc36484790b0216f4499839101fa008c2418e9b1a8607b47034a6589c2136c53283ed196a02d454944e78c0216ac5b08b5f0a6622d41ba849700763854273831f0fc21e7c0c344e7940616ac45a8b6116be139c21c8d971cce4b4c230810496c322d41c5853b116a280c5b085431ccd2d861c083751ca214ec1a484e109be2d84a2f835b00ae351a5b0c7e70fea15ec6ed86010d392d7e71b88b5169f0e44500ce3f03d634b230fc61f14024b8c22684850e592d2671f837b1a592d1e0bb8e0c968b17dc73d4b4389be136c99d9529194d11e626e84db08f20f2c219943e9683548440888978f3e061c706416d82da34e235ec3c12a2e495c657454186ee0df472a85411a851446272889709121af424285550a212cfe1c2844b06d92cf61bb831f16774364a2f4b3983d6348a59bc1e903ce351a570c4330872368a456c37728bd16ae45685ab1a9d299627084db07da040c5fa40238e2a13740c481950e12136c6688c051542008c684461188d2482c308494580761d22456d4ab1d2d1d2629794c68e17138426f805706f20d6a353c3bf2a3116ae0f58ea88a23503445644158a221c2c8cb43358e92464a196c07915ea4df40a642f7882a21d2168c2d1059a3a52168cc7d161502fe168864b017e0cd215ecf5d1ede3db476a8ebd006e3cea08fc03d023e07120edc1db0a01095612a8ae1057a0bdc5c482c11822251460d42f784aa30d457082bd169e2e241608c111836096c60f8c2f065a094c1cc4255985e299457081b3057a16ac610807905e230d40a984eb29c6127c618808704aa3cac127860105aa2ea4a208c111e7a0bdc60f42558b560af46108c2f14ca2b8403c82f1186a054ca718c311aaa1c140d9846529aa2cdc60d813309de1df43c087bd0ede0a749308c290bae1a9c60f94e504aa304259bc2d31b5a360c2fd89c7937a1a7a0a9c079036620d441b877f0ede054c0c88af48b5730bc15e8a6515c206cc2d584611856271c275919d1069271e5a784bd184516ae6118b4f185e2b8415e8a65097a02cc2d58c111f5a30d439992048b5729946178ae10b5601dc50345ab95c2299425e81b30ed61dbc93888371baa4a945d4824f18610af653282bd036e30ba15ec5ab057a30cc532824f185e2ea439b83ed0c02308c61480b527721dbc41b932b093e128c25d8c2d0c7a30d24c5d1f5072516ae6188c3315c20b346178a6529c620dc42d883510de30cc2b481d90e22258a15ecc21186630bc53282bd069a142c60d856d00f606dc39b8ae108da0b342d58877185523ae34f846490471cb435c83b286ab31841aa8d008a3b1674411413d8cda178c93d83630e0204f445c95548a27229c475851d0bba163a174c97705d21d82107c20f109114260ac82e08a03262c4e3850083b7076c28483cd0a25076e0ed81e91f3e0f348564b35a1e6077c83c4b338e6227b2593c241288d2c661c6838b0fc52c4e087829491d310d44744b0f84fa4122580c2f902512bd60d9938884c3098491186bb00361cb42ee88ea8277154c09d4aeb8c9a203a53fc1ad1bbd28260da81ad16f127f608a812893a3191c327851c91b702244d588db0caa277a4d5c9ab1606350457449ab822a045c62644d9879213621b6c3e106d925d621c8eda8f9b) (ReplayFast.packedGroup 6 0x15c05e8d651c8638ec21b8d8f024a1e5ca924125a45a072c71783c32a3102f602b8067004600042d58433085a54cc74f8e7d017a1e5c915922d0e161a9c2148e54817b4a8c70f405780ce008c00085ab00ae00d418f8125017a0bb40e58e73077a09da05ec02300ae019c01a831f024a012400085ab1d3e02f473580c50416387c95182830f2e40ac916880b06f2105a13bc5ab0a660cfc3ee882b0002137426d82ed09921b7471441258046015c03380350b56049416d8277245a202c20bc4172a420c7c00085ab09c2137421c82ed1d263a1459f844b1ce60ef42bd83a51292378c2b89361044211ea21cc0011d3e3a2c73e80bd08532cfc73542db8046015c0338035063e16ac3cb82da882f00042d58e5505da3972092c0010b56368c1768daa80af008c00580010b5635947218e3b082e38bc02b87970396031c0928d8e80af002c6b285ab0002390c0118e3b082e38bc0e580c71b1e015c105842910d1015e2d5922b0002390c0118e3b082e38bc03384e109b6363c02b8e2b01430f84673405789c2137c02b836109f60a1c44140678046002c00085ab00ce35947218e3b1a5a028420b871d1c5d10a63cf8806882f0f0c41340a180ce34b40118e3b0b5610dc2148d8f2a7e38ca033c0230b56019c219842d15c2350ca9f8e7c80cf105c011800108723a7c6a180671b46010405e81cb1cd5019e00080231d3e16ac01f80bd1cd602840338e55167a3a6a21cc0010b5610e401f82ed1a9652ac74944398872010400085ab05da2cf46d58d4b1d26522472e4439800216ac752804105d9105e2d58023001635e42198041063d0bb629982ec84ef0de438590d904ed0c7e2d58533001600046bf8d7905db0f24414951c8243350c1e48d4a804704840118a671b1e16ac26e82ed0f2e48b440584171c661454717857b0186374a176c0230b560b6e40381878416031a092c20b100d04860118a67024a008c18f82db092e27ac0908d1d06f2364a090c2ed000216ac26e84390242061c1bc8d4b0c3e34e20c3c9eb000216ac26e8e5d030e105c405886319c6384224bc023024a0b6c176831f0b56137424b84e71a6a365c1bc84391c9214b4731861f8c7e546a296c4df09b6112c67944e785da137c26d83bf0d4e02f4a8d8ccb0fe610e43f28d1d1b361c2ca9d449785b60c7c000840d9a960df475242db85b60c7e57180010b56137c26d82ed26760c7c0c3838513d632646538b4308960efc742431f8b560bb499d831f081a14546cd440d887209dc09084970fad0c7e2d582ed0a6600042068439063d125e915870b1a71103668e8dab1b2e1c2c1df8002863f00042d584db167a33040168ea4830f00042d58d931c9a397421c8121017a3922092c0230b56049469e8035063e367c0c3840d267609dc73c87d7090648ac943870b07c23942206c37506f237a4728431f9a7a00d418f837d1d1d0c7e2d5933b26f239e2176c035007e3472092c023024a0b6e1ba9466830f00042d58e931b3e399c01f84390179049601185ab024a10b421c8e7926f2367a092c0011d26008c2d581251b3e00fc99d80bd1cf205b628a8e66824b010c063949d024a082c134902a8047002c0118d648243137426d848319ed02f635392571b6d008e00580011afe04846b880bd1ada15cc1df86a7245a212c01141218082002c0008d7f0b5610b4a8d952102420a0c6b140bd8016358c26e84db090602f42068d5b05da357416d8c928047002c0008d7f0b564a0c6b1400b82da002c18f83cd08f1002e273800b092e05b418f80230b5614b4a62861f1b462dd4416879f030e04a230fc5ab063e125c005802309ce14b430f828716be3a2a30fc16d063e136c1e78cc08a5b138424f94c50292365c1a193c924261de473785071a6a004c3cb922f2456534c3a4844b0c3d139e005849702da0c7c01185ab09ce398ca9088110f3e53143bc8d9689cf002c0b6831f004616ac16f84e709be4f2471a8e81175234e2273c7ed0fd21e7c90c95210ef253146cd400b892e38bc0b6831f0b56139c1e78e3b0a5a38cc241800b22fa379a005c5ab063e05b424b8e2f09ce14b471983cf1c7602f46e9800b1c1914b601c952102420a0c70644e789ce2d0471944e789ce38eca8e88971059125e0b6831f078e11e20b6c0230b561b640b684972a66550ca628e3a892f05b418f80230b56125c296861f89c238dca6281491b3e399c2bb87788a5b187c1e683310a5a138426e84db19a25504733946b2419187e10f8e1a892f125c71b803b1cf20f34a8d44979c6a39e20b6c5ab063e14b4011800109c205b45e184970c3e1af41f883e3154d1af635e8e2e8c3f008c5e184970b560c7c29684e100760f34a8d8439171e2ed45ee84e70c3e2e725eec3cd1c9a136c64c83771d012ed627089eb0896398c906821f1c2d2e3e26f84db19952a9627084df1b0d187e2d58439063e0f340118bc3092e0fc4232844b09ce000430f83eb1d06136c66d461f88da06240c9819509b60fa430f873b19562cb41968aa4892f05b436c85ab063e14b471d803b079a546c73e84972956350a24bc3cd176a00ec24b833b1cd61f5c5c7922b0e1639525e1c6d90b560c7c36d946b1c3d2ed61be8e9a8c6f0f1c1e68e2e82db1b6418f85ab02da1b2431b84d716bf13849458797245648b42348bb51cd505b601186d90b56))) (q (q (ReplayFast.packedGroup 6 0x1b8c8fc926b002223ba07dc0010b02069c04680fb02c20fb4081891a834f14e437785fd0b7105860118001011a03ec1f181610b0214e417686e9002a13920b0c4df09b60d4465340fb8b0214e40d38ef0811b023400080230012137426f84db01f605846658d0706a20f341d78ca707da0d3a0b0c0fb011a0f841f1831f000252ec0878023001218ac0c4870909b62874aaa871b11aa3a4c1e68b0718f63c1c66c40fb811a0f8c18f810f004600240b080fb04ee160416d833305350586000862b09ba062438484db19a22c1c63d84891e0e0bd466c40fb800202341f094bb037a008c00483cd1cba3a146f9833f101a1f943858aa51a9649cc6e5408d800252ec0de8009004600ec19084e109be136c2d3816106da0fc465a83cd06f609dc1c88e5d1d0a37cc6f18ea51a9603ec046437b80022874aaa861729063a4a1b6c00108a2008c00484e109b60fc465a83cd1d261bd42c08a652a9d05ee180817a863f0004a5d831f02c2116c4f5940c86a3137c26d8ccb066633ca1a7ce391d250c7e00094bb07c2503400484df09b60d3a0dec0090002137c26d912f051a025c0de94bb2452004418f83e1281a0d3e6658a9f01662e5218fc48b076e169c36141bd800244bc04b81bd09ba137c1a78351284e0dec18f8ca486a30db4000434f800244bc04b886100220a341a7861d25a60ef41e189cd06a20e9427084db19690f0e38984e10312064c38484db08c233bc5889537059631721dec001225e187404b828d069e4b4c0a1867902020f8caa488b90e7e19521d2c02300120f341e58e9e869f137426f84db284e0dec1f083a4837b06f400080230662025c146861d225e21840078011008a0d3c33783bd0cb21aec39d89430b0a0f8c1db43bd800214e4206434f86ea0a349fa85f90a72439c48641bd86ea00040118331037a00241e6834e874b5034683437b89c2137426d8cec869f000404b912f069e0db630e8101225e4b4c33c814307e20f8c1f088b908ba1a5c236434f89c21374a13894919660c7e1f0940c837b0dd4146912f297648a402281bd08a2116c1b641bd86ea50342328d76828f399c0a38e92817702cc55040238176008c00083752a8902ee71f81bd1c76008c004871503120654384834f1c860f3c70681770dbe087c18f882d10561d9c42780bb275213d21a7c1bd1c76008c1ba8009000214e41a78d2d005e0dec7158de91c5e0f14a8b87fb0fee18043b3882b074a50ac6e9855b1c190e9626e84db0d922d1c265434f8ce6008a0dec001037a390c29c86f5074a1b4c71c926b0afe0d3c71b43a5837a1804721434f8dea0bd432841bd80460d3c0118009037a38bc31b8146837b0dd400083e31c6e11b417a86eb1351051e2708469245a212c3fd87670e2a06240ca87090a62087447293a92509008e0118147169e06f21b0c6f5090d06f60118e36828f008c71b8e3f08da000434d81e91bf1008e0de83610716367c1c5838100120e94728800900461fb43cf8e8f028e386a1d2c381000214f41a48d471a62517c3f6879f1a52051e10c8281028d0df66cf81711c350d86aa28000863f137426d81770dbe132a0dec1bd063e38fc0ef92731b710c7e0de8a0084ef000429c858114ca040c2de41bda40e0002005d45f0046351a004c0010016354c00492071ac904963648654801335ec00081bd1aea00246bf83c91af211446b482771a321c2c3f492190016354c0928d71063e119ca06912f1aba0cfe30a80fb08310c7e000869b03da357a14dc00109ba136c654846d09120bd213bc001037a35d40048d7f079235e41df8d6d07220fc41f18aa2837b35d40de94ab1a3106f66ba8d7b001235fc20781e50fae355c915922d0e161a9c6b489711ad900260058d53000214e400481bd0dea1ba43778d79084e35c49d6844d0e5a280c5a241bd800218044504009800214e40058d5309c2136c00493ad0c3611340de86e90dde1cb400a85db19cd06f60058d5300024eb42258d6909b651346bd846106ee3282004c0010a72002c6a984e109ba137c6b8827711a61f5c915922d10161044a5a841309fa13ec3028d5d00120e940de828d27ea025c1b08d6d2a5e196434b86bb0aa235a213bc0010a72002c6a984df04ee35b42c082db05da1ba437781a7002a0f8c32284e511e21cb42d48c7f225e54bc2a9828f1aba355c14d8d5e85db000429c860128910b6e000853909c2137c26d86890dea17dc2fe89f5099a339c2888cf284ef00041de8d7900af1bd426b400b9af635d40058d7900ae35a413b8d65086a02f213bc00101430e2caa240579aea002c6bc8001070a015c21584351ae2359430d844b26664e3a02bc0a11a3235d41c2800b1af2000402b95451ac9015e1be8056814335d40058d790002137ca298d65086a028444687d7101654546b8844b1979028600094531aca138426d83bd014235b202bc4e1192a327c1de83e11ad9002e00080570016359202bc057085e35c46ba8d7b024b000430d84511ad20ddca2f87e70fea019c6bf86a71ada3c64241947f0042133422686f115f5019e30d86f51142520c4e185f705e9015e0338d6500ae35a46bd80bd86ee017659d805c80af35d42288000801755141c58d748003002c000805700cf4ffc6bd81eb1a31015e000867700024ffc5b0402389c2137ca894001801600042d5802300ce) (ReplayFast.packedGroup 6 0x1fd401680030af63a4c1128dda805b00240b68e8a8047002c0118e368017002ca55802d06ee0de46a3402d80462d22001c4e109be14bc1df86a7000648b41ad87d71b11002e002800b005a52ac69c402d800a002c0f58e808017008c00580571401002ea55802d04d200c4004800b0fda1e7c71280930436161c752402d806200b4000861b0cae1a6c033cb371c1100c601680010c3652ac01886570d362cdc59c4031800207ac018828f03d2348a018c8ad0fce1fd400080091a3a02f421a8d430a2a019c69a86a71a9500b600484e109be00b4018800b06b60e440289266806348ac3eb8b14805b00b44569221006100b6000853900123a9401683c90a2a3a6a018c0010a7222b43f6879f011a02ec0188e72817700242bd8de314ce027c7148dab1962082c0f592891a95023645687ed0f3e00241df803114ce38546cb805d843632c2018c0010a7214140048d1f0a2a494c24682f5006207ac0904031872211b2011c0010a7a47d4004400580120004a278005004601746c7402380460014a8a880d0fca2a946dc800909c238fca6986cd1a59008e0028e370012017401180f9085638ec706828115c6023469687ed0fd200c43cf9219083213dc0e280011c1a0054105821b07ba390a046c00909be2b8c0468d2c80bb001471b805d067e20343f28aa51b722ec426f808da87238fa02ec10f1bce0404004800100460124095828d240e379a011c0090002513c6c7400580120014217802314ce367a011c005085e008c0f5800914ce369a011c02300af2b8c00440238012299c68e4005800a1f5c915880b115a545402b400589ba137c01195150826104400280f309ee0cf41bb83791a8e369c0048043024d008e40687e5004622b402bce8f115a2a9402b8da72932371a02bc70b1a8e0ddc0054023901a1f9438580bd1d1e351c05e880d0fca2a94004839112e6371a004c4dd09b6008c5cb800901763342011c1470012000438984e10312064c38484df09b6017407d89db199632d401183ed1f262a2c66b8beb00ae186c241848508f2135c470808d08c211345838cd90e5a0b2c2ed913918a5023626d84df1996138465a83630e02309458384db09c232d426f8ccb28e24f8463d405789be136c66584e1196a0d8c000862b0e12503463d8b07011a555402b408d89b6137c66584e1196a0d8c583940d18f60004315870908c2015e660930119b1008e00081470046114402e805706fa0022011c16101f6051c0008173090a135c47086f51152136c64c84e109be332c01180090e5a0fe47c9844d0bce02343088e6682e7058427084db01f632d426f8ccb1c9e238c1f5416189b603ec64c84e1196a137c66581470012000438a8709090612241f183e1281a31ec0b08cd902e6335c2b392e710b2242c583417389b63e4c1278bea82c30bd4aaa408d811a008a07dc05d0046002426d80b301f606541f68a8306662a6207dc00900ba02cc01183cd028e015c198800109b60fe41b080fb1b56120caa58a9880bb002401184db16f20f342708b8509be2e540a38057066200040b083f901f60dd41b08363090636ac72e954b00ba3a920b0c02309b613845c283ed02e5051e011800909b6051c0ca83ed034e05ec5bc816116dd069e004819507da008c26d8a8b150605861e581610a823a6a0bdc17b0012015c011833109b602cc6c58cc0832b138426d8b85196a02cc549414789b6051c10581951982136c5bc817b00ae008c1988d8a832b00040b0891b074905ce5b783331715051e0b9800909b60fe40c78103074a051c5bc418f9f2e2faa0b9c0090046136c1e68b7902f6063c0b98e1e831f015c094417b80ae00240b881771b45051e02b80091b5605cc74f408d9cba0ddc752405780460024000808d028e0f041e6816100ae39ca0a3c001028e186c96981a7011a138426d8cb513b606540bd934d0342063c1f584551379063e30d85db0c9e02220bdc4db034e02340ca9361191a330408780010c561c3c0c781890e1205ea0cac4d7028e069c24284db13b6138465a80010c364b4c08786f50de206f4396866d0cf2065463d41bd8bb636540444147834e023408780090002138426d8b8f196a33040de82770dea1bac24e81a1028e114472783ea828f067c26d84e1196a11641b18147193109de087808d034e136c66084d7037b21f426d8c8d000218ac387818f03121c243bb817b99b605ec5bc41a7834e137426d84e119da02341f680fb19a1069e26e84db19ee008c654833319a10586011800907820f2c73540fb8046002400083c1079a0f2c73983611cd5023604680fb074a138426d8cb5011a03ec1d28b8f037a000426e84db07c60f840b081a72866503464341a7971e043c000862b0e2606240c9870909b631eca06887724be123417a82b919b23904583416187c20f8c04680fb074a2e3c08780230662000426d81612866123406e89db034e0654336868f008a255c6bb8c98832b136c66c80010c5606243848194834f043c000862b03121c2426d82f5034d05861f08160834f33640cacf07160d058604680fb074a136c0878b8f02c200043158189032606543848b071e0e33642308c99065a2a2a0b0c0010c5613740c4870909b6115caaa84590e42067c24c8d0b1e0e2c9207dc0010b02069c29c808d01f6186c9699433091a123c00a84e507c6)) (q (ReplayFast.packedGroup 6 0x48120bbc10304a206ec72f40ffa5e2002a062c2490412099205ac0b3016a1d8205cc2db189d016e00584410ec1011e72b804381120022003c26b1e5649940329401017244fc023911f04d63cac003926500820194128822b047242dc187805b0086499c0628375123a44b202dc0b9000e49940238251047242dc115913f227a447c29b80411f76016c58287a9244e1f7c425833b0ad623b205cd26504d63cac1a28047223e001c29b80410a860ccc2c38251225a42dc7dd822b0782083c3d487df06760dd446f40478c0209ac795926500ca180c2be80b90086011c46f40d997b215b45f7404787da011a05cd26504d63cac03280070c0615f489f85e7223e0104a28808317360fb402380f1018a0c3c85a912d077e286a023c26b000e1d5402d83ee800f09ac79580070d9a4992003c0070446016c887826b1e5602e4339804680b709ac795834500b502e6932826b25d23caa023c20b04d63cac02380451cea00e61408008800f44f485b852b017200e4300800680733eec1358f2b068a44fc01c805b869239a201cc5750072082c1358f2b294e212c932922700ca2c14a00822b223e360c02d40b98bce001a02dcb9b1435001e1358f2b068a0d241fc911f020644fc0038e69077e1c74896400784d63cac1fc8103227e44f440b91290a8e0d141a4911f0a520fd41eb81bd1736082c73a8b1524ca1f5c3ec87db00ca48ac3a69275105e0d64003805b04b215a405c835119b102e658a87db24ea1f843b387df008244f4294820b04d60d6c44388910ae242dc07f8fbb221e036405c81770f850d6e1358f2b00ca09a41a286c90b261e44302862f2282194c1a8c7430af909665468cd70ade096427a41cf8c020cfc9b4412d8bfe04b40e742cb9c32022409441398ada04e2001c2690006097a15ec38305960af41c78e3526d247640f58f6c86870a0414189de85970e0c2258952857b0e0c9e483830686140c909800f06e2112c71a9551057a476c0f58f6e857b0e0c9c08e35298a0d0c2819213001e0dc4225836f07ae0d4415e8fc705be4a2c2bb9158857b55441c193811c6a53141a185032426003c1b8844b23e221343cc92750436164416f82bd06b615cc165950e86b707ac8d94351850e0a0c81b421184223c2a1a7c3870fc50cfe0818381137e19ea19bc1b70ee50cd606980ef2686310202cc059294d00268188009295640b2199c64d066d03ce079880885db072443a8711053d09fe13f8eb085b70b6c1768aae846b1bac378872c844f0d8c06f85e31f5107ce0ac81f30469002e5588b79148e06545238b7900162dec558822716c604cc39c82c113cd089e5238b7900162dec5588a091bc220dc3b788350efe2df4337873900ee4e5c9de8b4d032224445aa82490ec2089ca728b7e80172df4199833f16f2291c0db8901066a13c435984eb0e0e2dfc24f824f049a1d845a680d323fe002c3b4944125024d745b34335867e291c41b876f066a03ba19fca4700ee2ac2199cb7d05a62d8c5588133148e01dc15c8b7928121e043b7833316d62bd419ac0d3049a2d32199ca4716fa2ac403b82d316c604cc15c8b7928121e043b781b724c20fb45b8400b8e3e16b42d9850f00162c72113cb7b16f2538c41b885b1b820ccc1138ab086672dec3988a1305720b4c5588b6300ee37da113cb7b16f2538c41b885b1b821dbc41a881b0efe16740d992b50e22284c2b58077277a1d0c5b58191117e05341138b7308621b2445b89230dc1019e033831f8e8624aa0ddc223063e1804128823d13e60ccc39f867503764b1a199c22326610c7e11186010b0624cc2dd873f0fc6193410381bb8d76160c30081bb063e1bec1fc84cf0d3a28341fa810507220e1449480dd066e420a196c7390d0e0634442431f8c02283a176c117023a2b9a16dc11702362d4a132c1030451017e501867d0bce0994165893304a2150c02f87e3070e286202fc0fd00be1c949e381048597179c1fc4265916a15a41328077059a22bc1c88f2e84cb1644132856905962b542c38391160e02d476142cb8b2209942b48ad50b0e22bc58380b503ce3efa159cae91586167c579429b872614f44c5427782a613aa112c5fb0e590756762821b1d6906f6190832322f100b65308a53005a2972019c0332691069ea108bc0832f45f43ff41958e6e01dc166894e83273a241284189851617d4084417b91ba1eb20b9c8a703a9006e00d88b082db4804a71416187ce0daa0a3c0150dc5009e11580270bb904ae11e8e64823f14c407b811e80030004255412780021242090c0012461043e00093e881f70004a1640f98002065a079c0010eb502f6000887e81770004420408d8c8e193c2ed406b80d6075a033c10508d9015e15985a311d2417a018c719176500b639b8a2302660b143b08e5b14b5008e20a833480171ba4445400983d63b3a002cf4b1ee210d476b40038c42567a000c0030002001472c4001800200240378067000b07ac00440018012001401180008013000c0008009001634f46988023870a34ea005c023000652ac7284009800600240058d2313c237f2005c1e90015008e4f080088017000c0048e8f1cb2351c1c294a08007000c0058b60800b07ac747400380060024021800b000a000473c8e8f1b3e31bc14781e91c05000e011800b000a002473c8e8f06ee22b405e87e7086a) (q (ReplayFast.packedGroup 6 0x33e40ad802918c22a6c0d78b1b12962e24085807705a6320c0998315021e034c12a824905960c0c0bc4081971a00a46308d03060e0b2c58d402996362a6c03b80810052340c13b8d01171a33f40be862b06f502060148d0304ee34045c68a9b19062c6c167825b19220c040ac86ad01e633d492f825305c21f2441c808119f903ce0ac8313059a01dc39781af0cbe04d49b395011bfe370c079877d0ada157c2b2862d01a203543e280fb0eba15e49c8402984ee2c6c0148c83026634041668a9b00ee2e340d7807d26fe281a014c2cf005109de54d8b8d035e33f416a82c51a06192c19b8b1b00520c7c6518c830dfe0b0424f8276858b33f454d8b8d035e0d449f28bfd106e09243b78255058a2c6a1f7c64b066d055e0ab817886ab0d5432a80891296277a162c0d3277505f61348b1b1a022a6c4fc8cfd02fa0204648883504b61dfc6419561058a29fc1298b1287b306dc6aa878b122d07ce25d920282af06fc630410b8112252c004407b953649846744029805209240bc8a9b04b62e34648815701620bf467e83d900f900a612a825b00522e3467e8c91153605e406982fd03e61e146f8807c8053092412a8b1b171a2a6c67e80d300ee042c6808737005201ea085d2cd03361cfc32589a3063e042c4d787a11b0623aa0abc15702b237d464840bf817e240a1f3c425159d0cfe114825081fb18041fc833f01f90ee637b8e82866f041438c88f6848f0c1c4fe406788e6138c4b240178e76005419b8251002e160c45d85810cda091c1f94017802a0cdc128801700ce1a8a00bc6e9002d0cde2d885b7163a27141dc83f485330224473800880fb0b6c54380e7192a01f40438337116a02b414c433781ce325403e80eb0ee2217c19b808705320f767bb83f8866f039c64a85910c02526c661429980f607545f2407b950e092412a80d301ce32541278cc30ad601ec2e683371981039e16d80e7171233040da8a8700ee0a6412782491986095439c81952202346c6628c79096632f214cc75901cf0b6c62680e7049e09245438cc307ba09540698077198202143e140e797ca313416d80e707ba09345438255053231e4167825b0d62031c645800b03fa331417e82cd1f690a6614c800a87bb2a1c66082db032a33141a4c31f0f45039e5f28cc701ce330c6608349150d039e1268255150e034c16d8077198e3304005808501ce480478b40ab92aa01f403d8a328147028c05583ea863f0b543258105063e3eb20bec1af27ca49f40be4351897e0d4214cc2c105310e3e1c7868a87974b7c3f143c5a956479a1abc5312715035e13480d6835b07a40f38ec28117022c800410182024fe20bccc0717da1d845fe84c315ae045c0d68a5f06ae13ac419883724e21dbc93481788787131c40e435b858a1caa1abc0b501622fb202dc05b06ae0d6a042c8b7010a27ba1e0c96104a90ef646c8f4d004505f625f85cf016205f21d5cf9503be3eca1d2cfa71d82256c7bd439792fe075a1c7d2f709d90e0e8048281210d087e10f8990802f1cec00b437d84364bb21bdc2c5143d067e0cf84c08153161405441618a9a0582019c04100650dde02486c686e30a3c044436f878e0eaa048c2150121049e2f5812686db113c492436b86d6419c824842720b50daea6484352ae90d86713829486b7134c535435786ae016a1acc0b514c202dc5264357816a02dc528435190864f940c688211065062e25c8e2d031613aa17bd50714d104be097868a85b70bdc5658b0700be2c3416d8b09145e0d265c9800a868b0c240d884bf0b3a1474386933885ef017c5868b0705b628bc584824915be4fc4581422390be48220f7c2230015017e16d8b0900be15a42b58b0b068a2bfa02fc05f06320ae416d8b0906922c2c1a2935105a621cc17b8af7145e092456f80d303dd0d261a482f704922b7c02f82b906a221644378ae9160618d4345435185b62c241a7c73511310d260058b07145e017c1678af70cc2142c57f83490c564be4581405f80be18ac583800b05b62c245818a2f27de2b7c12482f70c961a14585405f8e7e0b6c58489cf145e017c082839716150d2616d8b09068a2c2c517805f0e7e273a1a2c345001628bc16d8b090c962ba45818089135604a41818acb04922b7c9f78b06868b0b6c2e08333839e03f408242f785ee2ba2111c08904450c3e2b6868a85b70b6c574824f05ef06fc56542db96062c1c51782db16160b54005824f1eee12e456580b10d622c3426b852285b72c1c39b8a2f049e2b2c005824d097202c4ad08ade80634ffc01887e304330e2c236404d809a265a018cb1904320e3caa29213001e1d0c3c6803121050866aa286a283ab075410e82191e8509ae0e482f6810b27544f18084802f192400b42598c36126a116c5d90baa175c4ec91f8844726ac09441f3a5021f140f9420f858e08b43b0420982a650820dec6711a91020e1e7800a808b0e440228889010506ee094827d21ad0666669821b06ad05de44e897e820b040c966819d07ea09440bb81050a7216f42f185810e0219d41a74177820609441fa873f02ee160c2c08b770cd105de08182510e7e00540bb853913fd05de966819b07ea552408182510bc6066439f80151212232c38c85030a0e14ec37d849f02ee148411c8bb325b251fc9648889112a3abc19781fd18be19946308a6d0e72) (ReplayFast.packedGroup 6 0x444c07e917304224dec2f3949f11e9036e8b790bf0596444c07e917300fe457c711803f086a21c43eb87db245a49d49ea945908ee11d44c39227013214bc2b98ccf18b607e442485cb0dae036c904812110be215c3e992810f8a4dc411b94230c1e146a041c7af01050b861ba806d11e90b2e14c89b6858b295c11482390232291215ad2eb22d10a8e5cc93c6824708e4433812281e308846a880f11dcd0a66a55916884ef0dd4a3388f484af26ec01c415fab4a2e9a07ac391000d014e02980f50e8d02be42680af0f3613f40af4253913a4daa123c1b5036e28b20ddc19f0b8506e63d88839107d00e60dd82790071046e29a835680af015c08d81eb1511046e7818f4a80af091ca558a89211e015c2aa928d0ebe25e446b82d314ee15b42b48e0b070e312a02bc2472956423c07e853f00ca23fc0dc94ab2b4e015c07e8b27023650c496c82390a1e107424184850636144a08dd4ab00ae21dc381811a848f091c12981df151102be10d86db015d094e0ef81dd29563d3a123c1df03ba071c54494ab12ea188a0fec03b0da902e605c812883ef0a8c08441ad897201f20cbc4b51569060e235800682fb00d419e4159899e26f426b41578b3e37420a8c20b0949045616d8115001505363db807f1b3104f625481ed074904e622981a8826b09343dd4123813e048a096c5310389006e150801b29a1048e1108dd70b16046e18d872c82330a8418c831b0c49040e15a8ebb07123aec08c8581010e040c1c883ed126616f2089c6771b7a3dfc1e78f7902920e2c71a8f6a822306b4746410f80660712085c2f7080221ca082d1a5022e046c5ae40fba59e3b62079cf751e0a3afa06ac6ed22a502fe1058740815f14c44d940ab8416031c0ea40818de2195203dc12d0011019e1678360802f1994040807b015602fc12a824917f63e940578ca100f203ac3b6877f002e323c12d8c81058213ba00bc665010202ac05f825500f609245fd80af194201e47d2802901d61dc442f876b24e22e2c16a80671bda127c06a8cff0c96005c37f40d58b3a526a05fc0ab171601ec16a80810cca019c3a18029062e173406980bf1a5633fca6d8ca101e6323c06a88bf19e503ce12d8138817f08ac03d825105aa005405f40d58d5a056409a86bf01f232043e489cb073102be0558fa5041601ec01480d519fe167406380ae81ab0b541f740af810a135c2df8ffc815701ec16a80af01aa01bc05584610fc50356014808129c620dc3b787430cca01ec16a80af01aa095412481fd01d5035603380d329c620dc3b788bf021d02be040866500ce00a405784c504a902be04080290e7201ec134866500ce1d0c1158249015e1d845fc83e7127604d4a718d1b0f9620d4418883705822fcc3bf87c50ede2f342f1814d01de03ac12d88ab022604440c680cf01a205c45eb86a90ea61d3c17082e30f721e9412b84fd03ed02be03d8249010200a439c82690cca019c3a180d5120a2e1c03b813529c6346c3e58835106220dc1608b810efe206c3e2876f16ca178c0a680ef01d6096c455818d019e03440578b690d520c9c091844501ee1c44170821f256903560408665005205b4678407b81021994014807b01aa03cc5ab8b87026a538c41a877f00ee2442079c66500ce020406a802901e6538c41b876f0e724e5c67882550492395a079c0290cca538c41a88370efe1dbc9de819111e5035604480d50cc901ee04480810cca01ec06acb8b18be045406a8b890011035608a82b905a63204099814b02521df418192810f7a2fec176810a80f7020433280670e860054014873900f62d5c03b8b8904122db423080f304aa04f45c080d50f86127c45f80fd116e1ca437e40f38e8603cc25788bf16d903ce16993db16c901ee040802900f6095441d807c80f701ec04080290e72199400a824900ee03cc15c80fd0412344c69f8115016231243408729272903ce332808100f6092403b80290e7200540798d3f022a02c467d86811892127c3948105255103ce332807700521ce41ec407b811202043328067005203ec085873900f64e5c9f2407b811219940798c6300ee2e24880807b001103ee07d8b9301e6318c31c812881f72eec1238c008103054454e80fb0112239c040812881f7054454e802915321ce4524866502ae296c12482550b9a05f454a93e5106a20c43df80fb14fa096c53d82c1210103ee3e283010d5a03ec284866704a60e6453d417d953200a4332815714b6092412a84af15021d0c16a88be82af292454c8151153a0d14014415182a21aec0ab831f11f1055e0a886bb14921d0c04488e714da04a41818a5b049209545c4829901fa0b4c47b8a7b12da1a6c0e4900c82a3292453e83490112239c5808a6c82734f84640410f815603ba085c24904a903ce5c8811518c50206524830714d901ee1698b65190a091c61d402981e61d0c040802918c22a6c5c681af002a2c6c5c4810b00ee03f416982c51906340c3d081330d7224540c186f70f021dbc03d40f3810200a46308a9b1a020b2458d83551296042c03b86b901fa4aa424f815119f902060148c6101e6340416480810e7e2e3467c815b153606bc58d894b0112042c03b80fd05ae055c16582f919221aec8748249278e065c12a831701a6043c09a8cf521d6503422d872d295635f409c8ca282af00a40ab40f3971a))))) (q (q (q (ReplayFast.packedGroup 6 0x17a44a281fd10ea25a200fc98f1dce03f47a1803d0132014400f822b04723bf405d80fd1e8621ac08f8eb4817703f47a1886b1d6a00bc2958f350082024c4f482110f3a3ce41e487df03960b8479f833d025210bc28a8f3a803f03f47a18099005e14ac433801f1d6a4a2c3cc9275108e3ce404e86030bf602a418c80e4813b03f4090833e803f360c07e8f430132007c18d82cf03a625b4281809d264e3cf204ecf3513720f241df8f3f131a3ce200fcf37023e007a04cc0fd03aa048c4c24051807a00bc0ef8051013231b460a8a7501a606dc07787690ede4a0441b88750e0e13c204cc02f007a01440ef824f14a22e7c0698ac3036603bc3b4876f250220dc43a8707034d0146126824902f100f64c780fd1e8600bc0ef852b1dce07a42f3856b0bd217ac2ae8569026a25f477e812f00a208ac120803d14ee03dc05d809d13ca026479c832106463cd416f8f36817703f47a185eb0bd214ac69380bb0d5224547a288f70c0e049c4c9809881ef1da4075809f8492294204ec60f0c1a3c3c0868f3a807b263c01781e91dce14ac0ef85e70ad603f47a185e90bd615742b48051026a25f416a803c813315d43ca87930f2e1eac90e812c807b03f47a185e7026a04bc77e85751a4e09241678a61129a2f4456c80eb02661db43b4877f0f7e027c0a58793007a4f62028c0fd1e8604d40978eb51dfa15d44be8d831e6e0c6408c831b033e3c3c04c82d5059e07444b680510d5203dc3cb8093013a3cd207bc32324561e541af835d0c1e068c4cd8c1c81330c8c53b82d303a2251c4b6805106ee1aa4094803d01ee07143cb922b0e8e0d7c1ae8099034651146064135847204844338a7706321d0c16989472836029a097c0ad0b223bf419f822b10d5048611c8867059e0c6418d8243283606ea08fc6771e7903e668a81d080bf0934090824f00be3ddc30080f90fc6047c3258f630d223da404486b7046a080c17489810ec2395c97881291b9e0be41638ac6823f093c02f80f90fc609340908f770e7a0054300811f0dce51842338385210627744c0812b12da04d449b86eb05d104ae33c89c6823f093c02f80f90fc609340908f770e7a18049e38467008e25dc4c082bb040a080c6d680190d7605ca07cd4ab00be0934090824f1eee18041e5817b04a6147a02fc24f02423ddc300824d00be0c6407c898113ba0664300862881f318047bb898101f21cf41519319040618840b240f98ba604ac122818902c9017e02f87eb010e047c07c80891cae11b476b40f980be047c0908f770d26190c32480870ec202240a387eb046a4bc202fc11f02423ddc300805f0d361a4c32186490112051c0ac817a80bf048408f82d701f22b645118601057218ac7bb8ad500be06dc1b98ad121d621140a1806302fa053207cc11f05ae048430083ed049a0ae43158f7701f229845278a5914ba3564a5e88312502077c99f40f9857206cc03b8ba70eda1dfc09780f926ce2eac5fa8beb18060cd4875884502860e5403182ae825f1dbc41b8c0917de08bc5ff411f8242093415c864b059e047c1f6812f005a057e0d9818100ee06e40af8bf7175a2f444ca8768837306cc03b80f902be2f3c4e0958b0ed904be5118ac115b22b145668ad5039206e499f411f8c02048414782cf0516192c13482b90c563ddc04387eb01e204bc56c856d1db63dfc78d92f3023d04be126802d03f22eb45d0856d025e13ba0fcc1b301a603bc3b6877f10de13bc1878bd082fb17ec39e83ed104504f603b80f8808f36c402341218e7a18044e740f181e22f6a07cca111ab103c652a8ac917be1fac4a840e7827a3aea05cc08901710396167894681c71bcc14b409f8266198c05d86130539023e4d482f48107014c04183cd015a07540e38bed045207c411c8c27151a034c11887b10ee203bc0d982da81070f3405681d50076382c30185fb066223d450d898f0ae615d479c8efd049605bc11c88672495014e0f5802f8596444c02982991e82027c07e9173005e45441e6887280a70a6404f80ad0596444c07e917306fa00bc8a883cd06ea25149bd87d70fc21f6c773922d0ece49d4029808322be0b14165911301fa45cc04f802f22a20f3414c8f4100ee0b6a041c3cd007614bc047951128ae532c4238c5b0d5606bc0ad8b3280a70b2c88980fd22e6027c0179151079a039a017c2b5013e4ffc7a0802f015a0b2c88980fd22e6388c094808322be01fc192808f0ae60df40909175050e201c3f8875126c61e5c3ce80e501c648b402987652a220ea4a2b815b0b9603e4111408381e2020a090c53d28b645a2041c129013e02b4165911301fa45cc041916e81e305248b19169243e01cca2d409fa2d23f3407882cb2226027c0e5812901fa45cc33b91510a5e0f248b7851515c627ac8b18f4104ee10bc0be87dd10aa04848ba8287118a168416e41218596444c04f81cb025219dc8a880fd22e603c41e4916f0a2a458c21789eb04ee2b8c0618e1d130e155c2f082690c3a0e7477340f1813e072c09480f122d219dc28a915122c610bc03e40f1a2d245bc04f81cb025219dc8a880db886a01f204fc09f22a219dc8b4409f81b6088404f928901e1036e165911301fa45cc4c382cb222603f48b9807f14ce04a406d807d14ce04a46c69175007e42fc217916322d21144090826906722812090c3310596) (ReplayFast.packedGroup 6 0x22e207dc2cf07f2021c074c05f0199030e16790290186017c126814129560332061c143059e19e406183f90d92018c066c08509ae124a061c0c3151a2a2c54882db0016118c00981ad151e152c16686088187050c0618cdb19be0fe40668cbb03c20b6a066d54919c2065416d40c38016030c1fc808d8e7e0b3c1b1814b011a04aa061c2db00ee004c0618cd719ba3b8c65b40c380ee004c0618cd9197206b444f40c3832a190465a40bf83d6425205ccf5f1d7e0f1c7ba408389e603a4040d553035101ce00286a2804f1db43b487bf25020bb2012c01314ed005e32f84470322049a009c0050e76052a002c0250102004c00280250c96009c04080ff28823a8ca21817b002e192439d867d0d261bf4039808313a630dc4f883a3259e239c09a807723ea09948678ac2800b009407f863d0009004e95e816a800b190c002938f0026108c3248347004a02040bd8027002e192c05c82f701f64bc40a740b9804a192c04080ff28823a8ca21817b13a50016012864b010203fca208ea3288605ec4e98081004a05ec01380170c960bdc002408180be0fe40bd80810d36009417a801708c20e2c61b807a81031c8c012816a804f52ac07f80252642514c325802701122454349873b05a61aec45e808700e71ae407f8025002e1cec1ba8083186e243c0c28d670f8e0ef410d8a1726f63532013c64b01fe00943218649273a177a012c6430c921cec37580bf004a051c455872d122a0bd433583f725b22692012c0bf0dd61bd424f80170c8619243258073004a0bd434d8391005e009c04492cd0252233c0d588e7276a258408285eb18e5009605f86430c9200940138081288e5192040c6430c92009401380bf1d46506c773402587ea1bac48a86490e761cb4040866d017e1bd432584cf075e02e4ac680248173525c2388013099e07bc0fd83af096d01ce37583f300e6551405f82f50c9602e4043921a817f190c32480bf028e01441fa40bf8dd6245417a8007019a192c044873b0dd6017c324872d010222ac37a80170d9209e405f8aab05822d4205fc2f5017e05f408b906320c214941fa83d7075e163c82780c3241a3e320beca2715862bcc57882db049220ec56e40cd8dd6245496681ab0e76192c044805f0c921cb4040866d05ea22ac37a849f002e50a40be8279019a0604634810524f231920c0c1810312056c1fe8aed14de319c08b840a83132bbc5388c6b022e02c4196418185fa082c04491cf20ae085410f88e7276a045c865856115ca07fc1e040cd96a22d645ad8b5d019a13aa0bec73b0dd61cb4336866b05ea22ac13c94290c96022402f849f002e05f412481d3030204144738961276a0624440883c83130414473896127de4ed20c0d06103c640320bec089177e395c93c8bbc82f7192c04441758f4e030200bc05f002d05ce39981f282db066c0cf416b81fe4aa20b2c3c51f0505660d8818a80b3085c02c415582ea1dea0a5c0ff139d01e603c82f0825f180c112412d836206bc52e4123824604a2093c16d2b45049623287e2824734847c482130ec1047e02d8a770d063eea086c35900162fbc0588a8e81ff18041fc8601090e180419940f7910a06349f6407b80f607a41b540db85b601dc52b40bb85b601f45f78bf10c620552056c2c90ad207643888632807b00f432580ad08cd026e167824903a100f6323864f007a3ddc1fa881700a2026c407403d815a513c323864f051e3ddc07e83f907ea255c1c9805106ca00f44fd858f017601f406d8259000a54d408340db8c96191c37882351c620aa41d140bb81fa192c32380230de20b3c71840ad802a03f406380c3248a193c7bb82cf0492074405680db255202ec1fc40db9eee08d404683f4815b03f47bb87210e4e4e7405684cf0b1e0ebc1fa4015802a1aec07e92a9002a036ca4e861d04c6031c11093f702860f6c878845b08a2117a06dc6bb01860bba00ac73f01b6527459092451eee03f418c90eb01ee21b40b582d701fe00541fa410783d6077436540ff8c9217441b483f481ef43ac34d82d70eae26b49c989bd21e10396136901a81b7092406340cb80fe478a00ac015077102f600a89d0811b005404640bb802a1ad2056c015020d020e00a87288103005438b4073802a1bda028c0150bb500f600a80ca803f18a40cc401b803e3cd400d81cf1e85006e00d8eb5007a3cfc1e7801f1e6a03fc9758f3c807b007c79a801b1d6a3cf4975921f28b604a429e807313ee3cec1b78050803f006c75a898f1dce03f47a18083131e03f47a1801f1dce006c75a802f007a3bf411c81191e1e09d41398f4506e204a200dcf3d0b0e3d0c06382211dfa15d410580ad0cee3cd41ee837514ce04a44628f4501763cfc4db8f21017a0efc79c8d1f0a2a387479d842f205609a41398ee7010217e400d8f0e817b01049bd888704d2049205dca67025219dc79a85871e860f2406d40ad931e0054773801f04d20224094828704e63d1478786990d261874150885d04c21962028c1491e7100f62928217015a15d42c881f10bce15ac2ae803d01323cd419f822904563394191892f07023cda01ec5e91a4e02ec30985eb0c1e02f43d986151e76085c01e81df04d209cc02881290f0e3cd205dc6050bce02b42c881f11e1e263c773803d067e0a84134823f127d0266190932f128901461e685250ad6)) (q (ReplayFast.packedGroup 6 0x1b6c00cc5c50c4500461698cac800f18040088f770042001c4d894ab029900460088601000e00849ff801903d6032a008c219004e00441c58027004252ac3008f77000e0532008c0270042004434a812f0bf60fc4043869b0572001c7bb860100be093c16982d50a420164157801b006217944ae4059849e001c7bb86010fd6042c018c24f049a3ddc30082bd1302028c2c540278042180400380cb0062021c01340318042180400380cb1eee26c41c6802783d60062010c00b0042004402f824f05aa07bc1cd830906063162010d4f305b60044010803100be0934127802700b2236c167805d17e22e945f78bcb0e5e52ac1ad86610392006c367899a80bb3ddc300839103a90166127805f01b6236c03780111eee180416781508063008402f824f00622fac52b892101b61f2a018cf771b21008601082db00be093c01383ed150a32ec5f194ab00ee0c2400d4027849e3ddc300808710e6009c76180ab01b1009e008808710e6006c127805f05721804086854902e215b47bf821b017500867bb805f049e00841f6808710e63afc7b9810d0ada1522010ca8519762f8c05883091f91004600880e880333ddc30080b88023093c126808707223ddc3008019002200ec32682d11dca008412d8201219d00461268745010e0e44352801100be021c1c8808509ae269a00cc05f010e0e340038f770c0256b2003c0270062001c01383ed010e0062013c05905aa001c02c82b907da021c061824f05a6017c12687eb12ba006c02e807900c229745d58bcf0366009a030c20f00c2298a03cc43f15b5018603c8209175e2f4c3828707026609aa02ecbdb14aa2f245648ba3048e009e09980d3004e03ba02cc24f00ba001c15c83ed010e030c02c87eb00be018403e807f0ada302203fc9210ada29841048ad880fb3ddc3008f730226022a02cc00707da030c02c406197de2fac52b82db02a620fa02ec00707da030c12783e1010e502c02cc2b901e1001e7bb85a70c0208a402c80070572030c1ca82d5059e0934016815f114501661f88b1907e2030c00c808d0ec204b402c80190c9a0edc2868f770c0209349b581da8033030c00c802b00ba093c06d405d80fe006606180190042017c26b80f48043093c738401980260332003c00707e100462a9936a800f00641c88011000e00641c880111eee02343a2805f049a521c116936b00ca0ed4281850f0aa615f4329924b01ae047a00cc5a71eee18041148011210608b401080c30e8a017c12680191b610086008802100ba19bc841824d01b901767bb85a70c02030c00880210cba08a40158f770ec204b4088818f021a1cdc278883510de07ac34640218022030c7bb85e7011a1f8c3b0838b210608b4301812f10460ecc87c86c5020601f200cc0dd115616244e489d9076d004604080c3072a093c18c824d00c217ec02f874500221c84875802100ba00640d08089000501865618b9f177229446e781b30669006602f80110e4243ac010805d0e8a169c06182f311260064052806101c24904acf84811b9e006a052d0eb00be1d140d482ab05ae1a5407d9241014903ee45980a580060d4c240908880430edc2568019803200840528145035100463a280c31eee161439683b721f20044052864d114a42a43b04081845a1d1418c824d10ce05b42c280a9010102362d3808c81eb3ddc30080e681bb074c1d081d081873ddc30089810b4e0fb410592c702de1b14468812f0186037404383a281bb1a5423640c3810e420a046cf77277d01fe7bb8601005607ac3f7407d926a0232033c96b00cd01ce45882cf0ee901b603f81eb03be3bb41df8ee880a7014c00d405980b20b6a02ec915242101661f6800b00de295c5f58be324c21dbc1c888371ab24f945f7807317e1010e015803b81ea021a01bd3ff005700ac7918037039e3cc201bc03b00863acc2c88da90a6200ac7918f3300b2002413f88070f2e1e64913922d24ea3cbc84180371df621ac96284ff04560b647968d831e4a0c8c2a381370cfe3ca4302860b02923c3479380f90842211475c40378b2236a4841805900123ccc0218eb30a6208e400d80370db605c479389990f9901660158f2325d6001a021c02b1e4619dc003403b80563c8c29e945b000d00ae01580ff1e6100ae01d8a67005500ee198803a80570cc4015821b003500ae01d8f230012420c0158f2d086a016426c402b9e46010c7998d8d118a0efc1ba8f2700da00aa021cf2300860efc79385151e5210bc0038971005616d400d404380fa3c8c0218f29085e299c004404394ce3c8c2978009000e010c78887e10f3e017400d40598502006a021c3750056112c0c1849502c20bd201dd0830b22275c759803b043a3c8c6dd937b00360a040048269011100ee2c889d71d6625ec79180431df600ec29795350036016427a85a5074e1b2427c8f331e5e00ac204937b0cfa260a02ccf2310a21f7c0158b14808700ec29780591e020844134811d0085013e02783f8811b2fac5f88a572afa2f52027c74507e2175c126808d11be021c78a8d830696285433788ab1eee119434f924b01ba1b044ac82b1009e04ea046c08d142a497c044828d11950236043812480c703ec33c814300c60b3c06183f5011a0332061c0fb108a19e40a1806301860b3c92f825d01fe093c3a28517018e1f8c3e8839f0bf6) (ReplayFast.packedGroup 6 0xec51f80b91442138c02d8a2b0d8a05a417981f127ca20c49408805145201e605c8a250b9a0724119405ba7ca20cc432927110621f1425f86ad06020bec58b930925760cac000403b8492289451080b9147211cc16d84bd254a20dc42d8013069e28f2012c0b904921f54512401586c61a7a003c007004a18d42718ab705920dca003c0250c6a19f400a8a2100fe538c41a883110de20040038aad0cf2050ca06845b069a11b41ef92911565005601d8015004a18d41348a2100fe538c41a886f000e2ab433c805b2486497c15c85690d15016e39f86bb0e5a1b943a583c08077009431a805b007620cc41b886510b62afc03f83050ec209243728aa880b70094510403b836e538c700805c802b18d400a82690cfa195401d4015802a12d416d40158c6a09a400a803b8112277a00ac67d0c6a009439b84e9106a205421e843b07f60cc4437800701fe09a416d803101122ab401d82b7123e23ec267949d02d2095c59080148077011c1f0940720bd005607f8269123e00541944025823a12e433e82690c6a02244ef8655036226744199271106a3a7440a843b07f600942b480ff0162510402384b0804b18d425c81b105920e3a003c2bf0c4d0006000800714d9008e3308782800f001c0008255007606dc262807880170b4c0214007849200040058bba800300040058761000e00041248b4a800f00ec003849f096a1284011816b0d723142011c131000f01e40038a770076377441b885b069d001e03c85cd0076004c0038a79144e06d43c48a6a800f01e4add803a8003001c53b8013007612e401180790b9a06c4952883710b620cc9388835102a20e439c802514f2022451388e70be617c425781290ac615742c986d10db6000421d88130c1a02640ac92b303da09ba012c03b0972008c0ba8078804700ec25c807901fe022401284d70046303c1e08c190b3641a2011c05b007606c403c84b9254a20cc3fe800b09ae022c0118249178d022e1248bb6804703fc059859b07aa0f4c018874b06620e5406f80c30045016e005809e804b0094003c05b007606c403c84b9254a20d4437800b0e7e052c003862b118d016e005803b097219f426b805b036201e4952883710b60924045834f1831022e33e865500f218c42b491ea80b7195402d80c7037a3ffa03ec661058615a44b14079807601e453b80d7011901e6046800b01b201e40698249015501e601d801300fa1ccc045808d036e4eec3b788371aa9002e005808d007601e406e8a77002601f4498808a81bb002c046803b0cfa035e04581b717ce04f2005c0d70016167c53540d781ba004c53b800b0076065410580d681bb44c4005c0dd0262002a06ec0eb0bde217c41c885910de03fc005849f0dfe18ac0098a7701ba00ea075c0130ad229da06ec68b1bc20ae40d592cc801700ec06e9329106e216c075800b18b2004c4668a7681bb00ec00580dc81d700ec005808501bb29e400992d714ed021639c937503d6480a006c32500e20eb4006922d0ff21f5c3c88407067901c603887d7067a1014201929e801700ec1a2859d010a03749ba800b03d605ca06ec6c90261021601d8345148500ee0758bc10076021453980dd18e22bc45ae8cf10ee2217c0f48dc081d703ac06e8c7081d72d74629808514e64fcc07d40dd8076004c5f38af081770f349bd403b95e200ec0428a7301ba03fc03b81d512fa02ec629859f1ded00ee0428a7300762f04578824901d5037601d808514e62bc406e80eb9826034c9f093bd187a1dc4169885f069e29da06ecaf100760c6418d806f00b2021453982491782040c62e80dd14ee0b5cac1822718c9037601d831b063201bc57882491782040c62e85e301be188402c808514e60b4c0098c3d18e204cc082877101ba03aa082c7c110be1514388829f038e397c1c388530e01040e53981b3010a172c320926114ee1dc4009885f0a8a31c201dc03b005629cc03b8af081f7092460940f587c626a4396406181fa397c03040f1834a07da077c0c3136103a692a894481c31cfc0a540dd8bda29ca06dc20b00bd001e003817c813b001c04e4029800e00a206cc00702f1035e00382b28197001c48c40c3800e19d205ec007118102ee003888e8173001c51d40b1800e2bf2055c007182902960038b2e8147001c594408d800e29d2045c00715e502160038c6c8103001c57c407f800e2af203ec00718e901e60038c5480bb001c5984047800e011c1fc807d0722420c003807d1e260fd41f2805d046a001403c407d800e01f41fa83e107f21bd4042800700fe3c4c1fa83e100ba08d4002808125a10216124947504521c7414d408185160a94133878e80fb001c78983f507ca0f84023805d046a01f418c81a905560204003828b0326214c9814081800a0b5a03ec07d00ff011c28f407d800e3c4c1fa83e507f2011c02e8235000a0e448418079863204e423340618452017e0038250808f1bc437588a7008e02f4003890707e9011e00386f107ea0f841fc800500ba1bac4538235008e200ca4e92450e3a0a6c70e877511fe058c0eb4047800e0fe4378800500ba4f1c27986eb114e186411a86f5008e099444d9103055a1a82023c6f1000a017437588a7278e13cc11a86f511a2260402382a9063201aa02ec00707c60fd202cc00707f100c600383f4804f09b43b140219dee))) (q (q (ReplayFast.packedGroup 6 0x77405f403380224eba012c00b02320094000801100660a0401dc04503d6153a019c0111dcd009600580fd04d20a2c144803f00be082c1678119001f00442d7810f0f361f3c42a80331dce3bdc0108019061a0b64a25832f205602bc31d93650a4d002604480088017002c04480250016004484181d1001e4ae2012c00b04d20a3412d802500924ae2012c05f01fe08a4a3a805f041603fc2d78011164607143ce87df007e004401a839f1629002e005861d001200ec00880db001209a407f93a3021e1e6c3e7826901b60044841898f00b60b6418686c9019900260088001004a0024140898e807700443f18011019a018c03340399d6e3d445828efe806b004401d402584f2009200fd1a100723f5a008c087071a4b7c0088269010e03fc5058aeb149600d400f8297052a16bc18d8043003a2c9c090809d1a1a01cc132822b0f361e6416c80d90f9e1d8406a8055061a1b6c2cd89130122431a02acfc310d642ea021d4ab006a358200fc03515d60044134808701fe193402190870a0236147cd8071003e0b54145928b0f361f3c188830b0d920b6459a8f9b210e2c7c4c494af018a081a021d4ab006a465400e80350022021c575806f03d2010c16a89790242099406c8569003a05dc4da8122806b00441348087295603fc1ba8aeb00de00d4030801d00aa07a402182d512f204840bb82650419018600f937b00aa077c47e4035802209a404394ab01fe0dd457580352056007400f40558b2e4dea008c001002201549ff932508350156043838d264a0044000806f00aa010c0f48b0e80ab00440008a0b0706057402a82811ae501560728128802300040df81c10386021c505864d15d601bc03a8279050209b4021831b06324c941a1801100ca0f6c07883ff05a62c8402a826500c24fdc03c8585077501e619880ff123e032a02ac2e705ca1cb40d483e9047a472402a4065925a2812008c31b0662021ca5580ff06ea282c3268b2700ca23fc0ae872d1f0a408c4a283410fb6024480a8239014e2f141b3936b25a2004203ad325000203fc575806f00ea01e402181e904fa0bfa03cc0750662000407f8a0b0c9a2bac18d831923f604a425b8273221201f41ed8079152e1be407a407d9f5e0f34872407987b603c42c2808280eb000408a812880e334dc8d0406981fa006c140826d05063b7478e809502c9019e009846680bb010c0f5913680b7074407c8889002d011680881dd1db50056533801501120a3c0224015802a004c26b401581120054146804581c2135a00ac045002a420c014823902ee291403481d301861c9c09f401581fe011411490830052017c11f8241002a030a010c0211dcd01661c28058807f0dd402c403b85d63b1a01cc86b218900d602b800a806312a40f583a480530a4c86e8000804b09f4094401d830e007407f8980804708fc084401d841608e402f4017852200e400040038006019c0004015808e135a006c23b00bd002e12f82970001001e16d800d01b2005402e80130016028c01484b500fe06dc07f80a50e6e13b40038167106a0004058886f04b643a4040862b0586189a00ac00b001a028c06c835100fd0036006801715aa00740058b2b1576005439884c706120f0c42f887b26bd005e00b801d801a167c56a4017801602d406380ff0ad2400200ac0131659003639c800b016a0054006859b0b3e2b6c3b08ad3107612f40608ac110661ff40098ad9002e0e541e880c7001602d401883b1075e1d8425e80ff159e00740118ab90c79008e2178927008e3fb200ec0f70015003600580c7016a00c407f801d001a1d8456084bd01821d2c06f88330ffa0f541e98331072a03ba006c00b001a12f4042400d80b200c40cb800b003a2aa41ba83d7036e1ce499481572406566c9f6883510661c442e485c70322033c068807510361ff41ea83d30a520e540068701069a0d8c2248ab6802b002c05a805906ea06dc39c84a3088620c44198837103e1ff43b7885b002a1d84461859f02ae480c43c80ed07aa14a401a870d0b92171c0c680cf01a201c423f40158016110c41987fd24e220c440f80b50946158402c83750e72056c442841f002a166c2cf88c915b62b040098ad9002e0e5423e83d1085e008a00bc59f001602d402c8031036e1c041a68363002e2b42011c5950b32056c2218831103e20d443784a30e720efc01f833d04e211f43eb86af25621e5413d82850ab2073200ac00b016a128c23780c701fe133c7fe400b801600542678078802b005401d8a3e802b02e451c8a21068a288c0058a371466005451f86ab01721cc4510815b09c62e0c4f68a3500020094515824904b6289451483170b9a016c0118a3c80b702e451285cd011628843a182d5117e28b42b594b0804b005451f8a210172138c02d4015801628dc51080b9002628e42398a3d000e26740008835106e21bc42d807d14520b3c12d8025145624e451688191462005451a408b801628dc51084a71471002e0058a23144202e451c8473146612e404582db02ae004c2b48a3c8117288451c800b144602e41a28a3e80f328e407f8a23144202e416d80c7016e167c25e8ffc801728e405c803b147e1cc41248a250b9a288427193e5106a20c441b886f2502216c02d8a2b02d21b1417981f10116000403c80ad24ba08cc51481e5147a078c005408b8492) (ReplayFast.packedGroup 5 0xb3c003801d002200b403b80f28047008c01b820b007e011402586770067004477b803326f640ac03683c903963bcc01c8515085e041c49e404b807e082c02480a10002000c9758294808b00dc0008121009608a2011c023008a00dc000804ba48a026a022c045006e00041148121041600fc024c0111dee134405d8032808b00dc022804b0002000ca278a41052901161148011000204841d1403784d202240044031802200c2015c0a105290026001800903d6281200fc26900222c8c9d1800b038a4dec3cb8033244e048400f401980222c8c00190f31e363ecc885833b03ba1f6c83d8091047242ca006c31900be08ac0088ef709a221ac28c800d0099003e00881110032003c015402583ce0092013c01103d207ac015401b8022006c13c802a804b09b486d40098006004400d828104da3b32002c0030506009a001c0090c3a000c002400980060024080800300020d0c01d400580125334002939e8007000c0638009004a000c33b8011049204641d140258006002433b8042804700441d1400384d20024008803700be008c07e828905160c6418d91f10236002c01d81c50f361f3c0108121048208fc00182d921d24fdc185830d09aa0092010c11b002247c40058020804703fc02f822b04d20044841811113ba008a01bc2690022082c12480ff006e0a24145809d23e2046c010c1c5007600e401084d10f3605c44b3403781fe08a41248037008a00443f1821900110116004853d0c3a00448418d830e860c740ce8049008a4af4751896c809351d42c6825b12d90116412805107d500de0718008804b1ed40aa86db13bd008e00c800f006d006600881e903ce3c244358f7e801f004408881eb228e21ac85c40098012002e07f801d002225ba004c00b00220024007800106320c6c01d8019004644bc32d82410bc9008e00082810686008c01c4019801e000401d828105060024022831901fa002c11580110542009477b80330072006401f85191282025c2ba84d105b203a40fa403b8022014a01cc0110075003e00480fd2746002c115801104d20a2c144810f0f2e489c022831906360b3c01f800f024208fc12080c7003e40ac197836d00ad007e008803903d6007a004c009008a00443f1800b04d201241468035210608fc1208239009e0dfc01f902b00f6030c02e8047011e24da027c00b008a0124146803504d200443f1804f2056018c23384210026135c03d404f86ea013a024c26901fe4e8c00887e3052e032400a8b23038a1e743b280352106263c249811101ce08e42ad937b00b205fa022c2490015010e00887e2804b08ec2fa400b8016267c01240338066)) (q (ReplayFast.packedGroup 3 0x1c0048295001a354401e8396801b000401f8011003e0534018804702ee52bc279806a8013001402f822b002a0324018801e800f4bac01540058006004400382d500260e64000803b001600240029207074600443af8d7707261fac05e8068800f001c01f805f0006004401d800b1dee0364298800d04d20024002826d1282481c1d58341003100360058007007e003400ec033009100360638011000e3bdc01d84d1001a481c10f8038801b001c0068020800f031c00e80d900be090411f803f06360c64008803b000e09a40e1800504da257c16b82a9054e06a4054814d00332fbc2b48018800f017c11c822b0002) (q (ReplayFast.packedGroup 2 0x3a003c009000a0924021801514ce00440028493004e420c6c189a1000e002c903803501261e743b28041131e000c088822901ce315c522937b06f23d82004c0050006005a003c005000600a2002c023006e000416a8037001600fc002800300020024003801c80130004167803f000a0c6402f822b0006) (ReplayFast.packedGroup 1 0x7f8001000a000c013801b004a00ba000c009000200140089083000e017c4ee822b0192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31026 : (runProg 6 (evenMask 217) (s31026,get4 s31026 0) p31026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h72 h76 h78 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7034 u116 116),(R u1 Z3 1)⟩,⟨Z1070,Z4676,Z1070,Z1070⟩,⟨Z2087,(R Z5402 u106 106),Z2087,Z2087⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6472,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R Z7338 u44 44),(R (R Z189 u72 72) u76 76)⟩,⟨(R u18 Z1305 18),(R (R Z4861 u72 72) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2319,(R (R Z5634 u106 106) u112 112),Z2319,Z2319⟩,⟨Z3082,(R Z6663 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4154 u78 78) u102 102),Z7622,(R u65 Z440 65)⟩,⟨Z1510,(R (R Z5014 u76 76) u106 106),Z1510,Z1510⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5850 u106 106),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R Z3229 u94 94),Z6784,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z697,Z4384,(R Z7743 u44 44),Z697⟩,⟨(R u104 Z1845 104),(R (R Z5165 u78 78) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2732 113),Z6096,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3436,(R Z6882 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R Z7104 u116 116),(R u65 Z28 65)⟩,⟨(R u88 Z1105 88),(R (R (R Z4733 u72 72) u76 76) u78 78),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2133 u106 106),(R Z5466 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),(R Z6520 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3998 u72 72),(R Z7388 u44 44),(R u65 Z227 65)⟩,⟨Z1369,(R (R Z4894 u72 72) u112 112),Z1369,Z1369⟩,⟨Z2349,(R (R Z5770 u106 106) u112 112),Z2349,Z2349⟩,⟨(R Z3119 u116 116),Z6696,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z483,Z4258,Z7648,Z483⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z5968,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),(R Z6818 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4448,(R Z7766 u116 116),(R u79 Z748 79)⟩,⟨Z1885,Z5314,Z1885,Z1885⟩,⟨Z2773,(R Z6152 u44 44),Z2773,Z2773⟩,⟨Z3508,Z6930,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3767,Z7129,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1162 88),(R (R Z4752 u72 72) u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2204,Z5519,Z2204,Z2204⟩,⟨Z2991,(R Z6560 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4050 u76 76) u78 78),(R Z7442 u94 94),(R (R Z294 u72 72) u78 78)⟩,⟨(R u20 Z1402 20),(R Z4937 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2365,(R (R (R Z5798 u102 102) u106 106) u112 112),Z2365,Z2365⟩,⟨(R u127 Z3164 127),Z6727,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4292,(R Z7681 u44 44),(R u79 Z556 79)⟩,⟨Z1754,(R Z5082 u78 78),Z1754,Z1754⟩,⟨Z2594,Z6013,Z2594,Z2594⟩,⟨(R u127 Z3295 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R Z4500 u112 112),Z7813,(R u20 (R u18 Z878 18) 20)⟩,⟨Z1931,(R Z5336 u112 112),Z1931,Z1931⟩,⟨(R Z2804 u102 102),Z6272,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3578,Z6980,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R (R Z7164 u44 44) u116 116),(R u65 Z115 65)⟩,⟨Z1283,(R Z4797 u72 72),Z1283,Z1283⟩,⟨Z2276,(R Z5569 u106 106),Z2276,Z2276⟩,⟨(R u63 Z3025 63),Z6600,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4104 u76 76),(R (R Z7583 u44 44) u94 94),(R Z349 u72 72)⟩,⟨Z1470,(R (R Z4959 u76 76) u106 106),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5816 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z6764,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4340,(R Z7710 u94 94),(R u79 Z656 79)⟩,⟨Z1791,(R Z5113 u78 78),Z1791,Z1791⟩,⟨(R u20 Z2657 20),Z6056,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3372,(R Z6860 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z978 20),(R Z4616 u102 102),(R Z7845 u44 44),(R u20 Z978 20)⟩,⟨(R u104 Z2004 104),Z5381,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2850 127),(R Z6340 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R Z7011 u44 44),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,Z7058,(R u1 Z9 1)⟩,⟨Z1075,(R Z4696 u112 112),Z1075,Z1075⟩,⟨Z2095,(R Z5413 u112 112),Z2095,Z2095⟩,⟨(R u49 Z2920 49),(R Z6483 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3885,(R (R Z7348 u44 44) u94 94),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1317,(R (R Z4870 u72 72) u102 102),Z1317,Z1317⟩,⟨Z2329,(R Z5649 u112 112),Z2329,Z2329⟩,⟨(R Z3094 u44 44),Z6672,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4166 u78 78),(R Z7627 u116 116),(R u65 Z449 65)⟩,⟨Z1520,(R (R Z5026 u76 76) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R Z5863 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),(R Z6790 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4404,Z7747,(R u15 Z730 15)⟩,⟨Z1853,(R (R Z5173 u78 78) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2743 113),Z6124,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,Z6891,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,Z7108,(R u65 Z32 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4738 u72 72) u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2142,(R Z5481 u106 106),Z2142,Z2142⟩,⟨Z2961,(R Z6527 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R Z4012 u72 72),(R Z7392 u116 116),(R u65 Z238 65)⟩,⟨Z1376,(R (R Z4906 u76 76) u78 78),Z1376,Z1376⟩,⟨Z2353,(R Z5779 u112 112),Z2353,Z2353⟩,⟨Z3124,(R Z6707 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4266,(R Z7655 u44 44),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5051 u76 76) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),(R Z5987 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),Z6823,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4458,(R Z7782 u44 44),(R (R u79 Z757 79) u95 95)⟩,⟨Z1894,(R Z5320 u106 106),Z1894,Z1894⟩,⟨Z2778,(R Z6160 u116 116),Z2778,Z2778⟩,⟨Z3524,(R Z6941 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R Z7134 u116 116),(R u65 Z66 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2215,(R Z5544 u106 106),Z2215,Z2215⟩,⟨Z3002,Z6571,Z3002,Z3002⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4059 u76 76),(R Z7458 u116 116),(R (R Z298 u78 78) u102 102)⟩,⟨(R u20 Z1409 20),(R Z4942 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2369,(R Z5802 u102 102),Z2369,Z2369⟩,⟨Z3177,Z6732,Z3177,Z3177⟩⟩,⟨⟨Z579,(R Z4300 u112 112),(R Z7688 u94 94),Z579⟩,⟨(R Z1762 u106 106),(R Z5087 u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2598 49),(R Z6020 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z922 20),(R Z4564 u106 106),Z7817,(R u20 Z922 20)⟩,⟨Z1941,Z5342,Z1941,Z1941⟩,⟨(R u63 Z2811 63),(R Z6284 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R (R Z6987 u44 44) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,Z7168,(R u65 Z126 65)⟩,⟨Z1288,(R Z4816 u72 72),Z1288,Z1288⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5577 u112 112),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3045 127),(R Z6612 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4112 u76 76),Z7588,(R Z375 u40 40)⟩,⟨Z1492,(R (R Z4970 u76 76) u102 102),Z1492,Z1492⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5820 u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3208,Z6769,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R (R (R Z7724 u44 44) u94 94) u116 116),(R u79 Z660 79)⟩,⟨Z1808,(R (R Z5131 u78 78) u106 106),Z1808,Z1808⟩,⟨(R u20 Z2665 20),Z6067,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3392,Z6870,Z3392,Z3392⟩⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z4632,(R Z7849 u116 116),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u104 Z2013 104),(R Z5385 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2860,Z6412,Z2860,Z2860⟩,⟨Z3647,Z7015,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7065 u116 116),(R u65 Z20 65)⟩,⟨(R u18 Z1083 18),(R Z4710 u112 112),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2104,(R Z5424 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2929 49),(R Z6499 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3978 u72 72) u78 78),(R Z7357 u44 44),(R u1 Z206 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4875 u72 72) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2340,(R Z5690 u106 106),Z2340,Z2340⟩,⟨Z3100,(R (R Z6680 u44 44) u116 116),Z3100,Z3100⟩⟩,⟨⟨Z460,(R (R Z4176 u78 78) u112 112),(R Z7639 u94 94),Z460⟩,⟨(R Z1526 u32 32),(R (R Z5032 u76 76) u112 112),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2532 113),(R Z5871 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),Z6808,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4411,Z7758,(R u15 Z735 15)⟩,⟨(R u104 Z1862 104),(R (R Z5177 u78 78) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2753,Z6132,Z2753,Z2753⟩,⟨Z3463,Z6899,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7115 u116 116),(R u1 Z37 1)⟩,⟨(R Z1150 u24 24),(R (R Z4743 u72 72) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,(R Z5491 u106 106),Z2146,Z2146⟩,⟨Z2977,Z6540,Z2977,Z2977⟩⟩,⟨⟨Z261,(R Z4028 u72 72),Z7413,Z261⟩,⟨(R Z1389 u95 95),(R (R (R Z4912 u76 76) u78 78) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2357,(R Z5790 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3137 63),Z6716,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4276,Z7665,Z512⟩,⟨Z1712,(R Z5055 u76 76),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5995,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3266 63),Z6827,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4476,Z7804,(R u15 Z762 15)⟩,⟨Z1912,Z5327,Z1912,Z1912⟩,⟨Z2788,Z6243,Z2788,Z2788⟩,⟨Z3542,Z6963,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3816,Z7148,Z88⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R Z4785 u72 72),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2223,(R Z5554 u102 102),Z2223,Z2223⟩,⟨(R Z3012 u106 106),(R Z6583 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4068 u76 76),(R Z7482 u44 44),(R u15 Z305 15)⟩,⟨Z1424,(R Z4946 u76 76),Z1424,Z1424⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z5807 u102 102) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3186,(R Z6737 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z589 u44 44),Z4310,(R (R Z7694 u94 94) u116 116),(R Z589 u44 44)⟩,⟨Z1773,(R Z5102 u78 78),Z1773,Z1773⟩,⟨(R u113 Z2634 113),Z6028,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3322,Z6846,Z3322,Z3322⟩⟩,⟨⟨(R Z964 u84 84),Z4584,(R Z7836 u44 44),(R Z964 u84 84)⟩,⟨(R Z1946 u40 40),Z5350,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2826 63),(R Z6308 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3604,Z6993,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3861,(R Z7296 u94 94),(R u20 Z147 20)⟩,⟨Z1295,(R Z4821 u72 72),Z1295,Z1295⟩,⟨Z2300,(R Z5583 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3056 127),(R Z6620 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4132 u78 78),Z7593,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z4975 u76 76) u112 112),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5838 u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3215,(R Z6774 u44 44),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4358,(R Z7728 u94 94),Z688⟩,⟨Z1815,(R (R Z5157 u78 78) u102 102),Z1815,Z1815⟩,⟨Z2700,Z6079,Z2700,Z2700⟩,⟨Z3397,(R Z6874 u44 44),Z3397,Z3397⟩⟩,⟨⟨Z1023,(R Z4652 u106 106),Z1023,Z1023⟩,⟨(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R Z5389 u102 102),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6440 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3661,Z7026,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R Z7096 u94 94),(R u65 Z24 65)⟩,⟨(R u18 Z1093 18),(R Z4718 u112 112),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2109,Z5430,Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R Z6512 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3990 u72 72),Z7361,(R u1 Z213 1)⟩,⟨Z1341,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1341,Z1341⟩,⟨Z2344,(R (R Z5757 u102 102) u112 112),Z2344,Z2344⟩,⟨Z3110,(R Z6688 u44 44),Z3110,Z3110⟩⟩,⟨⟨Z474,(R Z4186 u78 78),Z7643,Z474⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2536 113),Z5955,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3248 127),Z6814,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4432,(R Z7762 u44 44),(R u79 Z742 79)⟩,⟨Z1874,(R Z5186 u78 78),Z1874,Z1874⟩,⟨Z2765,Z6140,Z2765,Z2765⟩,⟨Z3491,(R Z6921 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3762,(R (R Z7123 u44 44) u94 94),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1156 88),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2156,(R Z5512 u102 102),Z2156,Z2156⟩,⟨Z2986,(R Z6552 u44 44),Z2986,Z2986⟩⟩,⟨⟨Z270,(R Z4038 u72 72),(R Z7431 u116 116),Z270⟩,⟨Z1394,(R (R Z4916 u76 76) u78 78),Z1394,Z1394⟩,⟨Z2361,(R Z5794 u102 102),Z2361,Z2361⟩,⟨(R u127 Z3153 127),Z6722,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4284,Z7677,(R u15 Z531 15)⟩,⟨Z1733,(R Z5078 u78 78),Z1733,Z1733⟩,⟨(R u113 Z2572 113),Z6007,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),(R Z6831 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4488 u106 106),(R (R Z7809 u44 44) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z5332,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),Z6255,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3559,Z6974,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,Z7159,(R u1 Z100 1)⟩,⟨(R Z1260 u17 17),(R Z4791 u72 72),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2237,(R Z5558 u102 102),Z2237,Z2237⟩,⟨(R Z3016 u106 106),(R Z6591 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4086 u76 76) u102 102),(R Z7573 u44 44),(R u15 Z318 15)⟩,⟨Z1447,(R Z4950 u76 76),Z1447,Z1447⟩,⟨Z2401,(R (R Z5812 u102 102) u112 112),Z2401,Z2401⟩,⟨Z3194,Z6744,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R Z7706 u94 94),(R u15 Z621 15)⟩,⟨Z1786,(R Z5109 u78 78),Z1786,Z1786⟩,⟨Z2652,Z6040,Z2652,Z2652⟩,⟨Z3326,Z6854,Z3326,Z3326⟩⟩,⟨⟨Z969,(R Z4604 u102 102),(R Z7840 u116 116),Z969⟩,⟨Z1990,(R Z5373 u102 102),Z1990,Z1990⟩,⟨(R u127 Z2841 127),Z6328,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,Z6999,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,Z3875,Z7322,Z159⟩,⟨(R u18 Z1299 18),(R Z4825 u72 72),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2312,(R (R Z5618 u102 102) u106 106),Z2312,Z2312⟩,⟨(R u127 Z3063 127),(R Z6655 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4140 u78 78),(R Z7609 u116 116),(R u1 Z415 1)⟩,⟨Z1506,(R Z4988 u76 76),Z1506,Z1506⟩,⟨(R u49 Z2514 49),(R Z5844 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3225 u94 94),Z6778,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,Z4366,(R Z7736 u44 44),Z693⟩,⟨Z1822,(R (R (R Z5161 u78 78) u102 102) u112 112),Z1822,Z1822⟩,⟨(R u49 Z2713 49),Z6087,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3418,(R Z6878 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z1048 u17 17),(R Z4663 u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R Z5397 u106 106),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112)⟩,⟨(R u88 Z2889 88),Z6455,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3668,(R Z7030 u44 44),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R Z7035 u116 116),(R u1 Z4 1)⟩,⟨Z1071,(R Z4678 u112 112),Z1071,Z1071⟩,⟨Z2089,(R Z5404 u112 112),Z2089,Z2089⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6475 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3882,(R Z7340 u116 116),(R (R Z190 u72 72) u84 84)⟩,⟨(R u18 Z1306 18),(R (R Z4864 u72 72) u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2326,(R Z5635 u106 106),Z2326,Z2326⟩,⟨Z3086,(R Z6664 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R Z4160 u78 78),(R Z7623 u44 44),(R u65 Z441 65)⟩,⟨Z1517,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2525 113),(R Z5851 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),Z6785,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4392,Z7744,(R u15 Z726 15)⟩,⟨Z1846,(R Z5166 u78 78),Z1846,Z1846⟩,⟨(R u113 Z2733 113),Z6108,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3437,Z6883,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,Z7105,(R u65 Z29 65)⟩,⟨(R u88 Z1106 88),(R (R Z4735 u72 72) u76 76),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2134 u106 106),(R (R Z5474 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z6521 u94 94) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4000 u72 72),(R (R Z7389 u44 44) u116 116),(R u65 Z232 65)⟩,⟨Z1370,(R Z4897 u72 72),Z1370,Z1370⟩,⟨Z2350,(R Z5771 u106 106),Z2350,Z2350⟩,⟨(R Z3121 u116 116),Z6700,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z484,Z4260,(R Z7649 u116 116),Z484⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5043 u76 76) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z5983,Z2541,Z2541⟩,⟨(R u127 Z3254 127),Z6819,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4452,(R Z7767 u116 116),(R u79 Z750 79)⟩,⟨Z1886,Z5317,Z1886,Z1886⟩,⟨Z2775,Z6155,Z2775,Z2775⟩,⟨Z3517,Z6931,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,Z7131,(R u65 Z62 65)⟩,⟨Z1167,(R (R Z4754 u72 72) u78 78),Z1167,Z1167⟩,⟨(R Z2210 u44 44),(R Z5523 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2992,Z6563,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4051 u76 76) u78 78),Z7444,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u20 Z1403 20),(R Z4938 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2366,(R (R Z5799 u102 102) u106 106),Z2366,Z2366⟩,⟨(R u127 Z3165 127),(R Z6728 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4294,(R Z7682 u116 116),(R u79 Z557 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5084 u78 78) u112 112),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2595 49),Z6015,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6837 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z4502,Z7814,(R u20 (R u18 Z879 18) 20)⟩,⟨Z1932,Z5337,Z1932,Z1932⟩,⟨(R Z2805 u102 102),(R Z6276 u44 44),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3579,(R Z6982 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R Z7165 u44 44),(R u65 Z116 65)⟩,⟨Z1285,(R Z4798 u72 72),Z1285,Z1285⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5571 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3031 63),Z6607,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z354,(R (R Z4106 u76 76) u112 112),(R (R Z7585 u94 94) u116 116),Z354⟩,⟨Z1471,(R Z4966 u76 76),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,Z6766,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R Z4342 u106 106),(R (R Z7720 u94 94) u116 116),(R u79 Z657 79)⟩,⟨Z1796,(R (R Z5118 u78 78) u102 102),Z1796,Z1796⟩,⟨(R u20 Z2660 20),(R Z6059 u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3375,Z6861,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z979 20),(R Z4620 u102 102),(R (R Z7846 u44 44) u116 116),(R u20 Z979 20)⟩,⟨(R u104 Z2006 104),(R Z5382 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2852 127),Z6343,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,Z7012,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,Z7062,(R u1 Z12 1)⟩,⟨Z1076,Z4698,Z1076,Z1076⟩,⟨Z2096,Z5417,Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R Z6484 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,Z3886,(R (R Z7350 u94 94) u116 116),Z194⟩,⟨Z1318,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1318,Z1318⟩,⟨Z2330,(R (R Z5673 u102 102) u106 106),Z2330,Z2330⟩,⟨(R Z3095 u44 44),(R Z6675 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4168 u78 78),(R Z7630 u116 116),(R u65 Z450 65)⟩,⟨(R Z1521 u32 32),(R (R Z5027 u76 76) u102 102),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u113 Z2529 113),(R Z5864 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),Z6791,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4406 u112 112),(R Z7754 u44 44),(R u15 Z731 15)⟩,⟨(R u104 Z1855 104),(R (R (R Z5174 u78 78) u106 106) u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2744 113),(R Z6127 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,Z7112,(R u65 Z34 65)⟩,⟨Z1129,(R (R Z4739 u72 72) u76 76),Z1129,Z1129⟩,⟨Z2143,(R Z5488 u106 106),Z2143,Z2143⟩,⟨Z2965,Z6535,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4014 u72 72) u102 102),Z7394,(R u65 Z239 65)⟩,⟨Z1377,(R (R Z4907 u76 76) u78 78),Z1377,Z1377⟩,⟨Z2354,(R Z5785 u112 112),Z2354,Z2354⟩,⟨(R u63 Z3127 63),(R Z6708 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4268,(R Z7657 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5052 u76 76) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5988 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3260 127),(R Z6824 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,Z4460,(R (R Z7788 u44 44) u116 116),Z758⟩,⟨Z1896,(R Z5323 u112 112),Z1896,Z1896⟩,⟨Z2779,Z6163,Z2779,Z2779⟩,⟨Z3525,(R Z6943 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,Z7135,(R u65 Z68 65)⟩,⟨(R u88 Z1212 88),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2217,Z5548,Z2217,Z2217⟩,⟨Z3004,Z6572,Z3004,Z3004⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4060 u76 76),(R Z7474 u44 44),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1410,(R (R Z4943 u76 76) u102 102),Z1410,Z1410⟩,⟨Z2372,(R (R Z5803 u102 102) u112 112),Z2372,Z2372⟩,⟨Z3182,Z6733,Z3182,Z3182⟩⟩,⟨⟨Z586,Z4306,(R Z7689 u94 94),Z586⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5088 u78 78),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2610 49),Z6023,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z6843 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z926 20),Z4568,(R Z7833 u44 44),(R u20 Z926 20)⟩,⟨Z1942,(R Z5343 u102 102),Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z6287,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R Z6988 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7169,(R u65 Z128 65)⟩,⟨(R u18 Z1290 18),(R (R Z4817 u72 72) u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5578,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3049 127),Z6615,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4118 u76 76),Z7589,(R (R Z376 u24 24) u40 40)⟩,⟨Z1493,(R (R Z4972 u76 76) u106 106),Z1493,Z1493⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5824 u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3209,Z6770,Z3209,Z3209⟩⟩,⟨⟨(R Z669 u78 78),Z4352,(R (R Z7725 u44 44) u94 94),(R Z669 u78 78)⟩,⟨Z1812,(R (R Z5148 u78 78) u102 102),Z1812,Z1812⟩,⟨(R u20 Z2666 20),Z6068,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3393,(R Z6871 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R Z4636 u112 112),(R Z7850 u116 116),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2029,(R (R Z5386 u102 102) u112 112),Z2029,Z2029⟩,⟨Z2870,Z6416,Z2870,Z2870⟩,⟨Z3649,(R Z7022 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7067,(R u65 Z21 65)⟩,⟨Z1084,(R Z4712 u112 112),Z1084,Z1084⟩,⟨Z2105,(R Z5427 u112 112),Z2105,Z2105⟩,⟨(R u49 Z2930 49),(R Z6500 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3980 u72 72) u78 78),Z7358,(R u1 Z207 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4879 u72 72) u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2341,(R Z5698 u112 112),Z2341,Z2341⟩,⟨Z3101,(R Z6683 u44 44),Z3101,Z3101⟩⟩,⟨⟨Z470,(R Z4178 u78 78),(R (R Z7640 u94 94) u116 116),Z470⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5035 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z5882,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3242 63),Z6810,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4419,(R Z7759 u44 44),(R u15 Z737 15)⟩,⟨(R Z1868 u116 116),(R Z5178 u78 78),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2755,Z6135,Z2755,Z2755⟩,⟨Z3465,Z6917,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3759,Z7117,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1151 u24 24),(R (R (R Z4744 u72 72) u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,(R Z5492 u106 106),Z2153,Z2153⟩,⟨Z2978,Z6547,Z2978,Z2978⟩⟩,⟨⟨Z262,(R Z4032 u72 72),(R Z7420 u116 116),Z262⟩,⟨(R Z1390 u95 95),(R (R Z4913 u76 76) u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2358,(R Z5791 u102 102),Z2358,Z2358⟩,⟨(R u63 Z3140 63),Z6719,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4278 u102 102),(R Z7673 u44 44),(R u15 Z518 15)⟩,⟨Z1723,(R Z5073 u78 78),Z1723,Z1723⟩,⟨(R u49 Z2549 49),Z5996,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),Z6828,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4478 u102 102),(R Z7805 u116 116),(R u15 Z763 15)⟩,⟨(R Z1918 u102 102),Z5328,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,Z6244,Z2790,Z2790⟩,⟨Z3543,(R Z6968 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R Z7149 u116 116),(R u1 Z90 1)⟩,⟨Z1235,(R Z4786 u72 72),Z1235,Z1235⟩,⟨Z2225,(R (R Z5555 u102 102) u112 112),Z2225,Z2225⟩,⟨Z3013,(R Z6584 u44 44),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z308 15),(R Z4072 u76 76),(R Z7486 u116 116),(R u15 Z308 15)⟩,⟨(R u96 Z1427 96),(R Z4947 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z5808 u102 102),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3188,Z6738,Z3188,Z3188⟩⟩,⟨⟨(R Z590 u44 44),Z4314,(R Z7695 u94 94),(R Z590 u44 44)⟩,⟨Z1782,(R Z5105 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6031,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3323,Z6847,Z3323,Z3323⟩⟩,⟨⟨(R Z965 u84 84),(R Z4592 u102 102),(R Z7837 u116 116),(R Z965 u84 84)⟩,⟨(R Z1948 u40 40),Z5351,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2834 127),Z6311,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,(R Z6996 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3863,Z7297,(R u20 Z149 20)⟩,⟨(R u18 Z1296 18),(R (R Z4822 u72 72) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2302,Z5584,Z2302,Z2302⟩,⟨(R u127 Z3057 127),Z6623,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4134 u78 78),(R Z7594 u116 116),Z406⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z4976 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2509 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3217,Z6775,Z3217,Z3217⟩⟩,⟨⟨Z689,Z4360,(R (R Z7730 u94 94) u116 116),Z689⟩,⟨Z1817,(R (R (R Z5158 u78 78) u102 102) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6080,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,(R (R Z6875 u44 44) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z1025,(R Z4656 u106 106),Z1025,Z1025⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z5390 u106 106),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6443,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3663,(R Z7027 u44 44),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,Z7097,(R u65 Z25 65)⟩,⟨(R u18 Z1094 18),Z4722,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2121,(R Z5436 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R (R Z6515 u44 44) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3992 u72 72),(R Z7374 u116 116),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z4886 u72 72) u106 106),Z1343,Z1343⟩,⟨Z2345,(R Z5758 u102 102),Z2345,Z2345⟩,⟨Z3113,(R Z6691 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z475,(R Z4188 u78 78),Z7644,Z475⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5039 u76 76) u106 106),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2537 113),Z5956,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R Z6815 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4436 u102 102),(R Z7763 u116 116),(R u79 Z743 79)⟩,⟨Z1875,(R (R Z5188 u78 78) u112 112),Z1875,Z1875⟩,⟨Z2767,Z6147,Z2767,Z2767⟩,⟨Z3493,Z6922,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R (R Z7125 u94 94) u116 116),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),(R (R Z4748 u72 72) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2159 u44 44),(R Z5514 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2988,Z6555,Z2988,Z2988⟩⟩,⟨⟨Z271,(R Z4040 u72 72),(R Z7434 u94 94),Z271⟩,⟨(R u20 Z1396 20),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2362,(R Z5795 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3154 127),Z6723,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4287 u106 106),(R Z7678 u44 44),(R u79 Z550 79)⟩,⟨Z1735,(R (R Z5079 u78 78) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2573 113),Z6008,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),(R Z6833 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4492,(R Z7810 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5333 u106 106),Z1923,Z1923⟩,⟨Z2801,Z6256,Z2801,Z2801⟩,⟨Z3560,(R Z6977 u44 44),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R Z7160 u116 116),(R u1 Z101 1)⟩,⟨Z1262,(R (R Z4792 u72 72) u106 106),Z1262,Z1262⟩,⟨Z2238,Z5561,Z2238,Z2238⟩,⟨(R Z3017 u106 106),(R Z6592 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4088 u76 76) u102 102),(R Z7575 u116 116),(R u15 Z320 15)⟩,⟨Z1452,(R Z4951 u76 76),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5813 u102 102) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,(R Z6745 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4324,(R (R Z7707 u44 44) u94 94),(R u15 Z622 15)⟩,⟨Z1787,(R Z5110 u78 78),Z1787,Z1787⟩,⟨Z2653,Z6043,Z2653,Z2653⟩,⟨Z3327,Z6855,Z3327,Z3327⟩⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R (R Z4606 u102 102) u112 112),(R Z7841 u116 116),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1993,(R Z5378 u112 112),Z1993,Z1993⟩,⟨(R u127 Z2846 127),(R Z6331 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,Z7000,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3878,(R Z7329 u116 116),(R u20 Z160 20)⟩,⟨Z1300,(R (R Z4831 u72 72) u106 106),Z1300,Z1300⟩,⟨Z2313,(R (R Z5621 u102 102) u112 112),Z2313,Z2313⟩,⟨Z3068,(R Z6656 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R Z4142 u78 78),Z7610,(R u1 Z426 1)⟩,⟨Z1507,(R Z4989 u76 76),Z1507,Z1507⟩,⟨(R u49 Z2515 49),(R Z5846 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3226 u94 94),Z6781,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,Z4372,(R Z7738 u116 116),Z694⟩,⟨Z1828,(R (R Z5162 u78 78) u102 102),Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R Z6091 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3420,Z6879,Z3420,Z3420⟩⟩,⟨⟨Z1059,(R Z4664 u106 106),Z1059,Z1059⟩,⟨Z2083,(R (R Z5399 u106 106) u112 112),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6456,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3670,(R Z7031 u116 116),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,Z7036,(R u1 Z5 1)⟩,⟨Z1072,(R Z4680 u112 112),Z1072,Z1072⟩,⟨Z2090,(R Z5408 u112 112),Z2090,Z2090⟩,⟨Z2912,(R Z6476 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3883,Z7341,(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,(R (R Z4868 u72 72) u102 102),Z1307,Z1307⟩,⟨Z2327,(R Z5637 u106 106),Z2327,Z2327⟩,⟨(R Z3092 u44 44),Z6667,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4163 u78 78) u106 106),(R (R Z7624 u44 44) u116 116),(R u65 Z446 65)⟩,⟨Z1518,(R (R Z5024 u76 76) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R Z5852 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),(R Z6788 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4396 u106 106),(R Z7745 u116 116),(R u15 Z727 15)⟩,⟨(R u104 Z1849 104),(R (R Z5168 u78 78) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2738 113),Z6112,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,Z7106,(R u65 Z30 65)⟩,⟨Z1112,(R (R Z4736 u72 72) u76 76),Z1112,Z1112⟩,⟨Z2135,(R (R Z5477 u102 102) u112 112),Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4002 u72 72),(R Z7390 u44 44),(R u65 Z233 65)⟩,⟨Z1371,(R (R Z4900 u72 72) u112 112),Z1371,Z1371⟩,⟨Z2351,Z5774,Z2351,Z2351⟩,⟨(R Z3122 u116 116),(R Z6703 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4262,Z7650,(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5047 u76 76) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z5984,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3255 127),Z6820,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4454 u112 112),Z7768,(R u79 Z751 79)⟩,⟨Z1892,(R Z5318 u102 102),Z1892,Z1892⟩,⟨Z2776,Z6156,Z2776,Z2776⟩,⟨Z3521,(R Z6935 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R Z7132 u44 44),(R u65 Z63 65)⟩,⟨Z1171,(R (R Z4758 u72 72) u78 78),Z1171,Z1171⟩,⟨(R Z2212 u44 44),Z5529,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2995,Z6564,Z2995,Z2995⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4052 u76 76) u78 78),(R Z7450 u116 116),(R (R Z296 u72 72) u102 102)⟩,⟨Z1404,(R Z4939 u76 76),Z1404,Z1404⟩,⟨Z2367,(R (R Z5800 u102 102) u106 106),Z2367,Z2367⟩,⟨(R u127 Z3166 127),Z6729,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4296,Z7683,(R Z562 u76 76)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5085 u78 78),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2596 49),Z6016,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6838 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4504,(R Z7815 u116 116),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1933,Z5338,Z1933,Z1933⟩,⟨Z2806,Z6280,Z2806,Z2806⟩,⟨Z3589,(R Z6984 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R Z7166 u44 44),(R u65 Z117 65)⟩,⟨Z1286,(R (R Z4806 u72 72) u106 106),Z1286,Z1286⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5573 u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3036 63),Z6608,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z364,(R (R Z4108 u76 76) u112 112),(R Z7586 u94 94),Z364⟩,⟨Z1490,(R Z4967 u76 76),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5818 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,Z6767,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4344 u106 106),(R Z7722 u94 94),(R u79 Z658 79)⟩,⟨Z1797,(R (R Z5120 u78 78) u106 106),Z1797,Z1797⟩,⟨(R u20 Z2662 20),Z6063,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3378,Z6862,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z980 20),(R Z4624 u106 106),(R (R Z7847 u44 44) u116 116),(R u20 Z980 20)⟩,⟨(R u104 Z2007 104),(R (R Z5383 u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2855,Z6344,Z2855,Z2855⟩,⟨Z3644,(R Z7013 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3699,(R Z7063 u44 44),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1081 18),Z4700,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2099,Z5418,Z2099,Z2099⟩,⟨(R u49 Z2926 49),(R Z6495 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3974 u72 72) u76 76),(R Z7351 u94 94),(R u1 Z200 1)⟩,⟨Z1324,(R (R Z4873 u72 72) u102 102),Z1324,Z1324⟩,⟨Z2338,(R (R Z5676 u102 102) u112 112),Z2338,Z2338⟩,⟨(R Z3096 u44 44),(R Z6676 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4172 u78 78),(R Z7631 u116 116),(R u65 Z452 65)⟩,⟨(R Z1522 u32 32),(R (R Z5028 u76 76) u102 102),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2530 113),Z5868,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),Z6806,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4408 u112 112),Z7755,(R u15 Z732 15)⟩,⟨(R u104 Z1857 104),(R (R Z5175 u78 78) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),(R Z6128 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,(R Z6896 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3749,(R Z7113 u44 44),Z35⟩,⟨Z1142,(R (R Z4741 u72 72) u76 76),Z1142,Z1142⟩,⟨Z2144,(R Z5489 u106 106),Z2144,Z2144⟩,⟨Z2966,Z6536,Z2966,Z2966⟩⟩,⟨⟨Z247,(R (R Z4016 u72 72) u102 102),(R Z7395 u116 116),Z247⟩,⟨Z1382,(R (R Z4908 u76 76) u78 78),Z1382,Z1382⟩,⟨Z2355,Z5787,Z2355,Z2355⟩,⟨(R u63 Z3128 63),Z6713,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4274,(R Z7662 u44 44),(R (R Z510 u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5053 u76 76) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z5991,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6825,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4466,(R Z7794 u116 116),(R u15 Z759 15)⟩,⟨Z1897,Z5325,Z1897,Z1897⟩,⟨Z2781,Z6164,Z2781,Z2781⟩,⟨Z3536,Z6944,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,Z7136,(R u65 Z70 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z4766 u72 72) u78 78),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2218,(R (R Z5552 u102 102) u106 106),Z2218,Z2218⟩,⟨Z3006,Z6579,Z3006,Z3006⟩⟩,⟨⟨Z300,(R Z4062 u76 76),(R (R Z7480 u44 44) u116 116),Z300⟩,⟨(R u20 Z1414 20),(R Z4944 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z5804 u102 102),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3183,Z6735,Z3183,Z3183⟩⟩,⟨⟨(R Z587 u44 44),Z4307,(R (R Z7692 u44 44) u94 94),(R Z587 u44 44)⟩,⟨Z1765,(R (R Z5093 u78 78) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6024,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z6844,Z3320,Z3320⟩⟩,⟨⟨Z960,Z4572,(R (R Z7834 u44 44) u116 116),Z960⟩,⟨Z1943,(R Z5345 u106 106),Z1943,Z1943⟩,⟨(R u63 Z2815 63),Z6288,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3601,(R (R Z6989 u94 94) u116 116),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z7170 u116 116),(R u65 Z130 65)⟩,⟨(R u18 Z1293 18),(R (R Z4819 u72 72) u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5581 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3050 127),Z6616,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4126 u78 78),Z7591,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z4973 u76 76),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2477 u44 44),(R Z5828 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3211,Z6771,Z3211,Z3211⟩⟩,⟨⟨Z676,(R Z4354 u112 112),(R (R Z7726 u44 44) u94 94),Z676⟩,⟨Z1813,(R (R Z5150 u78 78) u106 106),Z1813,Z1813⟩,⟨(R u20 Z2667 20),Z6071,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3394,Z6872,Z3394,Z3394⟩⟩,⟨⟨(R u20 Z990 20),Z4640,(R Z7852 u116 116),(R u20 Z990 20)⟩,⟨(R u104 Z2062 104),(R Z5387 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2880 u40 40),(R Z6432 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3651,Z7023,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7069,(R u65 Z22 65)⟩,⟨Z1085,(R Z4714 u112 112),Z1085,Z1085⟩,⟨Z2107,Z5428,Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R Z6503 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3986 u72 72),(R Z7359 u116 116),(R u1 Z211 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4883 u72 72) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2342,(R (R Z5754 u102 102) u106 106),Z2342,Z2342⟩,⟨Z3107,(R Z6684 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z471,(R Z4180 u78 78),(R Z7641 u94 94),Z471⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5036 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z5914,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),Z6812,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4420,(R (R Z7760 u44 44) u116 116),(R u15 Z739 15)⟩,⟨Z1871,(R (R Z5179 u78 78) u112 112),Z1871,Z1871⟩,⟨Z2756,Z6136,Z2756,Z2756⟩,⟨Z3467,Z6919,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7118 u94 94),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),(R (R Z4745 u72 72) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R Z5493 u106 106),Z2154,Z2154⟩,⟨Z2981,Z6548,Z2981,Z2981⟩⟩,⟨⟨Z263,(R (R Z4034 u72 72) u112 112),Z7426,Z263⟩,⟨(R Z1392 u95 95),(R (R (R Z4914 u76 76) u78 78) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2359,(R (R Z5792 u102 102) u112 112),Z2359,Z2359⟩,⟨(R u127 Z3151 127),(R Z6720 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4279 u102 102),Z7674,(R u15 Z519 15)⟩,⟨Z1729,(R Z5074 u78 78),Z1729,Z1729⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5999,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3269 63),(R Z6829 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4480 u102 102),Z7806,(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),Z5330,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2794,Z6248,Z2794,Z2794⟩,⟨Z3553,(R Z6971 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7150,(R u1 Z91 1)⟩,⟨Z1236,(R Z4789 u72 72),Z1236,Z1236⟩,⟨Z2229,(R Z5556 u102 102),Z2229,Z2229⟩,⟨(R Z3014 u106 106),Z6587,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4076 u76 76),(R Z7487 u116 116),(R u15 Z309 15)⟩,⟨(R u96 Z1433 96),(R (R Z4948 u76 76) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z5810 u102 102),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3189,Z6742,Z3189,Z3189⟩⟩,⟨⟨(R Z591 u44 44),Z4318,(R Z7696 u94 94),(R Z591 u44 44)⟩,⟨Z1783,(R (R Z5106 u78 78) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6032,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R Z6851 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4596 u102 102) u106 106),Z7838,(R Z966 u84 84)⟩,⟨(R Z1950 u40 40),(R Z5354 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2837 127),Z6312,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,Z6997,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3866,(R Z7304 u116 116),(R u20 Z153 20)⟩,⟨(R u18 Z1297 18),(R Z4823 u72 72),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2303,Z5585,Z2303,Z2303⟩,⟨(R u127 Z3061 127),Z6624,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4136 u78 78),(R Z7607 u44 44),(R u1 Z408 1)⟩,⟨(R Z1499 u95 95),(R Z4977 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2510 49),(R Z5840 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,(R Z6776 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z690,Z4362,(R (R Z7731 u94 94) u116 116),Z690⟩,⟨Z1818,(R (R Z5159 u78 78) u102 102),Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R Z6083 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3412,(R Z6876 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R Z1045 u17 17),(R (R Z4658 u106 106) u112 112),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R Z5393 u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6448,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3665,(R (R Z7028 u44 44) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,Z7101,(R u65 Z26 65)⟩,⟨(R u18 Z1095 18),Z4724,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2130 u106 106),Z5441,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z6516 u44 44) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3994 u72 72),(R Z7385 u116 116),(R u65 Z225 65)⟩,⟨Z1364,(R (R Z4888 u72 72) u106 106),Z1364,Z1364⟩,⟨Z2347,(R Z5760 u102 102),Z2347,Z2347⟩,⟨Z3116,(R Z6692 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z478,Z4254,Z7646,Z478⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5040 u76 76) u106 106),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2538 113),Z5959,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),Z6816,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4440,Z7764,(R u79 Z744 79)⟩,⟨Z1879,(R (R Z5189 u78 78) u112 112),Z1879,Z1879⟩,⟨Z2768,Z6148,Z2768,Z2768⟩,⟨Z3495,(R Z6927 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3764,(R Z7126 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1159 88),(R (R Z4749 u72 72) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2162 u44 44),(R Z5517 u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2989,Z6556,Z2989,Z2989⟩⟩,⟨⟨Z272,(R Z4044 u72 72),(R (R Z7439 u44 44) u94 94),Z272⟩,⟨Z1397,(R (R Z4918 u76 76) u78 78),Z1397,Z1397⟩,⟨Z2363,(R (R Z5796 u102 102) u106 106),Z2363,Z2363⟩,⟨(R u127 Z3162 127),Z6725,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4288 u106 106),(R (R Z7679 u44 44) u116 116),(R u79 Z551 79)⟩,⟨Z1736,(R Z5080 u78 78),Z1736,Z1736⟩,⟨(R u113 Z2575 113),(R Z6011 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3292 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4496,(R Z7811 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,Z5334,Z1929,Z1929⟩,⟨(R Z2802 u102 102),Z6260,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3572,Z6978,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,Z7162,(R u1 Z103 1)⟩,⟨Z1264,(R (R Z4795 u72 72) u112 112),Z1264,Z1264⟩,⟨Z2240,(R Z5562 u112 112),Z2240,Z2240⟩,⟨Z3018,Z6595,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R Z4092 u76 76),Z7577,(R u79 Z341 79)⟩,⟨Z1455,(R Z4952 u76 76),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5814 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z6746,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z633 15),Z4332,(R Z7708 u94 94),(R u15 Z633 15)⟩,⟨Z1788,(R (R Z5111 u78 78) u112 112),Z1788,Z1788⟩,⟨(R u20 Z2654 20),Z6051,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3335,Z6857,Z3335,Z3335⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R (R Z4608 u102 102) u112 112),(R (R Z7843 u44 44) u116 116),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z2001 u40 40),Z5379,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6332 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R Z7006 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3879,(R Z7332 u94 94),(R u20 Z161 20)⟩,⟨(R u18 Z1302 18),(R (R Z4842 u72 72) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2317,(R Z5623 u102 102),Z2317,Z2317⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4144 u78 78),(R Z7618 u44 44),(R u65 Z434 65)⟩,⟨Z1508,(R Z4999 u76 76),Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R (R Z5847 u106 106) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),(R Z6782 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,Z4374,Z7739,Z695⟩,⟨Z1834,(R (R Z5163 u78 78) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R Z6092 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3432,Z6880,Z3432,Z3432⟩⟩,⟨⟨Z1063,(R Z4668 u106 106),Z1063,Z1063⟩,⟨Z2084,(R Z5400 u106 106),Z2084,Z2084⟩,⟨(R u104 Z2899 104),Z6459,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3672,Z7032,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,Z7055,(R u1 Z8 1)⟩,⟨Z1074,Z4684,Z1074,Z1074⟩,⟨Z2093,(R Z5412 u112 112),Z2093,Z2093⟩,⟨(R u49 Z2917 49),Z6479,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3884,(R Z7343 u94 94),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u18 Z1308 18),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2328,(R Z5643 u112 112),Z2328,Z2328⟩,⟨Z3093,Z6668,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4164 u78 78) u106 106),(R Z7626 u44 44),(R u65 Z447 65)⟩,⟨Z1519,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R Z5853 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),Z6789,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4400,Z7746,(R u15 Z728 15)⟩,⟨(R u104 Z1851 104),(R (R Z5172 u78 78) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2739 113),Z6120,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R Z7107 u94 94),(R u65 Z31 65)⟩,⟨(R u88 Z1118 88),(R (R Z4737 u72 72) u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2141,(R Z5478 u102 102),Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4004 u72 72),(R Z7391 u44 44),(R u65 Z237 65)⟩,⟨Z1375,(R (R Z4905 u76 76) u78 78),Z1375,Z1375⟩,⟨Z2352,(R Z5775 u112 112),Z2352,Z2352⟩,⟨(R Z3123 u116 116),(R Z6704 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4264,Z7651,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R Z5985 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z6821,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4456 u112 112),(R Z7773 u116 116),(R u79 Z753 79)⟩,⟨Z1893,Z5319,Z1893,Z1893⟩,⟨Z2777,(R Z6159 u116 116),Z2777,Z2777⟩,⟨Z3522,Z6936,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,Z7133,(R u65 Z65 65)⟩,⟨(R Z1181 u95 95),(R (R (R Z4759 u72 72) u78 78) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2214 u44 44),Z5530,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2998,Z6568,Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4058 u76 76),Z7452,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u20 Z1408 20),(R Z4940 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2368,(R (R Z5801 u102 102) u106 106),Z2368,Z2368⟩,⟨Z3175,Z6730,Z3175,Z3175⟩⟩,⟨⟨Z573,(R Z4298 u112 112),(R Z7685 u116 116),Z573⟩,⟨(R Z1761 u102 102),(R Z5086 u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6019 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z6840,Z3317,Z3317⟩⟩,⟨⟨Z917,Z4506,(R Z7816 u116 116),Z917⟩,⟨Z1934,Z5339,Z1934,Z1934⟩,⟨(R u63 Z2808 63),(R Z6283 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,(R Z6986 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R Z7167 u116 116),(R u65 Z118 65)⟩,⟨Z1287,(R Z4814 u72 72),Z1287,Z1287⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5574,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3037 63),(R Z6611 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4110 u76 76),(R Z7587 u94 94),(R Z374 u24 24)⟩,⟨Z1491,(R Z4969 u76 76),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5819 u106 106) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,(R Z6768 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4346,(R (R Z7723 u44 44) u94 94),(R u79 Z659 79)⟩,⟨Z1799,(R (R Z5129 u78 78) u102 102),Z1799,Z1799⟩,⟨Z2664,Z6064,Z2664,Z2664⟩,⟨Z3380,(R Z6869 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z4628,(R Z7848 u44 44),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u104 Z2009 104),(R Z5384 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,Z6411,Z2859,Z2859⟩,⟨Z3645,Z7014,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,Z7064,(R u65 Z19 65)⟩,⟨(R u18 Z1082 18),Z4708,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2102,(R Z5422 u102 102),Z2102,Z2102⟩,⟨(R u49 Z2927 49),(R Z6496 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3976 u72 72) u76 76),Z7356,(R u1 Z201 1)⟩,⟨Z1330,(R (R Z4874 u72 72) u102 102),Z1330,Z1330⟩,⟨Z2339,(R (R Z5689 u106 106) u112 112),Z2339,Z2339⟩,⟨(R Z3097 u44 44),(R (R Z6679 u44 44) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z459,(R (R Z4174 u78 78) u112 112),(R (R Z7638 u44 44) u94 94),Z459⟩,⟨Z1525,(R (R Z5029 u76 76) u106 106),Z1525,Z1525⟩,⟨(R u113 Z2531 113),(R Z5870 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3239 63),(R Z6807 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4410,(R Z7756 u116 116),(R u15 Z734 15)⟩,⟨Z1859,(R (R Z5176 u78 78) u106 106),Z1859,Z1859⟩,⟨Z2750,Z6131,Z2750,Z2750⟩,⟨Z3462,(R Z6898 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7114,(R u1 Z36 1)⟩,⟨Z1145,(R (R (R Z4742 u72 72) u76 76) u102 102),Z1145,Z1145⟩,⟨Z2145,(R (R Z5490 u106 106) u112 112),Z2145,Z2145⟩,⟨Z2972,Z6539,Z2972,Z2972⟩⟩,⟨⟨Z259,(R (R Z4024 u72 72) u106 106),(R Z7396 u116 116),Z259⟩,⟨(R Z1388 u95 95),(R (R Z4911 u76 76) u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2356,(R (R Z5789 u102 102) u106 106),Z2356,Z2356⟩,⟨(R u63 Z3136 63),Z6715,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4275,Z7663,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z5992,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R Z6826 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4468,(R Z7803 u44 44),(R u15 Z760 15)⟩,⟨Z1911,Z5326,Z1911,Z1911⟩,⟨Z2783,Z6168,Z2783,Z2783⟩,⟨Z3539,(R Z6960 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3814,(R Z7147 u44 44),(R Z87 u82 82)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z4784 u72 72),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2219,(R Z5553 u102 102),Z2219,Z2219⟩,⟨Z3009,Z6580,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z302 15),(R Z4064 u76 76),(R Z7481 u44 44),(R u15 Z302 15)⟩,⟨(R u96 Z1421 96),(R (R Z4945 u76 76) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R (R Z2396 u78 78) u102 102) u106 106) u112 112),(R Z5806 u102 102),(R (R (R (R Z2396 u78 78) u102 102) u106 106) u112 112),(R (R (R (R Z2396 u78 78) u102 102) u106 106) u112 112)⟩,⟨Z3184,Z6736,Z3184,Z3184⟩⟩,⟨⟨(R Z588 u44 44),Z4308,(R Z7693 u94 94),(R Z588 u44 44)⟩,⟨Z1770,(R (R Z5095 u78 78) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6027,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3321,(R Z6845 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z963,(R Z4576 u112 112),(R Z7835 u44 44),Z963⟩,⟨Z1944,(R Z5348 u112 112),Z1944,Z1944⟩,⟨(R u63 Z2824 63),Z6292,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3602,(R Z6990 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7171 u116 116),Z141⟩,⟨Z1294,(R Z4820 u72 72),Z1294,Z1294⟩,⟨Z2295,(R Z5582 u112 112),Z2295,Z2295⟩,⟨(R u127 Z3051 127),(R Z6619 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4130 u78 78),(R Z7592 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z4974 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2478 u40 40),(R Z5833 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3214,Z6773,Z3214,Z3214⟩⟩,⟨⟨Z682,(R Z4356 u112 112),(R (R Z7727 u94 94) u116 116),Z682⟩,⟨Z1814,(R (R Z5153 u78 78) u112 112),Z1814,Z1814⟩,⟨Z2668,Z6072,Z2668,Z2668⟩,⟨Z3395,Z6873,Z3395,Z3395⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z4644,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5388 u102 102),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6436,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3656,(R Z7024 u116 116),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,Z7072,(R u65 Z23 65)⟩,⟨Z1086,(R Z4716 u112 112),Z1086,Z1086⟩,⟨Z2108,Z5429,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z6511 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3988 u72 72),Z7360,(R u1 Z212 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4884 u72 72) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2343,(R Z5756 u102 102),Z2343,Z2343⟩,⟨Z3109,(R Z6687 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z472,(R Z4182 u78 78),(R Z7642 u94 94),Z472⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5037 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5942 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),(R Z6813 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4424,(R Z7761 u44 44),(R u15 Z741 15)⟩,⟨Z1873,(R (R Z5183 u78 78) u112 112),Z1873,Z1873⟩,⟨Z2762,Z6139,Z2762,Z2762⟩,⟨Z3488,Z6920,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7122 u94 94),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),(R (R Z4746 u72 72) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R Z5505 u112 112),Z2155,Z2155⟩,⟨Z2984,(R Z6551 u44 44),Z2984,Z2984⟩⟩,⟨⟨Z267,(R (R Z4036 u72 72) u112 112),(R Z7429 u44 44),Z267⟩,⟨(R Z1393 u95 95),(R (R Z4915 u76 76) u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2360,(R Z5793 u102 102),Z2360,Z2360⟩,⟨(R u127 Z3152 127),Z6721,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4280 u102 102),(R Z7675 u116 116),(R u15 Z525 15)⟩,⟨Z1730,(R Z5075 u78 78),Z1730,Z1730⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6000,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3270 63),(R Z6830 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4484,(R Z7808 u44 44),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),(R Z5331 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2797,(R Z6252 u94 94),Z2797,Z2797⟩,⟨Z3557,Z6972,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z7158 u44 44),(R u1 Z92 1)⟩,⟨(R Z1259 u17 17),(R (R Z4790 u72 72) u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2236,(R Z5557 u102 102),Z2236,Z2236⟩,⟨(R Z3015 u106 106),Z6588,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4084 u76 76),(R Z7567 u94 94),(R u15 Z315 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4949 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u106 106) u112 112),(R (R Z5811 u102 102) u112 112),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u112 112),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u112 112)⟩,⟨Z3191,(R Z6743 u44 44),Z3191,Z3191⟩⟩,⟨⟨Z618,Z4320,(R (R Z7702 u94 94) u116 116),Z618⟩,⟨Z1785,(R (R Z5108 u78 78) u106 106),Z1785,Z1785⟩,⟨(R Z2645 u116 116),Z6039,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3325,(R Z6853 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z967 u84 84),(R Z4600 u102 102),Z7839,(R Z967 u84 84)⟩,⟨Z1977,(R Z5356 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6316,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z6998 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3874,Z7306,(R u20 Z158 20)⟩,⟨Z1298,(R Z4824 u72 72),Z1298,Z1298⟩,⟨Z2304,Z5586,Z2304,Z2304⟩,⟨(R u127 Z3062 127),Z6628,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4138 u78 78),Z7608,(R u1 Z414 1)⟩,⟨Z1505,(R (R Z4982 u76 76) u102 102),Z1505,Z1505⟩,⟨(R u49 Z2511 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,Z6777,Z3224,Z3224⟩⟩,⟨⟨Z691,Z4364,Z7733,Z691⟩,⟨Z1821,(R (R Z5160 u78 78) u102 102),Z1821,Z1821⟩,⟨(R u49 Z2712 49),(R Z6084 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3417,(R Z6877 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R Z1046 u17 17),(R (R Z4660 u106 106) u112 112),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),Z5395,(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨(R u104 Z2888 104),(R Z6452 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3666,(R Z7029 u44 44),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R Z7102 u44 44),(R u65 Z27 65)⟩,⟨Z1096,Z4726,Z1096,Z1096⟩,⟨(R Z2131 u106 106),(R Z5447 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6519 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3996 u72 72),Z7387,(R u65 Z226 65)⟩,⟨Z1366,(R (R Z4890 u72 72) u112 112),Z1366,Z1366⟩,⟨Z2348,(R Z5761 u106 106),Z2348,Z2348⟩,⟨(R Z3118 u116 116),Z6695,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z480,Z4256,(R Z7647 u44 44),Z480⟩,⟨Z1659,(R (R Z5041 u76 76) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2539 113),Z5960,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3251 127),Z6817,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4444 u106 106),Z7765,(R u79 Z747 79)⟩,⟨Z1880,Z5313,Z1880,Z1880⟩,⟨Z2769,(R Z6151 u44 44),Z2769,Z2769⟩,⟨Z3496,(R Z6929 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z7127 u94 94),(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),(R (R Z4750 u72 72) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,Z5518,Z2189,Z2189⟩,⟨Z2990,(R Z6559 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z273,(R Z4046 u72 72),(R (R Z7441 u94 94) u116 116),Z273⟩,⟨Z1398,(R (R Z4920 u76 76) u78 78),Z1398,Z1398⟩,⟨Z2364,(R (R Z5797 u102 102) u106 106),Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R Z6726 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4290,(R Z7680 u44 44),(R u79 Z555 79)⟩,⟨Z1737,(R (R Z5081 u78 78) u106 106),Z1737,Z1737⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6012 u44 44),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6835 u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z4498 u112 112),(R Z7812 u116 116),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1930,Z5335,Z1930,Z1930⟩,⟨(R Z2803 u102 102),Z6264,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3575,(R Z6979 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R Z7163 u44 44),(R u1 Z104 1)⟩,⟨Z1282,(R Z4796 u72 72),Z1282,Z1282⟩,⟨Z2241,(R (R Z5568 u106 106) u112 112),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6596,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4096 u76 76) u106 106),(R Z7578 u94 94),(R u79 Z346 79)⟩,⟨Z1456,(R (R Z4957 u76 76) u102 102),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5815 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z6747,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R Z4336 u102 102),(R (R Z7709 u94 94) u116 116),(R u15 Z634 15)⟩,⟨Z1789,(R Z5112 u78 78),Z1789,Z1789⟩,⟨(R u20 Z2656 20),Z6055,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3341,(R Z6858 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z4612 u102 102),(R Z7844 u44 44),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z2002 u40 40),Z5380,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),Z6336,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,Z7010,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3880,Z7333,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u18 Z1303 18),(R (R Z4859 u72 72) u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2318,(R Z5632 u106 106),Z2318,Z2318⟩,⟨Z3073,Z6660,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),(R Z4152 u78 78),(R Z7620 u116 116),(R u65 Z437 65)⟩,⟨Z1509,(R (R Z5012 u76 76) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2521 49),(R (R Z5849 u106 106) u112 112),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R Z3228 u94 94),Z6783,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z696,Z4376,Z7742,Z696⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5164 u78 78) u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),Z6095,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3434,(R Z6881 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z1064,(R Z4672 u106 106),Z1064,Z1064⟩,⟨Z2086,(R Z5401 u106 106),Z2086,Z2086⟩,⟨(R u88 Z2900 88),Z6460,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3675,Z7033,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31026 ok31026)
