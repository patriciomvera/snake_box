import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s19453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420241642551826022428) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 122609640030264) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 945863679390810168) (lf 1761367) (lf 1761367)) (lf 3391803)) (node (node (lf 13624369291) (lf 9298167911833444024360) (lf 13624369291) (lf 13624369291)) (node (lf 3288719405) (lf 74773770403848) (lf 3288719405) (lf 3288719405)) (lf 1925349) (lf 878296495001272336)) (node (node (lf 1220629) (lf 9298167921729048674362) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 846758097832935444) (lf 138001260109995) (lf 138001260109995)) (lf 16175194347) (lf 16107724912)) (node (node (lf 121508719730837) (lf 1004400583371014164) (lf 121508719730837) (lf 121508719730837)) (node (lf 127007486173319) (lf 1062957271447273508) (lf 127007486173319) (lf 127007486173319)) (lf 1056863) (lf 1080949679992307736))) (node (node (node (lf 1409359877) (lf 954848888547246108) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 122608700686404) (lf 102815948431499) (lf 102815948431499)) (node (lf 138003407855771) (lf 891816087292264508) (lf 138003407855771) (lf 138003407855771)) (lf 3162443)) (node (node (lf 6346382602072256233604) (lf 11543314476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 7453376393276635529224) (lf 3959873587) (lf 3959873587)) (lf 6778560549) (lf 878296495806578716)) (node (node (lf 1237015) (lf 131955220676686) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 81370840170516) (lf 499757) (lf 499757)) (lf 7718199347) (lf 783705503086870544)) (node (node (lf 1319055) (lf 122607492284452) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 7231970447087142141994) (lf 981897982089117834) (lf 981897982089117834)) (lf 3162371) (lf 954857684640038936))) (node (node (node (lf 9597689991) (lf 9298167905236374257692) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 630578718380752904) (lf 59926403964965) (lf 59926403964965)) (lf 68725718556701) (lf 3408225)) (node (node (lf 11745222795) (lf 9298113870836938735660) (lf 11745222795) (lf 11745222795)) (node (lf 4094107685) (lf 1062926485121433612) (lf 4094107685) (lf 4094107685)) (lf 16040960235) (lf 927848737165393964)) (node (node (lf 10330428900450345582600) (lf 9298239993616737894484) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138551150084252) (lf 7748524305053594992660) (lf 138551150084252) (lf 138551150084252)) (lf 8389615675) (lf 7895981161854204739600)) (node (node (lf 6509830173) (lf 129757338239012) (lf 6509830173) (lf 6509830173)) (node (lf 16107962574) (lf 115454224302128) (lf 16107962574) (lf 16107962574)) (lf 3326229) (lf 1135007169977434136))) (node (node (node (lf 92918464454789) (lf 102265856147496) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125901) (lf 882780298319003656) (lf 130303739125901) (lf 130303739125901)) (lf 794719) (lf 3244397)) (node (node (lf 88520417976457) (lf 8265096203806836424750) (lf 88520417976457) (lf 88520417976457)) (node (lf 466985) (lf 6936777489418304241676) (lf 466985) (lf 466985)) (lf 132507057873069) (lf 1135014320695902262)) (node (node (lf 33537050976269) (lf 122604942131212) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 129749620228132) (lf 1630403) (lf 1630403)) (lf 14020102025499227422780) (lf 116557896908816)) (node (node (lf 11745435783) (lf 846774592856358962) (lf 11745435783) (lf 11745435783)) (node (lf 46734814781461) (lf 990900775847247920) (lf 46734814781461) (lf 46734814781461)) (lf 3309861) (lf 1008922871206674456)))) (node (node (node (node (lf 1106053) (lf 8043555121041219354652) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 129755190755384) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134423) (lf 990900775847247928) (lf 14430134423) (lf 14430134423)) (lf 3408193)) (node (node (lf 24740957921293) (lf 7822203208151649861676) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688745) (lf 891787497708126216) (lf 62125695688745) (lf 62125695688745)) (lf 1990887) (lf 981891930814890000)) (node (node (lf 46730922074117) (lf 14630469704) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227824150620029098) (lf 81370840072212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943823) (lf 963886881576763476)) (node (node (lf 8117414157133615939724) (lf 891817739512496148) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575395639430) (lf 115455700910116) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 14093889000144529899614) (lf 837761893560287256))) (node (node (node (lf 2483134469) (lf 113260167282716) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654346) (lf 108864469794886) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9224371956933029609626) (lf 8707755023276515573828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440975)) (node (node (lf 774704907278172292) (lf 1135001672419442732) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 63225878437907) (lf 990866691792273416) (lf 63225878437907) (lf 63225878437907)) (lf 1892455) (lf 954870333855924252)) (node (node (lf 12282159251) (lf 131955623329876) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 990873288056438804) (lf 8389107757) (lf 8389107757)) (lf 16846315731) (lf 6420169578360718196752)) (node (node (lf 1269903) (lf 122608163455012) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 7305793452179133595690) (lf 1695823) (lf 1695823)) (lf 3318163) (lf 1080958476085461016))) (node (node (node (lf 1171591) (lf 94569274638376) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 630578721601978376) (lf 33538393350181) (lf 33538393350181)) (lf 123709890977949) (lf 3514795)) (node (node (lf 13892968591) (lf 8855256906177794457646) (lf 13892968591) (lf 13892968591)) (node (lf 1387141674337452052) (lf 7231889365801174908940) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 16040943819) (lf 1080971124496269356)) (node (node (lf 6107389979) (lf 105012487553032) (lf 6107389979) (lf 6107389979)) (node (lf 4094107697) (lf 93462246801444) (lf 4094107697) (lf 4094107697)) (lf 16980599003) (lf 6715398548333900709904)) (node (node (lf 270353) (lf 882810541734133802) (lf 270353) (lf 270353)) (node (lf 131956429406352) (lf 882808885621522480) (lf 131956429406352) (lf 131956429406352)) (lf 3473689) (lf 123151745351704))) (node (node (node (lf 92368641532038) (lf 1008898681950765096) (lf 92368641532038) (lf 92368641532038)) (node (lf 129753983303820) (lf 765686706665242632) (lf 129753983303820) (lf 129753983303820)) (lf 1827035) (lf 3482023)) (node (node (lf 720655664502898824) (lf 102266795671606) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 1062926485121597452) (lf 1531963) (lf 1531963)) (lf 139104396091565) (lf 1135014320964337722)) (node (node (lf 85835946946058649289785356) (lf 882810539720867852) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940559313576148996) (lf 115454224302116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980599021) (lf 131951059927056)) (node (node (lf 15503646895) (lf 1004418177570586674) (lf 15503646895) (lf 15503646895)) (node (lf 14295916693) (lf 1062964968028782640) (lf 14295916693) (lf 14295916693)) (lf 3309867) (lf 1135024762163740696)))) (node (node (node (node (lf 1138823) (lf 8855220867485170778140) (lf 1138823) (lf 1138823)) (node (lf 1384584) (lf 1004411581171810364) (lf 1384584) (lf 1384584)) (node (lf 1761493) (lf 115455700910136) (lf 1761493) (lf 1761493)) (lf 3522881)) (node (node (lf 9887652997285959254020) (lf 9297942734051098345516) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288703017) (lf 7231970428395444469768) (lf 3288703017) (lf 3288703017)) (lf 1990851) (lf 107213926793240)) (node (node (lf 117108525670547) (lf 1135020364117164104) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 801722100888240148) (lf 1548349) (lf 1548349)) (lf 16040714415) (lf 1008923977362178134)) (node (node (lf 270359) (lf 1004423673115541524) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 882798990016774186) (lf 57729259986953) (lf 57729259986953)) (lf 1958079) (lf 1008898681950502936))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422538) (lf 122609640210514) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 68725987057755) (lf 3162451)) (node (node (lf 1140973575) (lf 119858310889516) (lf 1140973575) (lf 1140973575)) (node (lf 133053122240658) (lf 6936642381429482881036) (lf 133053122240658) (lf 133053122240658)) (lf 1892551) (lf 878296496611885096)) (node (node (lf 14429905047) (lf 123159932829786) (lf 14429905047) (lf 14429905047)) (node (lf 103916399599773) (lf 7453331363877431509012) (lf 103916399599773) (lf 103916399599773)) (lf 1990869) (lf 6420223621556246741008)) (node (node (lf 1564823) (lf 122608834625572) (lf 1564823) (lf 1564823)) (node (lf 13893197967) (lf 1062942977796407338) (lf 13893197967) (lf 13893197967)) (lf 3178765) (lf 1008901980485435416))) (node (node (node (lf 1630343) (lf 783718698971414568) (lf 1630343) (lf 1630343)) (node (lf 59927477755949) (lf 7305577260705321746440) (lf 59927477755949) (lf 59927477755949)) (lf 139103322218653) (lf 3309923)) (node (node (lf 26939175854089) (lf 1135002771931070510) (lf 26939175854089) (lf 26939175854089)) (node (lf 1396180759429439510) (lf 76969572433932) (lf 1396180759429439510) (lf 1396180759429439510)) (lf 15772246187) (lf 954870335063883822)) (node (node (lf 14698127515) (lf 891817738707189768) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253529727008) (lf 93465468026916) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16846250203) (lf 7822203192758487072784)) (node (node (lf 15100813469) (lf 14965735472) (lf 15100813469) (lf 15100813469)) (node (lf 120410819158163) (lf 990895278289027120) (lf 120410819158163) (lf 120410819158163)) (lf 3391773) (lf 14362001432))) (node (node (node (lf 5033517067) (lf 116559507521576) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 765686710423339016) (lf 1433647) (lf 1433647)) (lf 12987084341976450695200) (lf 3449251)) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446281242) (lf 8707709956493916209164) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1080994218402152620) (lf 119859854393416)) (node (node (lf 103914386186389) (lf 1004418175020449804) (lf 103914386186389) (lf 103914386186389)) (node (lf 116561454579844) (lf 882808885621522468) (lf 116561454579844) (lf 116561454579844)) (lf 16980484317) (lf 9298122862643030704144)) (node (node (lf 126455515512966) (lf 1062954527366152242) (lf 126455515512966) (lf 126455515512966)) (node (lf 14832803989) (lf 846774590507515954) (lf 14832803989) (lf 14832803989)) (lf 3522863) (lf 1135039055815114776)))) (node (node (node (node (lf 1597579) (lf 8264979100320919928860) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 1062972120223285308) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794139) (lf 8117450201319434911804) (lf 1794139) (lf 1794139)) (lf 3227973)) (node (node (lf 86321394720901) (lf 7896026213243641315372) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288670225) (lf 7453367386077380771848) (lf 3288670225) (lf 3288670225)) (lf 7047258181) (lf 117660831105048)) (node (node (lf 116558702747794) (lf 1135024762163740744) (lf 116558702747794) (lf 116558702747794)) (node (lf 8389107771) (lf 891794094777827348) (lf 8389107771) (lf 8389107771)) (lf 13577380161132323242032) (lf 1080987068958376032)) (node (node (lf 188431) (lf 105014769303588) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 93465468076074) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1056893) (lf 819749693805658136))) (node (node (node (lf 13221601413) (lf 9298086840443081441308) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 129757338239080) (lf 26941055131661) (lf 26941055131661)) (lf 68725718605853) (lf 3539287)) (node (node (lf 9731956875) (lf 7822347323339725979692) (lf 9731956875) (lf 9731956875)) (node (lf 3825623061) (lf 846753699786424332) (lf 3825623061) (lf 3825623061)) (lf 13282128667113555558440) (lf 878297596391964716)) (node (node (lf 10330320810210796666888) (lf 138554572243056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916332482716) (lf 8707709960891962720276) (lf 103916332482716) (lf 103916332482716)) (lf 138554707312852) (lf 6420241635954756255760)) (node (node (lf 1318945) (lf 122610311200804) (lf 1318945) (lf 1318945)) (node (lf 16175079631) (lf 103358120001584) (lf 16175079631) (lf 16175079631)) (lf 3375377) (lf 12214255640))) (node (node (node (lf 40134926016521) (lf 8855220874082240544808) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403915789) (lf 765686706262540296) (lf 59926403915789) (lf 59926403915789)) (lf 9298167940976811344028) (lf 3228009)) (node (node (lf 10035244966473436872712) (lf 123156980039726) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3825655833) (lf 945832893065068556) (lf 3825655833) (lf 3825655833)) (lf 13429788193594314408036) (lf 878304194132918326)) (node (node (lf 14698111115) (lf 1004384090159480844) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 107756703318052) (lf 581699) (lf 581699)) (lf 2072701) (lf 102264245534736)) (node (node (lf 417827) (lf 12818645040) (lf 417827) (lf 417827)) (node (lf 8929206032956583854226) (lf 945863679390810160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3440927) (lf 16912449560))) (node (node (node (lf 13624254603) (lf 131952670539816) (lf 13624254603) (lf 13624254603)) (node (lf 1360147563759878158) (lf 846751500763267080) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1843361) (lf 3416479)) (node (node (lf 14161207443) (lf 12482838586) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 891789699013197836) (lf 138001394393267) (lf 138001394393267)) (lf 1957999) (lf 13826023502)) (node (node (lf 103914654638229) (lf 105013292859412) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834058006599) (lf 891820483057057828) (lf 47834058006599) (lf 47834058006599)) (lf 1139548160517701820) (lf 10469212184)) (node (node (lf 31339370061861) (lf 107764957872184) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832804037) (lf 990895278289027128) (lf 14832804037) (lf 14832804037)) (lf 3408183) (lf 7822176177757792567324))))) (node (node (node (node (node (lf 548869) (lf 6715389547731715719196) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 122610311200824) (lf 57727112224777) (lf 57727112224777)) (node (lf 12617996332616565440534) (lf 107759119401016) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522875)) (node (node (lf 13624500363) (lf 6715398563727063498796) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688749) (lf 1062924286098276360) (lf 62125695688749) (lf 62125695688749)) (lf 1990885) (lf 878297594512916496)) (node (node (lf 46730922074131) (lf 9298239979323086733370) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109979) (lf 882786895388770324) (lf 138001260109979) (lf 138001260109979)) (lf 16175194343) (lf 954876383787122766)) (node (node (lf 6936696433977169445004) (lf 1004406080929234964) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575865442498) (lf 108858631045156) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1007735) (lf 1134992876326060056))) (node (node (node (lf 2483101701) (lf 1008892084880998428) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 1062957277017636932) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956933029675210) (lf 990895279094595644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293515)) (node (node (lf 702640716170477700) (lf 954857684640268332) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7717969971) (lf 8707754990291166740488) (lf 7717969971) (lf 7717969971)) (lf 1941733) (lf 878297595318222876)) (node (node (lf 3691192343) (lf 117661971955796) (lf 3691192343) (lf 3691192343)) (node (lf 499741) (lf 1062930883168043028) (lf 499741) (lf 499741)) (lf 2056435) (lf 9663873040)) (node (node (lf 1564833) (lf 12818251812) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 7305757423382114566186) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3187075) (lf 963864884028997656))) (node (node (node (lf 10134560903) (lf 9298239962830412316700) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898317) (lf 6936606350433440595976) (lf 33538124898317) (lf 33538124898317)) (lf 12839492374438441811996) (lf 3440993)) (node (node (lf 13892706443) (lf 8265123224305089069100) (lf 13892706443) (lf 13892706443)) (node (lf 4094107669) (lf 765688905688498188) (lf 4094107669) (lf 4094107669)) (lf 16846266603) (lf 954870334929666092)) (node (node (lf 1269787) (lf 9298167937122211463254) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 891794097059708948) (lf 1564859) (lf 1564859)) (lf 8255135803) (lf 8264916043329066860560)) (node (node (lf 2214797329) (lf 105014769352746) (lf 2214797329) (lf 2214797329)) (node (lf 15034073232) (lf 120952453529648) (lf 15034073232) (lf 15034073232)) (lf 3375385) (lf 12482723864))) (node (node (node (lf 79174032212100) (lf 9297996775047603634216) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304812884109) (lf 891787497707962376) (lf 130304812884109) (lf 130304812884109)) (lf 778327) (lf 3342701)) (node (node (lf 9731940489) (lf 8855392014166615818286) (lf 9731940489) (lf 9731940489)) (node (lf 466969) (lf 846753699786588172) (lf 466969) (lf 466969)) (lf 139104127639725) (lf 107214866546746)) (node (node (lf 51129237020685) (lf 105012756152332) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 103358120001572) (lf 1663171) (lf 1663171)) (lf 114852675792889672121417788) (lf 117657408552976)) (node (node (lf 15503581353) (lf 882810542271004722) (lf 15503581353) (lf 15503581353)) (node (lf 51132995510293) (lf 108858631045168) (lf 51132995510293) (lf 51132995510293)) (lf 3326245) (lf 1080980466318344216)))) (node (node (node (node (lf 1138821) (lf 8855211860285916020764) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 129757338239032) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036119) (lf 108858631045176) (lf 14430036119) (lf 14430036119)) (lf 3440961)) (node (node (lf 80999653353768227677749252) (lf 7895990184446622285868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719377) (lf 945830694041878536) (lf 3288719377) (lf 3288719377)) (lf 1892547) (lf 1008913528579162128)) (node (node (lf 5704458261) (lf 15033172040) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029082) (lf 1062930883167944724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943791) (lf 1008922877850550356)) (node (node (lf 8117414155484147122316) (lf 1004411578487455764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 129749620686884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056431) (lf 92363808899096))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064430763) (lf 1062958376529264710) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9224371956382669815962) (lf 1062957271447568452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457359)) (node (node (lf 774704907479523460) (lf 113261241024556) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816619585683) (lf 1062924286098735112) (lf 102816619585683) (lf 102816619585683)) (lf 7047274567) (lf 1008913529384468508)) (node (node (lf 14429642899) (lf 138552693194836) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 81370840236052) (lf 8389107741) (lf 8389107741)) (lf 16846315699) (lf 85771570872336)) (node (node (lf 1564827) (lf 107764957872164) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 882798992432857130) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3211529) (lf 1135001672419213336))) (node (node (node (lf 13355835527) (lf 7822194198753371848744) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 8707493781512778776584) (lf 26941055082509) (lf 26941055082509)) (lf 121510733455517) (lf 3539297)) (node (node (lf 7600842263877932630150) (lf 11677532206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396146674501828630) (lf 7305676342096147333132) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 16040943787) (lf 1135014320024813612)) (node (node (lf 10537361555) (lf 860280996443275272) (lf 10537361555) (lf 10537361555)) (node (lf 8657543217) (lf 846770192460890148) (lf 8657543217) (lf 8657543217)) (lf 16980598971) (lf 6862972500923845558288)) (node (node (lf 6509830161) (lf 105014769811498) (lf 6509830161) (lf 6509830161)) (node (lf 16107962512) (lf 891816085010481200) (lf 16107962512) (lf 16107962512)) (lf 3490073) (lf 138546787188760))) (node (node (node (lf 92368641532036) (lf 1080956277062434856) (lf 92368641532036) (lf 92368641532036)) (node (lf 1062952877763674252) (lf 6936741458422261956616) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1827031) (lf 3506545)) (node (node (lf 5570207763) (lf 954863182198407222) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 7231970430594467725324) (lf 33539064487979) (lf 33539064487979)) (lf 139104127590573) (lf 1597512)) (node (node (lf 85837127663781805736280084) (lf 1004410478438940684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115941660810297348) (lf 120952453529636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980599005) (lf 138548129792016)) (node (node (lf 15503581319) (lf 1004423675128807474) (lf 15503581319) (lf 15503581319)) (node (lf 14295916741) (lf 120953259130928) (lf 14295916741) (lf 14295916741)) (lf 3326251) (lf 1008926169741606936)))) (node (node (node (node (lf 1204359) (lf 9297942725255005323292) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1004418178241675324) (lf 1400875) (lf 1400875)) (node (lf 1843415) (lf 120953259130936) (lf 1843415) (lf 1843415)) (lf 3547567)) (node (node (lf 9887652997286160605188) (lf 6863008545114027376684) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3288702993) (lf 7305757404690416893960) (lf 3288702993) (lf 3288702993)) (lf 1089999768121016514) (lf 13086818328)) (node (node (lf 117108525670533) (lf 1008922871206674504) (lf 117108525670533) (lf 117108525670533)) (node (lf 499771) (lf 81367618945044) (lf 499771) (lf 499771)) (lf 8855513644349823500462) (lf 1080981571400237142)) (node (node (lf 270351) (lf 105013293416468) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 891806189405732906) (lf 57729259970569) (lf 57729259970569)) (lf 137454927200446) (lf 1080956277062172696))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 120959097700444) (lf 1417261) (lf 1417261)) (lf 53332555816989) (lf 3359063)) (node (node (lf 3154255887) (lf 123156845821996) (lf 3154255887) (lf 3154255887)) (node (lf 133053390676114) (lf 765688905285795852) (lf 133053390676114) (lf 133053390676114)) (lf 62129453998121) (lf 11274616867)) (node (node (lf 963870385950048390) (lf 138553095848026) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021037) (lf 7748479269057321205780) (lf 139100906021037) (lf 139100906021037)) (lf 2072805) (lf 756683907067609104)) (node (node (lf 1564815) (lf 111063492804644) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 97860293378096) (lf 16040714439) (lf 16040714439)) (lf 3244301) (lf 1080959575597105176))) (node (node (node (lf 1122313) (lf 95668786282536) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 7748299118475156291592) (lf 59926672416781) (lf 59926672416781)) (lf 139103053717661) (lf 3342691)) (node (node (lf 26939175837705) (lf 113261375242286) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388631) (lf 846753699786522636) (lf 12282388631) (lf 12282388631)) (lf 9224444023324234301610) (lf 1008913530592428078)) (node (node (lf 12550627475) (lf 909832137216704520) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253529661472) (lf 1062942977795899428) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 16846250171) (lf 8855220860888101011472)) (node (node (lf 15100813457) (lf 108864469516336) (lf 15100813457) (lf 15100813457)) (node (lf 8929206034056162730178) (lf 103361072824368) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3440925) (lf 14630469656))) (node (node (node (lf 9597722763) (lf 117659019165736) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 8707628889501600137224) (lf 26941189349391) (lf 26941189349391)) (lf 12987084341976450695200) (lf 3187075)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446215706) (lf 7305793435686459179020) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1135039063399415980) (lf 123158389325896)) (node (node (lf 103914386186381) (lf 1004423672578670604) (lf 103914386186381) (lf 103914386186381)) (node (lf 125357547602052) (lf 891816085010481188) (lf 125357547602052) (lf 125357547602052)) (lf 16980484285) (lf 9298239956233342550032)) (node (node (lf 126456052383878) (lf 1062972119552196658) (lf 126456052383878) (lf 126456052383878)) (node (lf 1745093) (lf 990889780730855474) (lf 1745093) (lf 1745093)) (lf 3391797) (lf 6420223628153316507676)))) (node (node (node (node (lf 1597587) (lf 8855274910680699322396) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 891820491177246788) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133398278219) (lf 882808888037507132) (lf 51133398278219) (lf 51133398278219)) (lf 3293509)) (node (node (lf 95117487743109) (lf 8264961094718503436332) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703081) (lf 7748515291257270468616) (lf 7583703081) (lf 7583703081)) (lf 7047258149) (lf 119859854393368)) (node (node (lf 116558232961156) (lf 1135030259721961544) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124061) (lf 909808493555744788) (lf 4094124061) (lf 4094124061)) (lf 13577380161132323209264) (lf 1135030264486920288)) (node (node (lf 10551960966120767406094) (lf 12818186276) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12175328519691862294538) (lf 1062942977795948586) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8657969249) (lf 94562832187416))) (node (node (node (lf 13221666949) (lf 8265096193911231774748) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 630578717038575624) (lf 59926672416811) (lf 59926672416811)) (lf 68725987057749) (lf 3244381)) (node (node (lf 9731956871) (lf 7896161321232462676012) (lf 9731956871) (lf 9731956871)) (node (lf 4094058533) (lf 882782497342259212) (lf 4094058533) (lf 4094058533)) (lf 7315742795) (lf 878304193461829676)) (node (node (lf 10330428900450345598996) (lf 9298167932724164952142) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138551150198956) (lf 7305793440084505690132) (lf 138551150198956) (lf 138551150198956)) (lf 7986667575) (lf 774698305577123856)) (node (node (lf 2214830105) (lf 12818645028) (lf 2214830105) (lf 2214830105)) (node (lf 15101190289) (lf 107756703383600) (lf 15101190289) (lf 15101190289)) (lf 3440913) (lf 954863182198259736))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723149) (lf 74770012209160) (lf 59927477723149) (lf 59927477723149)) (lf 1135030266232520860) (lf 3309929)) (node (node (lf 10035244966473436856328) (lf 131953073193006) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 3825655849) (lf 990868890009862156) (lf 3825655849) (lf 3825655849)) (lf 13429734148749317144620) (lf 13087719478)) (node (node (lf 14698373275) (lf 105012755988492) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 108856349163556) (lf 614467) (lf 614467)) (lf 68727732019293) (lf 9664266256)) (node (node (lf 3020234789) (lf 14966128688) (lf 3020234789) (lf 3020234789)) (node (lf 1744981) (lf 990899676335603760) (lf 1744981) (lf 1744981)) (lf 3178789) (lf 954876376337989656))) (node (node (node (lf 11476787339) (lf 138549740404776) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 882780298319101960) (lf 11745452175) (lf 11745452175)) (lf 876647) (lf 3383707)) (node (node (lf 12013756563) (lf 1135009369000837178) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 8707754992490189996044) (lf 103916399583387) (lf 103916399583387)) (lf 7584211023) (lf 14228676692)) (node (node (lf 103914654638221) (lf 122605478903828) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 945863679390810148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1056891) (lf 954848888546885656)) (node (node (lf 26940786647049) (lf 122608700391480) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330671253) (lf 103361072824376) (lf 121510330671253) (lf 121510330671253)) (lf 3424567) (lf 8264898035527627112476))))) (node (node (node (node (node (lf 90119) (lf 94568469331996) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 12818645048) (lf 31339370061833) (lf 31339370061833)) (node (lf 12618104422856248573974) (lf 1062957271447273528) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 783720897994670124) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 846751500763332616) (lf 3288719401) (lf 3288719401)) (lf 1876163) (lf 954870333050617872)) (node (node (lf 1946361877) (lf 13825065032) (lf 1946361877) (lf 1946361877)) (node (lf 138001260044443) (lf 945837291111481364) (lf 138001260044443) (lf 138001260044443)) (lf 16175194319) (lf 1008919579315667022)) (node (node (lf 8117288054694580748428) (lf 882810540257738772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 963883583311200390) (lf 1062958370958917668) (lf 963883583311200390) (lf 963883583311200390)) (lf 1007727) (lf 774711497837576216))) (node (node (node (lf 4630585349) (lf 1080949679992668188) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715851) (lf 909835989198389318) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191345281055680184474) (lf 1062952873401057340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3342667)) (node (node (lf 774698310208405636) (lf 1008900880974020652) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7718002739) (lf 909801898499457032) (lf 7718002739) (lf 7718002739)) (lf 15906676933) (lf 878301993364799516)) (node (node (lf 5838675991) (lf 119860995244116) (lf 5838675991) (lf 5838675991)) (node (lf 1024061) (lf 846758097833099284) (lf 1024061) (lf 1024061)) (lf 1990867) (lf 1080943082922508304)) (node (node (lf 1826977) (lf 14965735460) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 846770195413827626) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3219847) (lf 981879282806915096))) (node (node (node (lf 1122439) (lf 6420241649148895789096) (lf 1122439) (lf 1122439)) (node (lf 59927477723179) (lf 7231754255613330292744) (lf 59927477723179) (lf 59927477723179)) (lf 123709890978005) (lf 3473761)) (node (node (lf 11745222791) (lf 9298140892434703007788) (lf 11745222791) (lf 11745222791)) (node (lf 3825508373) (lf 765688906225369100) (lf 3825508373) (lf 3825508373)) (lf 15906726091) (lf 963877534184423468)) (node (node (lf 3959660571) (lf 1004379691844468744) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 8117513229723985657876) (lf 1564855) (lf 1564855)) (lf 16980599027) (lf 8855211853688846254096)) (node (node (lf 270361) (lf 860285396771553322) (lf 270361) (lf 270361)) (node (lf 16107815056) (lf 6979780656) (lf 16107815056) (lf 16107815056)) (lf 3408153) (lf 589848))) (node (node (node (lf 756683911430455428) (lf 11274879016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103365704237196) (lf 74773770305544) (lf 103365704237196) (lf 103365704237196)) (lf 778319) (lf 3375473)) (node (node (lf 10805715085) (lf 8855446057362144362542) (lf 10805715085) (lf 10805715085)) (node (lf 3825541145) (lf 990868890009927692) (lf 3825541145) (lf 3825541145)) (lf 139104396091621) (lf 13087752250)) (node (node (lf 51131384569877) (lf 122604942196748) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 107756703383588) (lf 1728707) (lf 1728707)) (lf 14020088513050138345532) (lf 119856431841296)) (node (node (lf 12282306695) (lf 891817741525762098) (lf 12282306695) (lf 12282306695)) (node (lf 14832804051) (lf 1062958370958917680) (lf 14832804051) (lf 14832804051)) (lf 3424553) (lf 1135023662652096536)))) (node (node (node (node (lf 1204357) (lf 95667980976156) (lf 1204357) (lf 1204357)) (node (lf 10920940896786848227336) (lf 882810542942093372) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 999917328870719638) (lf 1062958370958917688) (lf 999917328870719638) (lf 999917328870719638)) (lf 3473729)) (node (node (lf 9887580933094851559428) (lf 8264925065921484406828) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703087) (lf 990866690986672136) (lf 7583703087) (lf 7583703087)) (lf 1990891) (lf 1080971122617221136)) (node (node (lf 5704491029) (lf 16107044936) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150619963546) (lf 765693303735009300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040911055) (lf 1080980471888609364)) (node (node (lf 8117414157133615890572) (lf 1004413777510744084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 93462246850602) (lf 57729259987013) (lf 57729259987013)) (lf 2056383) (lf 11274616856))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438154) (lf 122609103339594) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1810525) (lf 8117513257211776352326) (lf 1810525) (lf 1810525)) (lf 3490127)) (node (node (lf 1171471) (lf 116559775957036) (lf 1171471) (lf 1171471)) (node (lf 102266796662930) (lf 666609713886167052) (lf 102266796662930) (lf 102266796662930)) (lf 16040911047) (lf 1080971123422527516)) (node (node (lf 12282159239) (lf 123159664394326) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 7231970434992514236436) (lf 8389107741) (lf 8389107741)) (lf 16309182643) (lf 8855139796094808195088)) (node (node (lf 1826971) (lf 122608700391460) (lf 1826971) (lf 1826971)) (node (lf 13893198023) (lf 891806191687614506) (lf 13893198023) (lf 13893198023)) (lf 3293449) (lf 11677319192))) (node (node (node (lf 1237127) (lf 8264916056523206393896) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 6936642379230459625480) (lf 59926672416805) (lf 59926672416805)) (lf 139103053766813) (lf 3162467)) (node (node (lf 1187857) (lf 954858784151896110) (lf 1187857) (lf 1187857)) (node (lf 1396180759429439538) (lf 765688909446594572) (lf 1396180759429439538) (lf 1396180759429439538)) (lf 16846250187) (lf 878304193596047406)) (node (node (lf 10537361547) (lf 105012487651336) (lf 10537361547) (lf 10537361547)) (node (lf 1441184869865881632) (lf 882798990016725028) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 16846315739) (lf 783705504831881232)) (node (node (lf 794657) (lf 122606955855914) (lf 794657) (lf 794657)) (node (lf 50033618231379) (lf 909830483788398640) (lf 50033618231379) (lf 50033618231379)) (lf 3522841) (lf 13825064984))) (node (node (node (lf 2885787659) (lf 1134999473396187176) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 7231889363602151653384) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1827023) (lf 3539313)) (node (node (lf 5570453523) (lf 116560447045686) (lf 5570453523) (lf 5570453523)) (node (lf 11584825526706189451290) (lf 7305757406889440149516) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1135039063399416036) (lf 116561319460936)) (node (node (lf 85837127663781805736230924) (lf 891817738975625228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 6979780644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980598973) (lf 8855391997673941401616)) (node (node (lf 100067236446342) (lf 105015306682418) (lf 100067236446342) (lf 100067236446342)) (node (lf 14295916693) (lf 1062970465587003440) (lf 14295916693) (lf 14295916693)) (lf 3359023) (lf 1135026961187029016)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 1004423675799896124) (lf 32438747504683) (lf 32438747504683)) (node (lf 1843413) (lf 129749620686904) (lf 1843413) (lf 1843413)) (lf 3178821)) (node (node (lf 86321394720907) (lf 100067101294636) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703085) (lf 846751503716155400) (lf 7583703085) (lf 7583703085)) (lf 1876069) (lf 1597464)) (node (node (lf 85771907383428) (lf 1080980466318344264) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124077) (lf 846758097833033748) (lf 4094124077) (lf 4094124077)) (lf 1974385) (lf 1135024766928781398)) (node (node (lf 221207) (lf 122605479460884) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 945849385739485226) (lf 1663051) (lf 1663051)) (lf 8658067569) (lf 1134999473395925016))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 122610311299164) (lf 26941055131685) (lf 26941055131685)) (lf 68725718605909) (lf 3424599)) (node (node (lf 5301739535) (lf 131952938975276) (lf 5301739535) (lf 5301739535)) (node (lf 4094107699) (lf 76969035464716) (lf 4094107699) (lf 4094107699)) (lf 13282160193960349040680) (lf 11274838056)) (node (node (lf 31337759285257) (lf 131956428636256) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 8117414150532183326740) (lf 139100906021021) (lf 139100906021021)) (lf 2072789) (lf 92368640737296)) (node (node (lf 1826959) (lf 122609103093796) (lf 1826959) (lf 1826959)) (node (lf 13893165199) (lf 846774590507466800) (lf 13893165199) (lf 13893165199)) (lf 3293453) (lf 1135002771930857496))) (node (node (node (lf 22541666230281) (lf 7822203205952626606120) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124849165) (lf 8117233999950018412552) (lf 33538124849165) (lf 33538124849165)) (lf 1135030266232520916) (lf 3178857)) (node (node (lf 10035172900632860393480) (lf 116559910174766) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 104465887019158) (lf 882782497342357516) (lf 104465887019158) (lf 104465887019158)) (lf 1941613) (lf 1080971124630487086)) (node (node (lf 14698111123) (lf 105012488110088) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253261226016) (lf 3758489636) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 16846119099) (lf 100065222246416)) (node (node (lf 303139) (lf 111063492804656) (lf 303139) (lf 303139)) (node (lf 8043744303020015894674) (lf 1062952873400696880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3490077) (lf 15033171992))) (node (node (node (lf 10403029131) (lf 119858042454056) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842871013457934) (lf 801715503818473480) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 1585337444088922144) (lf 3219847)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 882782499758440460) (lf 103916399648939) (lf 103916399648939)) (lf 1135037413930598572) (lf 131954482479176)) (node (node (lf 121506572230797) (lf 105012756545548) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 103361072824356) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980353213) (lf 756690501989793816)) (node (node (lf 126456052433030) (lf 105015977410616) (lf 126456052433030) (lf 126456052433030)) (node (lf 14295802005) (lf 97863514652722) (lf 14295802005) (lf 14295802005)) (lf 3424565) (lf 756690504137375772)))) (node (node (node (node (lf 873778601320824964) (lf 9297996768450533867548) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 96218878664843) (lf 1004413780731969604) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003542139091) (lf 8707746011679214305340) (lf 138003542139091) (lf 138003542139091)) (lf 3342661)) (node (node (lf 95118293082253) (lf 102266124582956) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703057) (lf 8117450172732132589576) (lf 7583703057) (lf 7583703057)) (lf 7315693637) (lf 123158389325848)) (node (node (lf 954848892909928580) (lf 116562057658446) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 945837291111579668) (lf 8389107771) (lf 8389107771)) (lf 16175194349) (lf 702640708586242064)) (node (node (lf 1319067) (lf 14965669924) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 846770192461004842) (lf 120410416439435) (lf 120410416439435)) (lf 1056881) (lf 11543085080))) (node (node (node (lf 1105927) (lf 8855392004271011168284) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 6272523563778688778248) (lf 33538124898341) (lf 33538124898341)) (lf 53332555767837) (lf 3318163)) (node (node (lf 11745239183) (lf 8265096202707324796972) (lf 11745239183) (lf 11745239183)) (node (lf 4094058517) (lf 891789696731217932) (lf 4094058517) (lf 4094058517)) (lf 7315742763) (lf 107213927022636)) (node (node (lf 10330428896601853558792) (lf 8855401042256591503444) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138551150198940) (lf 7748515297854340235284) (lf 138551150198940) (lf 138551150198940)) (lf 2056315) (lf 94567664025616)) (node (node (lf 2214830097) (lf 14966128676) (lf 2214830097) (lf 2214830097)) (node (lf 16174932113) (lf 108856349229104) (lf 16174932113) (lf 16174932113)) (lf 3457297) (lf 1008906378532012056))) (node (node (node (lf 79791760605864921497911300) (lf 8264961092519480180776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059277) (lf 74770549080072) (lf 103915460059277) (lf 103915460059277)) (lf 1135028616763703452) (lf 3342697)) (node (node (lf 9731956877) (lf 138550143057966) (lf 9731956877) (lf 9731956877)) (node (lf 3825655833) (lf 76972793659404) (lf 3825655833) (lf 3825655833)) (lf 13429788191944845590572) (lf 954870335600754742)) (node (node (lf 1286173) (lf 122604942032908) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 115454224236580) (lf 680003) (lf 680003)) (lf 14020102025499227553884) (lf 1080943082922901520)) (node (node (lf 88255274378863047984037892) (lf 129757338239024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132995625029) (lf 107759119401008) (lf 51132995625029) (lf 51132995625029)) (lf 3195173) (lf 1008919572671741976))) (node (node (node (lf 13624270987) (lf 8855392010868080934952) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 891787497708060680) (lf 16040452267) (lf 16040452267)) (lf 106994141370981130044981282) (lf 3539327)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 1062926485121990668) (lf 138001394393259) (lf 138001394393259)) (lf 7584210991) (lf 14362894422)) (node (node (lf 121506840682637) (lf 1004396185324437524) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 990899676335603748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1056887) (lf 981870486713761816)) (node (node (lf 57727649128485) (lf 122608834625592) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832803989) (lf 1062952873400696888) (lf 14832803989) (lf 14832803989)) (lf 3522871) (lf 8855193845887406506012))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822194192156302082076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 14966128696) (lf 57728186064937) (lf 57728186064937)) (node (lf 14430134471) (lf 945864778902454328) (lf 14430134471) (lf 14430134471)) (lf 3375425)) (node (node (lf 1155085) (lf 95669054717996) (lf 1155085) (lf 1155085)) (node (lf 26941189333009) (lf 882780298319167496) (lf 26941189333009) (lf 26941189333009)) (lf 1925351) (lf 963877532305375248)) (node (node (lf 46731190542357) (lf 14227767368) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 990873288056274964) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16175194287) (lf 1080977173353726030)) (node (node (lf 8117414157133615939732) (lf 1004410478975811604) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 990907372917112868) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974959) (lf 783718697226534936))) (node (node (node (lf 1409392645) (lf 1134992876326420508) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022219) (lf 1004413780866187334) (lf 129205167022219) (lf 129205167022219)) (node (lf 9224371956933029675162) (lf 7748524331441874059332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359055)) (node (node (lf 774704907479523466) (lf 1080958476085690412) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 63225610002451) (lf 8117513223126915891208) (lf 63225610002451) (lf 63225610002451)) (lf 1876165) (lf 107212853280796)) (node (node (lf 5838921751) (lf 123159530176596) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 945837291111645204) (lf 4094009373) (lf 4094009373)) (lf 1990835) (lf 1134986279256260624)) (node (node (lf 1269911) (lf 105015977410596) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 8707709972986590625834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3227907) (lf 1008900880973791256))) (node (node (node (lf 13355786375) (lf 774711499716657192) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 7305541231908302716936) (lf 59926403964941) (lf 59926403964941)) (lf 139103322218715) (lf 3490145)) (node (node (lf 13892706439) (lf 9298167914032467279916) (lf 13892706439) (lf 13892706439)) (node (lf 4093943829) (lf 6936741460621285212172) (lf 4093943829) (lf 4093943829)) (lf 15906726059) (lf 1008913530458210348)) (node (node (lf 6107144219) (lf 1004384089891045384) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 93461709930532) (lf 1564847) (lf 1564847)) (lf 16980599019) (lf 9297933711458680799248)) (node (node (lf 6509830169) (lf 105014769418282) (lf 6509830169) (lf 6509830169)) (node (lf 131956429406352) (lf 129749620293680) (lf 131956429406352) (lf 131956429406352)) (lf 3424537) (lf 116553870278680))) (node (node (node (lf 92368171745412) (lf 963862685005971496) (lf 92368171745412) (lf 92368171745412)) (node (lf 129754989961386) (lf 1062924286098178056) (lf 129754989961386) (lf 129754989961386)) (lf 1843423) (lf 3457393)) (node (node (lf 10805715081) (lf 9298167915131978907694) (lf 10805715081) (lf 10805715081)) (node (lf 3825541145) (lf 76972793724940) (lf 3825541145) (lf 3825541145)) (lf 132507057823917) (lf 1008913531397734458)) (node (node (lf 51131384569869) (lf 860290892316508172) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910847266882) (lf 108856349229092) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 14020102025498287898684) (lf 123154966773776)) (node (node (lf 15503646889) (lf 1004411580500721714) (lf 15503646889) (lf 15503646889)) (node (lf 1745107) (lf 990907372917112880) (lf 1745107) (lf 1745107)) (lf 3162411) (lf 1008923970718318616)))) (node (node (node (node (lf 1597573) (lf 8264925057125391384604) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 891817742196850748) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15101255893) (lf 111057654333496) (lf 15101255893) (lf 15101255893)) (lf 3506497)) (node (node (lf 9887652990688889487364) (lf 8855220876281263800364) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688721) (lf 74773770469384) (lf 62125695688721) (lf 62125695688721)) (lf 1925315) (lf 107212852920344)) (node (node (lf 83418980732527781374738436) (lf 16912449608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 6936741465019331723284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911023) (lf 981902379597906006)) (node (node (lf 270363) (lf 1004418175557320724) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 846770192460939306) (lf 40136939708425) (lf 40136939708425)) (lf 1958111) (lf 954855485616750616))) (node (node (node (lf 4630814725) (lf 119857237147676) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204810) (lf 115461539561554) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 53332555817045) (lf 1062958370959196230) (lf 53332555817045) (lf 53332555817045)) (lf 3539279)) (node (node (lf 1140973579) (lf 117659287601196) (lf 1140973579) (lf 1140973579)) (node (lf 133053390700723) (lf 666609714423037964) (lf 133053390700723) (lf 133053390700723)) (lf 1958119) (lf 1135014318951071772)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 7305757411287486660628) (lf 68723570745373) (lf 68723570745373)) (lf 2072819) (lf 6346436645261274316816)) (node (node (lf 1237135) (lf 108864469516324) (lf 1237135) (lf 1237135)) (node (lf 16040714443) (lf 8707755008982864412714) (lf 16040714443) (lf 16040714443)) (lf 3326217) (lf 954858784151683096))) (node (node (node (lf 13355901063) (lf 8855211866882985787432) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350157) (lf 7231790284410349322248) (lf 33538393350157) (lf 33538393350157)) (lf 139103322218709) (lf 3228003)) (node (node (lf 26939175854093) (lf 1080959575597318190) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512781245968695318) (lf 8707628891700623392780) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 16846250155) (lf 13087653934)) (node (node (lf 12550643867) (lf 860285394489851912) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253529727024) (lf 891806189405683748) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 16846315707) (lf 95667175669776)) (node (node (lf 10805813393) (lf 105015306240048) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020455122562727954) (lf 945859281344233520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3375389) (lf 14227767320))) (node (node (node (lf 5033271307) (lf 113260972589096) (lf 5033271307) (lf 5033271307)) (node (lf 129754989961356) (lf 7305676339897124077576) (lf 129754989961356) (lf 129754989961356)) (lf 1843297) (lf 3252619)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446281258) (lf 846753702739410956) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 9298240007368016167084) (lf 117660831105096)) (node (node (lf 86322065875085) (lf 1004411577950584844) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554259650) (lf 129749620293668) (lf 125358554259650) (lf 125358554259650)) (lf 139105067180221) (lf 9298113855443775946768)) (node (node (lf 126456052433064) (lf 122607492726834) (lf 126456052433064) (lf 126456052433064)) (node (lf 1810645) (lf 129749620686896) (lf 1810645) (lf 1810645)) (lf 3408175) (lf 1135030259721961496)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 122608163815484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15034138836) (lf 7305793462074738245692) (lf 15034138836) (lf 15034138836)) (lf 3195205)) (node (node (lf 95117487743115) (lf 7822239236948668891180) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 8707709954294892953608) (lf 62125695672337) (lf 62125695672337)) (lf 7315726437) (lf 116561319460888)) (node (node (lf 954848892909928580) (lf 1135023662652096584) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 882786895388868628) (lf 4094124061) (lf 4094124061)) (lf 62129722695729) (lf 1080983770423492698)) (node (node (lf 221199) (lf 1062972117538930708) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 990885382684278826) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8658067553) (lf 783720896249823256))) (node (node (node (lf 10000375941) (lf 7822347314543632957468) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350187) (lf 129755190755432) (lf 33538393350187) (lf 33538393350187)) (lf 51133398294557) (lf 3473751)) (node (node (lf 5301985295) (lf 138550008840236) (lf 5301985295) (lf 5301985295)) (node (lf 3825623077) (lf 76969572335628) (lf 3825623077) (lf 3825623077)) (lf 108807456308923179341512744) (lf 13087604776)) (node (node (lf 84626873552489231146975240) (lf 138553498501216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100905906333) (lf 846758100785922068) (lf 139100905906333) (lf 139100905906333)) (lf 1876181) (lf 8855193839290336739344)) (node (node (lf 8191210140627507527822) (lf 122609640030244) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 1062947375842476080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326221) (lf 100060390408216))) (node (node (node (lf 40133852274697) (lf 8264925063722461151272) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723173) (lf 666607518621007880) (lf 59927477723173) (lf 59927477723173)) (lf 1008927827197329564) (lf 3211625)) (node (node (lf 10035244958226898321416) (lf 117659421818926) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 466999) (lf 891789696731316236) (lf 466999) (lf 466999)) (lf 68727060930605) (lf 1135014320159031342)) (node (node (lf 12550627467) (lf 122604674154504) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 103358119936036) (lf 565315) (lf 565315)) (lf 9298289549712696230074) (lf 8855256889685120040976)) (node (node (lf 352291) (lf 122609640030256) (lf 352291) (lf 352291)) (node (lf 8929188018558074372242) (lf 891820483057057840) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3359007) (lf 16107044888))) (node (node (node (lf 11476770955) (lf 123156577386536) (lf 11476770955) (lf 11476770955)) (node (lf 1360147563827027982) (lf 74770549178376) (lf 1360147563827027982) (lf 1360147563827027982)) (lf 1843421) (lf 3391869)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 8707745985290935238668) (lf 103916399648923) (lf 103916399648923)) (lf 1135039063399366828) (lf 138551552344136)) (node (node (lf 88521223348365) (lf 122604942589964) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1062952873400696868) (lf 1630279) (lf 1630279)) (lf 139104127525053) (lf 774704900767711256)) (node (node (lf 1384489) (lf 103360468844600) (lf 1384489) (lf 1384489)) (node (lf 1745045) (lf 8117414167024857743410) (lf 1745045) (lf 1745045)) (lf 3359031) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 10469572636) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 107764958167108) (lf 129204361732267) (lf 129204361732267)) (node (lf 138003542139083) (lf 8117459208518689669180) (lf 138003542139083) (lf 138003542139083)) (lf 3162439)) (node (node (lf 95118293049477) (lf 7822257251347178405932) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 8707745983091911983112) (lf 1466419) (lf 1466419)) (lf 7315693605) (lf 131954482479128)) (node (node (lf 116558702747780) (lf 123159127523406) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860061) (lf 990873288056373268) (lf 68723570860061) (lf 68723570860061)) (lf 16175186156) (lf 774698303697911824)) (node (node (lf 1319063) (lf 105015306240036) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 93465468141610) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1056865) (lf 927836086473162776))) (node (node (node (lf 4764803079) (lf 9298113862040845713436) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 630578717843881992) (lf 24741897609229) (lf 24741897609229)) (lf 68725987057693) (lf 3375457)) (node (node (lf 13892722831) (lf 8855392013067104190508) (lf 13892722831) (lf 13892722831)) (node (lf 3422855189) (lf 76972793561100) (lf 3422855189) (lf 3422855189)) (lf 7181262891) (lf 13087637548)) (node (node (lf 10330428900450345598984) (lf 8855446078252865290324) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1135011022429847708) (lf 882786897804951572) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 8389615707) (lf 7822194185559232315408)) (node (node (lf 270365) (lf 129755190755364) (lf 270365) (lf 270365)) (node (lf 16175079569) (lf 111055640920112) (lf 16175079569) (lf 16175079569)) (lf 3490065) (lf 1080963973643681816))) (node (node (node (lf 92918464454791) (lf 9297978760649094119464) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884139) (lf 846751500763168776) (lf 130304812884139) (lf 130304812884139)) (lf 1135030266232471708) (lf 3178861)) (node (node (lf 9731956873) (lf 7896161322331974303790) (lf 9731956873) (lf 9731956873)) (node (lf 31339772715033) (lf 1062926485121531916) (lf 31339772715033) (lf 31339772715033)) (lf 139104396091627) (lf 1008913531129298998)) (node (node (lf 51129237069837) (lf 105012756086796) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 6979715108) (lf 1614019) (lf 1614019)) (lf 14020102025499227553852) (lf 1134986279256653840)) (node (node (lf 12282355881) (lf 860290894866645042) (lf 12282355881) (lf 12282355881)) (node (lf 51132995624981) (lf 1062957271447273520) (lf 51132995624981) (lf 51132995624981)) (lf 3227941) (lf 1135020364117164056))) (node (node (node (lf 11476885643) (lf 8855446054063609479208) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 990866690986606600) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892581) (lf 878287698908119056)) (node (node (lf 14161436819) (lf 138550948364346) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 81367081975828) (lf 102816351084699) (lf 102816351084699)) (lf 7449731119) (lf 14631329882)) (node (node (lf 103914386137229) (lf 122605479002132) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 107759119400996) (lf 127008023109831) (lf 127008023109831)) (lf 1056879) (lf 1008892084880637976)) (node (node (lf 31338833158153) (lf 122609103093816) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295802005) (lf 891820483057057848) (lf 14295802005) (lf 14295802005)) (lf 3359035) (lf 9297915703657241051164))))))
set_option maxRecDepth 524288 in
private def p19453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33ae05b83aa99d315542154ce789ce124a672c09b012e0072671c0b507560e4428d4ce1817a337e10d862099bb08c41344cdb808a07c266cc1510851335e258838899ab056c2aa842899a7041c0b54cd1837e332a667cc8b199b183c3238474999716741a94c9b8b7e183a647c0bd0c41322e2cf8352991302f433d4c778c76146a5c3c59f170d31c62a4842898d713ec1bc83aa98af18443364acf959e11d22e5c5cb0c1d2e1e1738c30959f191c335467d817a086c33dc5070c4119e6288862084ef13fc13b456388e2158c33bc6330c8119ce3078647196919c60208043036d19be05a80d88cd3165c21f84708c07180c325466781fe14b415946538b8e04fa328c03718d5193e2518c8a8117091c045464d849e2b3a324c54718ed17a603885e88c7b095c5c3462d86ae326a311c3571911184e25f8c8e86b30d64311417b806205ea1ccc49b18e1085e0eb821686fb0d641be435b86b60e621b4c35706d10d9e1ab836686db0d5c1b6437b86b20dea308c6130c21180e30986028bfb184c2fe45f18c2617c22e6c6130b99175632485d48c0b192431645bf8c9216fa2e5c6490b95178e30285e28b6f18142db45af8c0a16ba2dac63d0b6918ee33486668c5719a431545f58ce217d231ac6710c6918ce33c86768c0319e430045f38cf217ca232c67b08c918c633d86328c4f19ec31345ff8cf617fa2fbc67b0bed1766337863a8b6719bc2d945a78ce6169a230c67308c1175e33986308b1319f42c4447d8c9e11f22d3c64d08f91686329847c88e7194423e419b8bb2066a232c5d70335001e2d3800688c3168400344058382118423986410cf219dc2a0856087f700ec1fd8c568807118c20143cf88c610121d5c46507550e6e1ad839a872f0d6c1cb435d86ba0f3a238c46108e132d60e68cb4960b0d0c582411f88d2047a583c343160d32ce1b28cb298f7167c63d4c7f86c631fa637c04718dd320e1b18c82999300e41b94c53889a314a1dbc46d076d108e234842286e30d7c1b8436f86be0dba1d3c363074d0e861b183a0873f0d8c1cf430f86860c3a184c34306110c1e1a1830687ab0d941ea438986c20e22206c46b08190b561a282d4870f0d841c3438386c20e0a1c2c36107090e8e1b183a2874b0d8c1d243d986ca0f62215c4690855109e2348426884b11a4212442988d210a261fc363187d0e2e1b0838a87a70d941e94c67868a319a1bac03b06e9331e09d8cc58c86171e33885c684ff07b40f984af04fd179633885e48bf719c42fd4cc38a0e147a660c14f030532fe26f84e509250e2e02884b1071532f606280c100390dae1ab836a996b11842cf847096fb2c7c5e8816115b52dee0e68cb4960b152c1844b03960a2dec58183df16f911d623084749977140c2808492997311840e0843d08e132de04e818a996b11842cf847118fa0d4a185c343061517ae30285ea996703d41ec4cb1995a32be02281f287a711a423583d2995b12bc2c94b8784a2096c55a4b078a960c2a582cb87160a0f745834b8787c60f845c343d786ca0f5a655c65b0b5b18f42d64ca9816609da186c3430619329e1a1854b061932960a7818899471344041822e811701b425e808b0b6316c410c4245848a2b3c563823b15e12b3e61a8237159d09165618ad3048a2b7a650c4990971327e287850b092508660eb806d043102263ad881f011222822d8c0030b6132762ca85608bd30d6c25f85e903ae01c410c4c9b893a0db230dc63d0c35170630285c09933121c244855698a312c46284c97821a05aa64ac59906a1324e1ab849d06d132460558592991f01c410b4c8d9166135c49b4c8b892614bc2764c89804a0da2643c46b09ee00740a581b68bdb19ec2f64c858c82174633c85d08157151c2a28492814f029c00580aa990701e41d14c818a9211342bc428989fa0a2428d4c7f80f20e9263ec60f0c8f19243234c7b839a0d5263cc03701e200722a9c3430aa631de28085928ceb11a41a185550b25063629680ff0561062e0c5819d031916ae02e85dd0cea16aa63ac54b0b2531ce10181d498e307f411a81d498df121423f838698db12ec26d4c6b814205bc0bb81b685f70bec0db4c698c321986337866082f705ec07080a098cf04c416a4c6583aa12cc26d4c638a2a0f12630c0e300c5317e29585550565292e1fb8118823f15242134119823e003408c406b80d609341258a4a80d728ec1298a6680d301ac00480688caf0d8c32b4c5d809a07ca62dc0f10229316625d84dc8caf134404183a281e303c407781b68c430d1c13f45e788da14441db43ff87fe179a30fc6730c41168e2d1861e800719cc2f3400180060004311c4ab06f516962d2865686eb0d7c1ba45e9873216a62d485e887ff19cc32f4375894e0ffc1ba45a98b52188a62bc35f06e90dce1af83728b7b19a42de44f7825604bc00e44f389ee12042794c55825a04a400e4c538a9205442134c5180a207ca627c0f30561313602f80610039312e6248ac304b22e6a624c24d049608d45674c47956a2d841238b46988b03cc621c527056131060cf81a7031130fe0a68151074930f600a848b03e907760d081a9031107560ea81dc987730ec36a828b0d191d2e146829d0e9530ee146829d0d0530e6024804d036d30de01b811c986b096c1288245158530ce122825104ae2d1a618c1cd06a1) (ReplayFast.packedGroup 6 0x2714101898504820752230c02f06860d141a381ef03ea07dc0088045129e26140ea82330482369a157c343068a0d1c15782ad0912004c0fa42a586860d14152439586860d141ca435986860d141ac83959b0e278a1accda306860d141c682a59b0e2792049c343068a361c4f6403d807a287c4dd8093054a2552153c07704610a966d18a29071e26ec0178a3713b207ec1268968812700bc51b85911aea07dc28f89d9049a07542f085b50c3618b41ed8345068e01140fa84891b4630f42c681ab054a11dc51983e307ba264c5178033196603d408b8429003a018c0ae8079019a024c4ba42a58b2206cc1e083cb076e03340718db112ea272c151c06d011d00f61538461007a076615b89f8807b00f415b8a08807b076401e802f0952368c4a98a25054a35d41c681f713a900f60178da3054607dc6ba803d12a2168c1c6861506d10a8e6d8802f1b460a8c4a8894b071a09041abc1d50bc2186c1b442a3805e12a46d18345068e01140fa84870b4e07542f085dd0c36169425a851713a60e341b4403d9b460d141a381ed03de35d401e8011090e25444a983a3071a0ea41ac41d9805e0d5c25481d9072a12ec15282a308e6168423e861b0bc6198463283688953368c1a28347095212ac0fa804512a10a962c683430b220d141a382330b4e121c26981f5002208a2151c343068a0a9415188e88b4f0d0c1a38233049a090411589c288c30a9c6d18591068e26ac4a489af137e0e346ba84ab03ee147c4cd8517096e19643308461136612ec46d828109b511866d88999097a08ec26d42a79b460d0c1a283470b5a07dc10181ed03de26ac4d789bf007a004424384a9004a0e4c1188999054e26cc1d183a906b20aa62d186150c450a9e25e835703b20d0c1a2807106d218542d3846105520a9c47445ad9b460d0c2d68a1b135e28ac017839306d218742f181d5057e0aec11982591312283c6c6896c92d325a40ea45ad8b5a36cc4d54985872225a62f0861b0c4516b62558391007e368c2c881b3004636cc51189691b5a17842ee89c90b5a16946d8805d096e0edc63149698686075415f82bb04662614506833904b205fc4b44db39b660e443114db389560e441f9c3f30c2d36c61a183471b5f1344041823093ab07542ee89d50b4a145c25b4dad895609040ea85dd07e7169425c436f894e0fcc1b7435b897e0d6a6d5c74f051a1da26d4c4870745369e11489c49b4b08ac4e24c63819a318a6d1c345068e3686258805103e9367e2628c7e9b3b00440514d9b880e366602383889b2f01c425f839a9b2b129c1b74d9388ee105a1fcc3f906dd364626284ec8ccb199428d4d7f86860d1c6bf4d8f86860d1c6804d8d82fe0ce26c5c4971b13145c26d4d878a4e0aba6c2c6630121360e03680909b03005c08d4d7f80ee08a2650c38d095632826bec4a71af700d41b94d798ae60cea6bbc525196535d61a283471ae701140f64d71864a3252678ccf103a935be29585929a6311dc1e14cbd803a32f46984d6d894e33222b0c621043e078c249453f886214fc2cb81c10cd20cb42b04d6b82b615542134d358b2e34d26b4c0b90176007264dcc9b06a9329e1998ca69acf167c0e5c1cb08e9359629d812705a12f8e5f1838f17b9358e5f78aab03f62e2a0ffc1ff16bd297652e8d6316da07ec5e24d638412080c5aa4a5d94ee2a3c0fe8a5c98f301dc63c4d619ac209641298b5e9ac32b741268abe9abf357c568824d156d357e12c825316a92ba6574824b16dd35765c58bef04962bf2646cc8d1269356e218843f10113566098840c8f0710c43c14d578a7e158a07ec1c7027d03e607e80f9036d23be091812511dd3556005801100cd33d60e38cf49aa7002400880a89aa30714192859905c60d426a7c343029e06da6a6c14f0619352e02b8d129a9308fc4cd4d1196ae2b4c11f8b8e992f05e40784adb85e62b6c1a94c8b842a0c542a1814919160bcc56dc6010c11174e03b85cf898e08b20dec3351a21066e0a78b06828f051c21b8c9681a32c7c0bf8ada819f05140de80d102d2033c069819b0b8e04da068c5d30b9e171c23280d1026d34fe69f81550559351e33c83c49a8b015c09f4d3f831a34fc1574d43899e08ba6a0c13b05e218042e24d3f8a56109a69ec03300c534ee33880629a7318ac32245fd824e17f269bc0f3055934d623885618cee15822fec4630a760a8416785898bfa16222b1c5970ac5057e1b28363084903562de815f01a933ee00981148c5333ec3144ca989fa32a2699c5c70335101621f84049a6308743104d2f843619e606486789a5b023c695c5b70c3934a62d286169a4f16342bc4d25810608b2691c59919da0d52690c0f10235347e01986710039347633b84709a3700d41b84d198b8e182c1aa42ab81e6046a110c2210555345e2ea860e85570aac00e4d15829605346264c878132321a18fc145063d340e0a5814d00390c7e18f8d029a27048c09f45bb8b760362688c14f194d331623a8cc50281343e26e86638b6e198a686c4ff04e934160a78d049a17086c66f81a9194d3426195859906a5341e2cb84709a0b086c66f858b0619340e2a082f29a03131c1154cff839a167c23a4cfd8c66182267dc635079d33e602b80d899ef072c02b8cf588ea331409f4cf380720dc22ddc5c70b7533c62f1861c99df0d44676c5cb027d)) (q (ReplayFast.packedGroup 6 0x12fe32c89ed130d024e24d84bf098e09842f5809309e1260e0178368930306944ac87a5130219644c584a7130d26063d2897b0936260c2538981130d262e32c898a930725ec0d289590f4a260c4c5ccc9130d260e24d8981805e0da430e85e30bd60754126897e87f725141fd896a92ef0b8c4abc13b129b172c1a843d387ce0f4a32cc659071a262a4a3c5b7054506960d289c50b1e119c236851f078123160798114850f00a424d824b03fa07520d2c1a5050e0fc44f848c38726188a404c49b18e519ce24d81d48cbf131c1174577895613661c589b0883707342cf867306a90a1e0d2898d083606d44c3802b0f4a12641c683690c32198430e85b700de021c233846908da0fbc22b84550aee05742ac8997011a12ec14384d88cb311ac2368393070a011c4a3441b88da11ac20d44bf88d611b4255841b8716262a1f5c46b08da12ac1c58a26873711ac236838a867f01140334287819a14541e341a593e2021c3d281a5035a0f6c1fb8991131a0614037839b132e12fc14383eb130e1264015836d0c2a18742db85e30122059c4c1833f04be25f44bf839912f50a1e4c88087034a06b40c28469131e106c32c897b09360a1c4c18167105d0a1e014825f12fa0a1c4bf465988ce11a440488c302ce356c4c18573118917ae0fe897e897f0fdc4bd824b12fd03b620d80ec867f15cc2eb861f07b60cfc1f3898f083617ac07684bf13020bd44be439b80de0f6c3d284970976197c4c783eb130e00ac1b686150c3a186430f85b70cc20e6c4ab86588cbf12ec3d285eb0c3e197c4a6895784b225ea4a6c4bb092e36244bf47ed81e60aca32cc06f0cb11e963d289770fda27c45028957036a28844de84a10f4a25dc01589f107b626544a6836c932b0fbc4f8494d8f4a281c51a8995036a28844bb802b0c3a16dc4a68091139a01bc4f24a0787ee27c2502c3f71329255e3d2897713e2058c1f78a34929b1e944bb81b5144200ac0b18d83047e26f23d2ca0513e20fdc4ca87a5140e04d44a68956940b27c41fb89950f4a281c09a804512ad27e620d8469121127964f28a2c836b163c233846d078606d41e049f587b627c6233846b082d27be0e383e98276171c321847487ab0fa41ea447388fe11ca4f6c4a5199125862b8896087fb15c4233846907fa11521fdc4a507f515de23381a5035a11a422b857703050fe625283f88fdb1fb44de49e588d211b404184d1074d278e2ba845a92c3119c23483ef08a91e964b083ef0f4925864b084690fa61f3c1e683d31461277e67e855e93b70bd419d49d9805e33c41b649d581e6273e29382b287eb00ec1fa811a8fdb092c4ed47eb88621f623bec77d139e1fac21f87ec939f10cc21c87ee8f4b281c51a846708d2273c4ea89bd05820b1415b8a17132a27bc0bf852701e625dc159833105ea273411f87a70f4a10c43d549d5937a275450349cf940e273c4de89d5858a292c4ca49cf940e273c50b82c11379273e5038a3508ce11a42b98337147214d44e7817f12ee26f412c87a70f4a10bc3d049cf939e26524e9c0b71a19273e16289bc836b147c0da81a5094a35ec4e5ccc901d1272619b85788b6726ec1aa40078b66001a4e3c59d069d26ee63b860c92c311ac3e843d588d611a41ea4945928a25da1e9c52507a50f5607a83d4928b25144ae81fd12c125164a289c709320da430b85a51375271e017895c938b11a4236896f898a0e7a2bbc46708d215dc22a494588d611b41c9838d128a25bc4dfc047070926ee235846d194226ce1c5896e935f165c2b3478380a2335a3bec77d0f061dfa4a4cd29096d11f607c847c8bd701bc4a44287897e01b411f839b0c4a17ac2db85e3042e023c14381d49357152421149a3883624924cfc4c704be13d24ccc4c709e1264e26283a2931313441d24985866e09ba4bcc477078125d6037808e92db11540a8845e92d3115422f815108550dee2558391007e0dea4b1c3bb070d256e200841692ab120423f83ad070e00441d14521806e047400b80a886bb005c05240ed81da14841ae49538ae225462518538929f128c26284f489bb12f426e40a3801a005c051494d806231824a5c25903a9252620d839a8cb3024421c8c588c5b017465584b68bbb0a0464545ad895612da2d3c0451a79168629283d6896b0d0c1a384a984de0994263823088fb0f9c1eb4473890e13d2230c0250b5e18741b4403d86de00f4230849b093226aa230ca1f094226ea01ec36f00790d661458844857701140fa42af890e13b2152c62b0c6d024e28a84b6807b024c01e41d987ee14e2049c2af012626ac0ec89e28127368c04989af055e267c4dd838d054a268a15ac52501ea0fb41eb42a586860ae415a8979134e15cc19e833b02ba05fc119825f12b6266401583691a56360a049c343005e024c15d82b7054a0d644fa833b0466097c13181d50bc216d41a1833b04660cf40ae89c71b06258a1cac0090026046a1acc57313e90a960fb8d75140a07f4101894c81270abc6d182a513da024c0fb82031aea253a049c359005e024c0ea4359868608cc6c789c5047a35e44ef40938bba1694650403d807a024c1ac8da306860d141a382a5072a0abc4cf89f1005e1184243847303da07dc23e81d5046609046d2447d83ee12ac2ee85a5096e145c4e7447388c2121c0178343068e00440228231129e) (q (ReplayFast.packedGroup 6 0x280a050c0750141286e4c88031014226442c8858f006205ec69d4043808610323c2ca1b12ca0e343c2825315751fd63c581050fe9286e55e825317091cde14a8736942b0a5450a4a1989ae243a42cc29510b1284614a8a10942f0e4455e4a158502233a507c15b061d27e650789f901152166148828110b1284e02881f093f327e4508c29110d5283e14a808a9417135c43d49eb81160a0e14189eb0ea527e623f897313f227a650589e904762d441c88b4e85070a5c14189eb0e9d28365a982391581282e533823b14b12826129823b1565281e027840b0711281617b82b294070a4c3ae4a01850223923a9c29305021d4a39bc29305221cda4f1c511078127460e983c08117022c45a45c1840a1702045c08b13051e165c58b85071a2e02045c78513c627fc50089d10422038c28b8abf019a14cc253833b06822dfc174815d13ca00ac045827d16a12806108897d17162e141c684a7170127fe171879a93a30b8c4e8478593c60b8c3c240a182e602824fec12319e927ee00489f493f30ecc028838693eb01d40b980a893e7182c2fd8d6493e326cc4f5c511078927a65c589dd14cd2646005899093cf0a343cb49e5851a221a4f1cb6f0a2e2db21bec6150b460df24eec39117091e1614d87848ca707141a889b70c16194c44cc12502462264209889a93af0de41e749d1853a1c7a422c28d053621124e6c13b032a05a24e2c1cd136d27060d780e8937b0e441c98c28937332d463e871c936f167c666871c936b32ac02e49b3851a0a7439c498393062dd41a48b6c9363042c40349ad853a1cf2230c02508c126a614a829110f1269614e829b0e5d1186230805c934722d44cec29b1091260e2408983133926860718a5e933b2ddc1a48b6e932f09f428949839306094411d897f169601dc13e822c932b01dc05249918022018a4c7c19d035203a24c6c0f70561262e07180310149261e0e781829307145c45a4981808e0e1a4a4c94906d125fe4bf8251049e2b024bfcab904a62dda4bec3b318dd25ce240847f12e525ee0e780e892e709f40f88011045911f613e822a87a70f4c23e4561993e15824b8c1c7198925ae2188d5692cb35846ae44058386352a18ec31d080925866ba8cb0896f03ec25b494b8052252a4aec34318e92566015836c928b0cc468248c38942260a10bc247042d069619381a49013008c4044669837e3422309c1c10cd1075e0eb86128e3b167c61845d384c2174a1f6c3ed1aed11a62348c528d33092411a8ba48cb30cec1a0814f061d185e24c88c28b8329740fc820714c9085e03684bd042d0476078811c8b4b00cc08d457780ee01cc310450982a2109a16fc03500c503f602d82df01f913660278384897f069c0cf8184841712b41c3404b809606da102c05314ba07fe102820b03fd12e60e780bb036d12de0d681ab08db35bc159446788da02fc0db43fd838a04ea055c361096202aa1f9c69909250f560df81c9038a1c721cdc3cd086e2d121c5c2a105910dae27d80b50c1e18342df86050c76338c06c41d98a12124a0dac4d70b2a14620d2c29519a1043e03b822e81db32d414d864b0c2231ea075c3110305024e07581b5135a024c16289fa81d703ac0ec8093058a0b0c4d440eb812603ac25c409388ce11ac25f809281d70764100839b01da0e2c1c6849912ba069401389f501d60dac30e85c107aa0b9408743d588ce11a40ae89e312ba058c4dc41d9934a13640ec428785ea0b520ecc0ed07160e3424c81d9005e25944fa836b0c3a178c14389d083b303b44ae838b071a076424c81a5004e27d41f9836a873703b41c5838d09320f4c4b881a5004e27d41b5861d0bc626dc14389d681db0e2c1e980ed073627d401683d513ae0e3424c836b0c2e16940ec846708da081c25b851507810f5607683d314010e6e04983d5128a26da076c38b071a0e6c1fe809301da0fdc4e08a0b056e0b044f9865914310ff61cd84b90aee0ff44e0457787160e342bb895912c226e24acc4691b3e27e44da45778972080426cc1fd13a112e6016838b071a12644fa836b0c2e16940ec84b887fb07f44ee439b87360ff4100820713390ff64e881fd13490e6e1c5838d093207644fa8a07012600b41b586170b4a12dc28b899d058a27421ccc21b194d0e2e1c5846b08da13621c5c577034a024c1cc83f707fa00dc16082b707360e2c0bf80f3023915de16283fc87370e6c508438b88d611b42bb41d9895611ac23683fd03b2024c1fb838b12b1076625583fd058a07624acc4ab034a024c1cc81d9056e0b044f386591421175e29a83408aef0e2c4f344bf87ee105a1fec46b08da0e2c4fe439988d611b44d94367891a120c27a41d988d611b42bb40ed812606943d2846907aa0e644db895d1b3e0dd41fe89b5135a26e424c83dd06ce18542eb80ed03b226821f5c077045907660498527134a07644d4834913390766251857303b10e66049839907d60ff450182b7058227ac50a80f302fe0fee1fb8c3687d7024c0d283fb12e50e663d2849b012606942348399097e367c4a289f9143a00bc1ee836b0c2e16944ff83eb0936080425c494587aa0fdc50082b7058227a4509865981e605fc61b45eb87ba268a25fc94512d50e661ba8093834a1e944ac897b1302265c24d84bf13da261c01783690c2e169430e85e30946024c4be839912fd) (ReplayFast.packedGroup 6 0x12bc0fa42fb8b22163c35e862905f51ce6265822c8e3f27a411a824d17622ebc1c88a728d8b01fc0db416d838205b2360c16f01511afe086877e854b0de415289d68d7b132c11546b983be23d2358c00311311a463c2824b13e113e611d8b4a87d3357c574416b887a05aa048c99d0a0614040018091082a0fa429886c687d3000c4ce80910a06141428086bf09f2104429885350d8a1a4436086b90d7a1ce40e38597111502464ce83e901220efc35884168d870c8c0a346b1882622ca048c3e90d7e1c7c39f87430122042c2098741024a14bc3a382e310050fa600186bf133a1ac428185050a0211bc44884170d860fa434887990a5e1eac16b89b487d31404282850308de105c36183e905c61d12361c1e518ce04c41058a0908190fa623784170f421b0c2938c6705c60fa23a2c59f038e14044db84750c86171c3a2810b07f91d16188858b0b1e048409187530e8a073c3fc8d4c87d31e8444b81c70b3e26dc512812306220c4c192880707d2227c46081cf037a053c4d848918d7e1c7c39f81c70e8614bc3a38597087627fc238474391222672358c6b1145e267435f83bf0e851ac6515899d0a06140435f80030a621ac235ec6bd092528ae237899d0a06140435f800314561afc4ce850303dd28ae0968a091456105a518c5730a711b163628cba8d731ae465d4a2f8d7e0d62445c37908ea34e467547418e820a2c4454975837e0c8c1a846b189261ae414286b09297252c39e48918a06140435f800312ea32ec444c28b0d711cfe444828b0e7d1d1e4488746933b267445a46a186461a82096c2d5025a07c2516c157045928ae5098d588e731b2c249471f8e721c7a277c4c109dd28a626583ea82d706ec23886430c82171c2e8816b0275289e23b8b28933b1afc4f24801851a200244cc4c109e1076628681d88d7f278c20a879d00062264297850b0a1e1afa44cc99d13c611bc45b889911591afe35f8492913307140858d5105c6182c2e3813b03be22624abc2e3038a255a512c2d70a25278e28389e28e8b0b8c3a289c492af0414191895694130d9429684928d231a4424946c18d82124a363c6c709251b0e3618492933b267428388b4940300c403349e7838e041c6638cb890b32e0c1c78b7e8eef21643d0810d0eed25d63408492909b000c278474393ce2132048c0910e85000e29980028ff3353c314c07b0459000e00185070c521fe414088dc8ff318a445b453b82161fe207ec12301f9049e05b81270a7518a60018975077e18a22a0c125143d0bbe2a082ee8c53282414086290006141c3d64629800628242838a010502236229dc3790a7618a2152c2a50755286e148828110a128264ba8003077e2822401c8031aa128263ce88b31403165c0e3847513ff192c3088d5093cf0a1444649b58f4e26ce19289c4936304041f58182935f31245044983808a018a4bac9750006141c39e897d85021d3a4bac2930006141c4a5444d889a33624a5c28b110d224614588908e730a2c3cb409185162232003c00701211cc617a822a8e5f14141e1435986b21cbc14882850e711cbe1ac872f05021cc21acc29905260d620b6c32d02d9224e68e89ae911f0414085883c90b304144d846398c722adc11a8ac48c73092c11c8b488c6f08e455d45898a7616246b246298c520eaa233c0e708cd18ae0e784668b9b10fc19589b8879f048c1bc853b079e18dc31c862b0b9a31ac0c9813e908b0c844e248038b960ff23d4c44708511d4e18988928e8b0c8c401451386462712143c75313661d120c8c19110b22114142888e8007128c001428387260e445bc41418f2e0a343d4408b807e26d42d6400392ea022c001828302820a1c4a582830006120423f851307762802143c2830116000c0a082871297252c108428788de0a0c045800304960934124814108fe084402f81f501c62bc46248287026214dc20b4975852a000a4a6c2ff036d252e13e80e3189122a6699813a8ca7167c67a413d838a0414191894d0279000e00188b48bb703ec0db42178b3633d2001c1411306014c29980030f3627fc454828d0b3a0c9444281df0ca5000e0a084a701160a0c4c180cd03ee085c071897d0bb60a3400145db8a2e30341c68c04842f050410b81df0b6b0b8c16b8798842f0b8c4f340038902125460a8ae7129600a42ed85e1000616d410b8975173e303c13e8d2493d7056c0a983d88b57008c4048391007e16aa141c08b05060f1428887530a2227ac3a2c7450516223a502ca3d15960e4456649f98026018a4f8cafd15ee0e3457d49eb935a312413e875293a32aac615838f185d0d5e017835685070a0c0a0898313e21d14145888f134b00c40f08062930708440a0497381f62812427c1bf065632520cac9d101d1064642c8845109d05064d1808b03b6268c14a8878826f041409b413d8282064409e416b832a05aa0b6c43f0c2632140b647378e6e269442782990e890c762cb831c88fb284c028851104150a1e240847f008a09f423e828703e9022e04589f91436260c4b989eb00be2824240847f04fa11f450a81f505ea319c1c484a70f09286e4fc80e31306286c4fc4a2182a631324b9c08b144225cc5044a238246287a510c08b13f2038c39b49f9842227e23a9c2950ea528365c58a6707262e02504ca091419287e0e28cee943b0a0446d4a03852a)))) (q (q (ReplayFast.packedGroup 6 0x125c5bf4c8b8a5e14cc24947bf85c61efa3aec75d0ed131ee11682290617133c185474998f60c2a390c7490e41097e12f85ce986302fc05c83a295bf212414c873c958b1494618464d898e098408742898966166c1444245862209143268ac48c7b0c4431e824912fd18f631e8b6104aa2b7a642c0910a3d31ee266841f0749146e20f851a92ab25541d683730012002c6d48386946728cc6334c778902123429c4c75801600c466e45ab840616aa5f8c2a117e131ce0498c2a88d711ac2c943d1894613c20aac15507a21092175cb8d17660bac5dc40db839e061a06bc0d70326036a637c58305e1319623f84890a711b16114807b0d89318e34a801c98c3071468c45db868a04a42ed82d498b3340c0c14c579976147a629c017001604522d2c0f10b49312e18184b6824f13fc0934beb97d62ab40b28ad2989320ac495843f124d1d2616c8748988f34b431148938b2e224a61cca130192298a3b6c76d18fa2b3a2bfc15103a211240c3413980ae04e2152c19b029e32940c3803705550486090857d0afe16742cf887910ee21942098873077e0ee439a886f016a0a9261bc5370a62124a61ac3470a1e164a619c1cf013a06220acc1591865142629185250a1130c61b184a3186130ce0aa801c8aa3056c674454d8a9a1544249408181020e92618c4c50925309e297853303b12eae1a28592975313846734a6d8526309a4c4c083131129961de8a6380a2298a1aec00d06b9298661c81f490b32ea45d5839114d90a0e530828310b1298e258838694c32994530838d14c530be17e8d42985b00440f945298a52164a252c4a506e501563e2875b00aa2192615c5230b2530a62a5830e984f07241a9c32906a509de05b8276982b16740cb440583920b7468c8404981f141c5f3c4e90a3d28862718a2097b3072464d80d8959f0a745394289959e0a2256dc1c31a89172e2e58a728edb166c0e5475185c604f23a6c76d0ea10e0e1c185928e4b1d343924a3d856a11a2501c0450039229e0e48a48913f07241a947fd968230b41f18c268e77280c39d829d114d17661908313113d110e2ec84428f4b0f8c5ec460197b62f9c1f08b1e8bdf00ec1b8451b899a0e7a13ac29b09f6146a10ac58b0a3d065e0e68a3c831f0a0418a82150b3a13f40c782750326065c56d418f8bde17b4300860705e6063c665409381261e92316c03f0a2e125c10484ab072218b225dc4bb049a362a3f9c7f3051a1ff2602c96d130e117a5f5c16302ce2c5242bc2e705b61ef2421c31910851e4e3c9885692372fac5f0838d17b5208e48d832b104517760e685dc96f326bc5bc49978996265a58dc4a116351ea62a487a897c713fc675444d8a921132509c4b11425066e19a819a97af2f145d8cbbb071a2ef2021c047008511f6257847c84170ecc1054baf824633b2555c00d0026019a12dc25b15552de66238b79189608fc56f4b9f81c609ba106c20d0bca182a467c7f7062e218238bc7130e2e0f34386425b986a096c55c8241158d096e12c825a90a3214414d8285119d2e6e2528d7a973304fc2e5834c8c33011454045d98bb218625c9c2850536238a472c0bd01d107be25781ee8f270a1414d88e48f0f1e4c146878686b70d6c5394997895e265a5c7c78d17070b7442d4b79988e0904625425b848e096c5a54b459506080c5b04a4986b6332a523cbc517760e4c53b487d80b604fa28cca47071a29221adcc570a3101c6038835a90ab2154146887c9637127424c8b8a960f126c24f84a118552a0625781f084032a041008a5a960b27144934afd96362c7c58b85eb163921fe5418a5b048229a242bc87f051a215a53ecb9917a608f45af486b90d62a0453e838d14f521ae5f1839107262f5a428c851051a21aa57dc27d0e71273629689cc811f12f4123806d1a1e023a560cae715812be65af8b9904822fba57bc9af01212ba65ad824117252b9e6198b9b047a2d82562c243186a2e6a560cb8f17aa09045ab49bb8b3a26ec668492588662492555caf1174e08fc5bb4a738b3a0d521abc4a106ad14662ce8518947b333463d4a39871e2be251bc1cd0b3e333a516cb05145a2c1a4d8c21d012e09a23bfc1cd038a06fc3bf46138b3a287a301c58b02a626c4187431f8c26180c18f4891866e32022c7c5910b1e132c118889100f606da51ac28b11b128ce3338d5891931104669474991921d223b6c29d0516238a3a8c76d051a1d42517c4c109d928ae5928bf1057e2d8a510c4eb09251cfe10880450e7d1576319855c91930a744644a0984220fee01889828147028c1fd4729851a1ca24ffc2a7067a099a4e6c0ff07b11d5e01880628e931d243ab48c9851623223a4c28d0e9127260dd810513991d7614588da8e9b0a744e447258eba0a343a647218e4a0a7414687208e4b1c9414587b293e300246ce49e981460aca4e4c28b119d0fc60c483f1030509e605b827893830e342d649b7898226d625184ec936316442c780f70bb526762c58451139124060ab8a20913316741a8489180fe2072165c1230595207626582309033073c04e80e8870712b41c14813833e2702401c5f30c111fe61898323064a20723d5c31312020cb440c478584d209bc19882308ea7243414688ca82d306fc19189751a2e05a23a3c3230626206a3a2c323064a204a3a1c4c907451d0605f83c08e7f) (ReplayFast.packedGroup 6 0xa3e1af810b051e0b4402b8687079a1a22168ca5314a90a3e1af836106ca22245a0838f167903ae2488485091e122c34b83f30d360f3435340d5801e105400d811b08ee104c2488485091e122c1b2819b0d1e052406a869707e604341cd80eb0d35035620986950c72041414787090dba1a14231813b00ae02b42e48a5501aa22a2147c10508260a3c22382d10e1e31f434342d186ca0e6c37f428f8922121429c4149882a1a3c007801b0236104c34a83650dde1a4c37681250c7204141cd813b0de21b8c2e2844702920c6c2e888c90ded066e23b86eb082a04f637d83bb001e105400d811b0826124424287fd01d7111c29c40b389221214247848b03361b1c379869d135603ac059813d017a0b42059c9ab0de6006428a86950d160f24059805703862b6c54e85c90da616f414780d885a3006428a835f06c2333c43540eb81d61c2c34e89ab00321a5400a800f00a6018c07380e30b3a255c50f86ab06220c4c1f8814f0dcd03ae1ed86f30032006c007836106ca0b443888d590dbe1a7408d840d0246069c0cf81af01d604f4345859d053a101209ec019103216744ab86aa81d71a7400c8695002a003c029806301c6167409e8a1f01d61aaa168c3db12b5066e00c851503360f2454e868c837b0e445ff419b8032145434a8653138a0a3419283230626066c16883c1153a1a8c0de86cc85a31b5c35786e9017a25120cdc0190a2a024466340198a82006402982108033006436d89d9038a1a7c248801900360ac434a86810b8e182c6b882d10642066a168c9d9038a1a042e185f702461a5450f857d05a11a7e34f87008d43073c1f8469f8a821a842838be70422276434a8015001e014c031869f077e26ac38d8cd3064a287a350c01918791a7e4ec805300321a542cf89c513fa25c408286e106261a920cdc6a106261b2c0cd86ba8d1b30ec32946818d2a344a329c695032d150600a8019091607ca0cbc59f032d006600c800f002a019c34a8a5d0d6d045e12e8c2e80331a5400c848f022e08cc0ef822d0a820844071823e8a8308cc54581df0d0225aa18bc6951089045e1b083651ab2150434f86c90d1a0c5c08b86530e0d045e08b87190d2a02fc40c85130d59194e2a0869f0dea0d841b28d590e261a3418b81170e32167c0e2870503be1b5208bc36106ca3564389869500360d7c007841507761bd438687070d4e0de438b811717fd0c5e3898125038a1a541b0836306ca014c09f86f50b8618c43298719082a0eec383837913ae301c2be8717143e15442248447062d194e34a86528d1b150400a800f0d1a018c2a0869f06c20d946ac8713024a1a5451387190b3e33dc37a4a278d3e0d841b28d590d2a006c1af800f082a1bd438686a700ae1c5c543811788920f841ee8117144d150600a800f0422018c108805306c20d946ac8491003600542428019001e2eb429c841518c60d841b28d590d2a1b8438d83250a811b8634a8653138a0c943704a8995120e345474c01871e0e4c6054bad877e329a545c015001e018a353c69506be0d841b28c0718020e3c545469585c61a52341c393175905260a481450de21a9c3418449082d1b461458276815b02b43684c7d886e015c52a468f8036003c08b868e837b2a740de46d9839e027447246a58922006c15886a503361b6233fc38d162d18e60dd81c30cfd08fe31c8b8d16aa08fc568488b8b2e29b463e81ca8e0b13fc445468388961a0a059c0b501661c12370c36106ca049409186e08abb15743204cd38b3e166438d4ccf8da60a3438c4ccd96aa0d5c5dd4cc786c20d8c1e083cb198b02fc1db4bd98b322f62659c37917c530ce27d84fd0e0b1c1454e86d293b3006c00a8019001e318a0d6c1ad0b251c5625089d88a8316644e287110a821a7237cc4a103a91b3e27e84fb0d9e2a7437c46e18dc2356438a41bd839e006c00c848f001e06f4619822d08a6027408d8cb29867006424781bd066a053c619822c888f111c3544aa7881a105a371c36306ca1b8c2a886f093570d841b28123024a1b7c6ac87108d530d8c1b289aa8d1f1aa434786a6889311243414a9d8a220d841b180c9076d2a6e0d3819f030d1a3e347801506be003c33f806300ae22245298a9d07c22952529c3df07ba293a444c35f06ca294c55383e315351ff61af836106ca1bfc37c86fd079a0de43fe468382a2057a340c8890d020a04341496b86be0d8443586ea91130a4c4444703839a0c644b546d186c20d8c05980b50da11b761b083650246049436e45e78192179a36ec6dd1ab21c22368c7030bce1b42658c9cf0cce03ec08f463588fe122462b4403824a171c31a83fd07be100a61cccb110ed304661c86209713081c1a48b7496d330445c4820716d130460fe81f91821330614c876699731104418446788ce01a2650cca110f1119e531878318a204c4509834708ce1e0c6288c6714c6284c33c8aab05fe273a481c4a3120532d629483d899670cc46604cb18fee173443d4cab8ade11ca0e0c43f0382158a653c535082d329626084c30b250abe23f82ae99430a7439a494d8946149429c4903993e124c263862090870b4c4a64781911e04343c0481b8982131c6474317862e206c1958902862f0c5c4214c9b85360a643b44225844a142c647472d8e5a0a2c40847bf85ae1efa58dc52507b12c1e5838b1b1702)) (q (ReplayFast.packedGroup 6 0x18a11bc23704a22d4a2d8c3bd14c6022c5b945ad88160e121afc4991291093e1af8237049e2aca252cb750726297a140c991131508ee0f886cd08e501ee11d823305020fac24085ad0b6201ec6648b70850316b411d85b1046625fc2e7800b094a2dc403dc5ad0b6201ec52f8b750422196a03dc6ff01c608ec11985ad12fe173c03f807b001616c44d386ff16ea039c25281b716e21bf414088ca8dfb0e343848b728b5b08ec11986fd07d612042d8824d0b5a174c54b8211184a286c1c98cc918391bf62d8824b0b5a093457882330476173c00584a515d6290c1088aef0cb70e4c50d45ad8dfe038c119823b049a16c41258af10b9e002c37f86fd15de126c3858a150a2a0ef45318aed0b5a196c30d84a511862baa385c5b10dfe08cc11d85cf001601ec577807f12ce039c25281b715d60e3457687098962281a37fc70904221bfa384c23304761c34119870b04761c244bf470b846608ec385870d80622652385c2330b6208ec126824b15e21c264c885ce847708ec108870b0e1216c45a5823901c62ae2385c23b04221c242d88b4b04720fec55c47098b620d3c11d8211008a038c3ab834e847716c43848b4b0b6208e455c823b16ee1bfc5ba8a1b13da2dc41c989a08e1309342d88235174e0d3c37f8ba5143627b45d0839301c629aa383c695092516c61a485b08e0b128c27a470181c6084237fc23306b116c62d88249046e09441278b4916de174c55b40f381e6007237ec5b103f2081c5ba45b196c608d4126824b173a2ff42e98ae2854716c415146fb839e053c0c246f989f626ea37bc7990f2e1e6c3cf81270f451bd607b81328de70cf425446f195d22f92377c3e91abe2f1a1d3c4cd074d108621081ac8ddb08341aa46eb85820adc5da415782ae054c00e466582be19920b5c10b05c6167c191816a8dd3013402481b688fb11f46088a128dcf00cc21146e598ce368209bc1bf05c604da371c8a1084f286448643a187460e8426684268dc303942e44093836e18e4211404b8126012a256c09309591a76049869c8293024c0a446df8126329236ec09319691b6e04988428daf024c69046c581261b1236ac0931869169604985a48bb7024c2ed446d812611b2294c0930a510e0e04983828da7024c53046cf81262eaa08ec093023912e604984b88d9b024c4ae46cb812635ba364c093192d19c60498d4e8b93024c2e440f9812603e22ddc0930b75194604986708c93024c32845c1812619222c9c09312c115f6049857c8aa7024c2a944238126316a078c09301e108060498592836f024c0db41ff83fe17041004317837e0c8c18b84228d8f024c02583868d8709641ab46c187de14e235dc00919f5090612084dc8d6f0b84171878a8d5f00cc08a46a5838a1a92356c2d711e51aae3b584310ec91aa609289ee8d4f1fac3e94439886624dc4988439106110ce2198835086220ba219c433087e24ca217c42f087a2492217c82f085e20aa246c48d090613c2352c12512ed13e609184f88d4713f400d404f894628c2025c04f00951a7e14a8a488d3b16ec0c2469b8c720612041c08309a208b234bcd9f074a13342bc4695812632b2349c0c700391a3e2f6827989fe09e203ac0750d811a365318a32895b12b42c9400f801e240a345c00f19151a260078a208c6b003c31a4687801e30da2a6c00f0a991a160078c5682b3003c0ac4681801e3162329c00f1405193e0078c868c73003c6814631801e309a313c00f1751088600782208c4b003c48045fd801e34520ecc00f03b117de0078cbc8ba3003c6b44561801e15822e4c00f18f117160078c9e8b77003c68f45b3801e33922c4c00f197d161e0078cba8afb003c6484567801e193a2b2c00f18a913de00784f68a83003c626401d801e0072249c00f0925066e195884f19fa066a168c60b0c0e17ec2ff82d089f307145cc41ad835606b21b1c59906c50a3e194828e89430ccc6854491807a31ca144c1c70511123e0e6876c891700bc37c448583922b3a08bc077022d11260dd88c885f7132c17d444788c616221e9c52507a5108e0df86c2880b2b0c11e8ab487e70c4c16b8bf087e3251c31243cd8056360a1e4c59708e90eae6148338873716645364365838a0b9c00d43638632227a1b0c4f916ed0d7e55c823916950d3e11a824b158d0c5e2e8860906990b4663782ce852f0cdc65b428f8b320a441a7419b8ace15ec2b2415f86f2189c31883ab0b0e275a0a4c51d185504f6250849916bd03ae192883481ab2fac5be40b3885610942a4845e815b326c650401b8b3a16ca00cc01915220e4460d4019871e0e3454a4015838a172c1fe400f801e005434e83170165005600780b300321a542ce8295108a0c840e28c33135625dc524810b09ae1c2c29a871a801f104c05980190d2a006c00a800f082a046c0cd806308ee04f406a80eb051e1a1436e829700ae2b6c05681c30b7504f620a819b08ee104c0a4844906bd035624284910d5214e2059c0b30826105423b813d06be02cc23b80d5002a003c031813d0776105400d811b08261ff437d413d8032167420986950922006c1b183650aa2108c0af82b30a7a069c16a86cf0dfa1b942fe86da81ab02cc20a847708260354224835f027a0b421afc00f0036046c34a83650dde1a4c37686f102160f3459342d1801e006c08d80eb0df6) (q (ReplayFast.packedGroup 6 0x8411989af05f6147a01cc05d04a2000c05c8095013200840b9829300c608441de8233143601ac1488038817308cc010825100060ef412484ef131e204c25c851900ba25ec05c825f042208e450d424984a2000c1de8021012a02640b9821113da00f4031806b80ba286c14882488007094402e82330422150428f80030a02154457b822d001600441b9820b00d6286a2a8c23304a2147c02e8a291aa6082c38f8a1a8a83094428e802104660d0436683388a330e3c655838689df068c0d980e888af223c3c087e287d71ba40f64361839e0612128c05d0df900e601c871e849301741418249046a174c127403987d600e4060c48106e5019634a86d280c7039406e81b680bb0084031805d0c5a13bc644836100ca00c44d78519006619ec0d081a90cf208cc060834080bb13bc031805d09de018c1198a110e6e323c001850b09e2094202ecc8900ba13bc128867914c6115c4f682398a82092c11c83d101660e4452c425189de094228cc507068e15bc100445b85f20b521b0c01106c10d3e3c681050fed01ae03585af0a320e4c51c425381320d3a126c69104a609342b143e588be116c1f2855089df18b42778cc280d7092c129896513ba01aa277c0210ae613ba316c0631351174628385c9868e08020f9c69503e5158e2b18aba8b5f2bcc57a83911489136631b8b4c81672af411c8b4e80c702cc66180630166078c010823309b20cea2a0ca05046a0f4450b8a3a818334c40c24063816615040f1867b0352141c1a380631852330c365858880c702cc2a08211046619ec02480c1034206a46448679068e008403183408aef130c2a7c54f092515060108541016615cc661436180120d82031c75700c60034698869c8ac72af41c68abe8a8302cc283851f09df0084119833b04461c12272c2fd067513662838347098313942be44958876158a214c43313710fee07c83d6871f12b41c3427b84f62cfc52b838f168509ee13d8393071a294213dca4f07222cea0bbc159085102ce0bb80b3042209ec4d243e9899a080213dc70102ee02ce0ef80b307d1094633c8a630e3d0926141824d04a105de24a81e103be078c10881770eae0fea0bbc23302ee09ec12444a596ca2db41c68b66892b08cc0bb81e3017a092222bc67914c60a0c11a824e87f702cc11f4133802e04ca1e8cb5104722afa0bcc6c902f205c4389435f84120d7a14ac12312ad02162a085d101090a4e2c8851e852313dc26c425193a226f454f838d1545093e42c824f0d0629ba127c38d071e29c211bc4f50a8a124a00cc0190e22305a0bbc50f0981036e28f80030a5e161a059c2950f7d02a601e86cb0dbe124a052c29312f9022e059845680f700f40db85650da500860bb8233049e029411b80210cb6022c5b8807b07f61292045c25102ee0294119824f046e008432d807b07f6283203dc02105261d6a02ec2910e190086127807b017a029411b807702ee0d1c119802101b609440544021814a08cc03d8347049e02f411b805d0c9213bc53280e3019a05dc0458a5f16ee2dcc010862d16e9022e052823300f60d1c12780bd046e017432484ef14ca145407180cd02ee09445338b850042022a1a7c1f30c7215940db408b97160824045849519922c1a02ec24f00f602f4052823700ee05dc1a3823300ba0d3c054c0e314be03945ba84a507222dc45b9803901510d3e02e824f00f602f4052823700ee05dc1a3823304a2036e0718a6701ca2e2c506839100722e14054c0a90f060144327405d814a05dc02e8b7716ea145c486405d849e039403d80a5046e08cc508805d01b602641a740db868e02f40f085c903be09f403b80a90c72193c0db81870f061bd41db87491945017612780e3014a05dc1288a67046e01ec1a380e5017a28440f085c909de00845c58209019a298c5c2803f00ba16bc30e80db00722c1c3118b8081b7029411b824f00f60d1c07280bd0b9201dc11980a912f218e406d43618026194a064c4110f050296127807b0466029401880e31316265403985770cf61ac2052c24f13da05dc03d82330192141c2bb832114be2dc45ba84a5004a126410483d1014a029c01b8361046601ec1a385b1898e1bfa1e8c515019a16c21b0c6790cf606a40d08d31030d0326127807b04661ac42bb836109e60f2c1e280a5014e07442288679019200dc54d86710c990d8640d83d082fb0ca4193882682eb05f40ba81b6846f05dc11b83608e330ca4193883e8c93039432444ef82ee2c2c1288b008983000c260868b09dd1b862678200849f05dc03d8347046625fc12784c70dfe1b8238bc39101150d3e14a834e8dc308cc0bb897f049e131c1e8434f864e2092124c34718e6003a0bbc177049a092411a834f174e01ec1258af1046609ec1a380e50e2e192601b86e100ea1ba20bbc24d04920d3c119824b15e208d45d3807b04f60d1c053871700ee19240bb804d0b911c5e59c82c517f91c4e09981b68e2330841c98a928dff1c1c382434f80f61bfc1a784c7068e1c44383c4e5029215a43834711869e1c3e26382330e091c3614987328e1712ac1af46ff869e131c11983d08d3307f40fd8a94869f08d4124807b0cf20d3c37f8a6317461a6428a89ed17421c2601781fd09560e341af46ff80f608cc37f8d4700f51bfe40d884d191d1bf614a8a1c8cb700e44ca45cf8ca2) (ReplayFast.packedGroup 6 0x2e3c4e242918a3a0ef401184e10b920cf41328657055a263c277820107a231cc1f783e705210ab601185c901ce037c19e8265042613546aa8aab149612a425a82ad0ba20f4429e84110a52050c2e987f90c6e150431646378b3e33fc31f86410bfe18cc179855f10c5174e2e988570c5b1eac19e8a2a8ba70cf42e987f9146e17760fc8b888ba71fe44e245c98b82263c27785b18b620f422e0c1cf0a3a0ef46aa8aab0b82163429183d1046a0fbc34e45c1840206b40d885af0b630fbc1fb83608b5f25444a684170912260420645ad82a616ca2c7c3250adf0c8c4204563807a1b5a2aec1cf0d350946128890a86b30d643e44553901e0a143fd407f8c4a01fa2a8c59913be32520cdc7ef0efa066a21ec881065a1fea13cc213064a1d141918279107101d62c3807482ab10b42198155087901fe03f8230887b11bc21e44c18602099225cc0231026163c134448181f21b7221ecc49087610f441a41278fbe1f2c3f487b5024e1f02238c5970aba11c221bcd550a9a0e921d5c15b05270a4c1b3c6350b821a2a0adc03d014b137c38340238046141c1a3851f10361bfa011c03d00460ef41df8a63014a147c31a85010d0e105c39f8c670262356434689cd02b6084417dc0e701be06da052c03d0901008e052802310910b1e141827b058e0062129c50703dd04be37481f081b7201419588b6814b036c1a280a50b8204bc12f851e825f036c052851d0ad21b3a052c023077a04bc17d851f190a14042818a63014a094a17dc0db068a10da11ac1510469094e43588a0825f036c06f812f198607a41b3800e825f07dc30c8cdb08e6147a07ec12f0471036e1df80fd0046094c14280db05f6137c1a386fe84a70efc01182530697065c45942fb84a60eac2cf888c84ab0d045dc40fd81fa008c12983bf116620142e688b681fb0efc07e802304a607dc12a834b050a0eac661847305f50eae44688830f2e221402d89fc85f7073c64480bd185a3174338865e84ab094c3ce81971142071444d88c700b6048c69140fd877e008c07e825385ce0b6c3cc40fd84a6008c38e860b0b8e1e7407e88a084a71e9c44d88c70246166450f805b114903f607e8894849b02dc11d423d8b1615e211ac1ab035a053c11a423b824a04fc0af85c284072fec5b182031509081651b88b282fb0eac1a04159807a1a52052c6871b29008e0528551040a008c26f8159097208cc1df851d02fa3224087854b0b9105f628e89ed0006174c53e825502fa130434a86cd0a9209320bec00302fa08f45c8839314d105f65ac839314b502962a8823a8047056410280a5000608cc2a889ed0046363c2e98077017a08ec0728a6508e621ac0be82fb0dd2094a011c5510972029428a80cd1912000c1908a130045154607181598642056411dc4b9000614540668a65004505660ac82050972090c05282330a3a01142a8854b0b9208ea2a8cd550cbd056610284b90e1e090a099c189031600cc31c4081898a264c0408133036d02060ac80808a9f2a34609820316d512e611982050a3a00f410084a3097115063c882dd10b914a63288712886f1b7c382442f885e24c44938437106113660ff8a5c862b29fc1c88be0823b00dc08e42fb82fa053c18a420b86822f52102c0a5077a0efc29482fb0a82147c28180e501c60d14001823309b22b045738af904161bc41c88205146e21a22a0cb7905f708cc17d807719861ce428f42fb814a08cc661851f0e72002c008806705f514a60528521998607bc28f420b841627ec3634373894e0dca17dc23304b2204c661851f0a020bec0e7825f0681146651b88768097012c2d681b689eb242c487881f087e13c65bd890a84b72f4c53c839317910916122825a89b3000c43f402396ae2f4c53c820300450c56194831511f5092e56e8ad5071a2b5a052c32104960294066851503ee000c532802396ae2f4c53c8bcb0936008c38b424b81c6029412c8243098e092c11986fe880b2d7c5ad838d16b1095600189c3047a266a121c00309b2101412a8243168d10160018404849708cc6c7824a89b3000c6884259800618f45ab8ad304b22f5225cc56f098613d21acc7bd0fba1ec409387e6814b084407183590496029411984818dbe1bfa1acc233014a363c2d842bb964219fc58c40a58422147c5bc83bf099608cc66187310a3e140c66180a50971097e281868a84a323cc49688d9024e247a126c9091196242c2ee88f88497000c4e18d4912bd08b60018b8d178e091c568407589a6124a032c6df09e1017601b8074807305fc2904021868608042a9854e800708cc02e806506b200840718002804308cc00180651aaa017401089af045a12042338a1b1af60932010c06500ba000c23380211aaa097c01c8a1a81731aec69e40a598ce0aea032c05d00ca029201cc9af00062e6c01c406584a2008411980650ae6036a032c23304a20174001802106760d043128553039e038c12583bf007a02e431480650d2a19c409884b98d0e105a125c2330e0a26ba11cc0950c9d02e626780b8816715545074039807208e41c680b2846b1b7c2ab40b3816608d41258aca87a3128c0a48538826700440994291884a155a124cc670f0508e626c823504962b2205cc2fd045501ae29483d68007017400180a480730f4411a824b1599000e00180391026094405c81cf00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x64420983d308ee2aac1a781f9139e149c169819b05f625cc1818265012208020fcc4c116060f8415f413183222aac20b8069026235cc0c88069082e2aac0988d5500ce00b6016859303f2081c2b48b9e840f32bc25781f9092225445cf402d84fe0d1c0488c73040232bc267847f005a08ba0fcccaf095e1244657859308fe08820c8c415032235cc0c88aab188614d4298853700ce01a407380df068e09fc2e28caf090e10441008529060a155c21b81f9067a1fe451541f985ca07e418e8790832301a41a7806701be081c3c983ef03210be608283bc83230d3c033846700d221440c880e701be176c1a280530c32080421e89cf05f20c0221ec2d5097e0ef421e82e1094a0afe0fe82be887b15043c342fd85fa09a2103c5310a6e0d142e281e90c421b8434341f9867a081c0fc87f916e910de0a88436863b0c743ba443788960d8215fcb2b16da0afc5fa431d8f120c743ca42e585ca2e0a214c2690a4209ba033cd5500ce0cfe019833e80cf019c1dfc035067d08862b6853880cf154c033806901ce037c1a28aab0262105c1e983bb08ee26fc1a7822105ff10f42148601058a2c5c1ee8b1c84430efc5eb890682630d140988c6705f6273c11082ff08fa3562210c1590acd0abe210848080cf01a42088415055e14dc2988aab01be0d3c1e085530f0607641a28201076e13341d2843718be15540f484c900ce12a427742af8a6e14d406f834f07820abc6c88a2f1b320eda2a9caab18860064264455187d20e922a7cb7905ea09622a0c59f0ea113265aa8b13057e2eca1f4c4c907d112a611984a88a7f02446478190805b152c29c4027804e00b40158aac854712f4151452d98ee26d20f9c6cf03e5148610d833c8a0714cc2be44ef90920b943ce41b18362273a270c091191d0ef61de829b0fe50f860fc820707c22da21dfc3c1082a1f3c173887086b3087c1ac402f805e0efa260c871053624a225cc7d705361e3225acb9310a912a60418b78893f0a6c48643e196120f845bf44718dbe26d221ecbbb16260f845e04433898e26d2214cb5916ba0f8457f43e5853624d2013cad5004e2c5a1dfc02b15690ef63f9828510210196251806486cf32640ac427f9aea01146b980bd04fd0d660f48492869f003c034434980062b7a0ebc1d70b52365a17bc19f0305036e19080da8483127c120416d8b3a05b2152c003158106d600181b4852300946234279838a25da13ac3350549094600783c0832b003c0ca424d853a229a0cdc3450db505b625982748123000c04840238532065a007c3bf001d00665c782e70521003e011800f003213a41a2836680cf011463a80668033008c007801902da026c04b80fa82db0064007816d10260b520b6c00f02da00641a480451402037c28e86cf0a7a355401184e1077a0e8c07380670066139c6bd805309aa0d1463385c105aa12a420b83d307de069c343842503d2066c18882650426093413c88230ade10f45eb859904a109e62198bf3057a2ca2126c3110efe0bdc219847104f221ec2ee891a83371dfc1a7842912162f5c2a98551033624ec4a1824d11cd0d3e3bf82f7086634d4170887a8693003c00c816d1986147c281812c85ef0b8c170879085870b8c170878c84071a6452f820916e903ee2b282d48033080c00c800f068a008c06e80970136159407281b7058603ec4e742038032147c2808023198618d40b6820304d206c411842c385ee0bfc1334203802207c20d8c26905ea09ba00cc00f068a008c00c80970136159428e80631896080200cc3bd0046003c273852706de161c367862709d205b41a281b107a20fdc1f383ef06b20c041a7898f084a12c41a4801904061adc161827a8407153c219858e8033006435b8202869330e435b8019069221aa1acc527004613a417c89730b620cf2180caab04ca0c04236434f8046003c27483450a3a1b2c1008235130e13043f642518aa60a143a887b0844314b44f586668363264c4b7801718bd05b6007816d0046079c3138345029105b60b6800f0046026c04b8565068a018c0f282d501f616ca0b6c00f0422017c030851f0c6a140434384170046319c13483bd04421a3203fc2a1028a0b42007c16d0046049c03f8347017a330c0a481e3001d049e274829280ff05b4380816d00fe1cfc28f408185ae0b8c3db407f82da08440b683bd00be0184128851d01ce037c0d8841107ee0fbc34d877f00fe0b8c1ac407f804600f4100853d00c2017c1de808109c213541a7826500fe14a40aa8471024d0d3e188833d0cea10cc4498126836316bc0d883d084f3073467f84710c7e244434788d084a305b4030805f00460ef4073803d07a210441fb83ef0d3609444e28cff062218fc13285ed04f105b6011816d09d2148218fc0fb036d0b6e3ea87c30fb20c7c3bc429185b61ee20b6c29101c6008c04e808709b221dc1a7887b02da1fda148c023097209bc1488023066212e425a83bd09b209a432b83e519aa1fdc43b887b0a7e21d225cc4b9096a136428e84d505220d0c33a82010a7a17242a0877f086611c442f8a250ffd049e1718126897312d426c85c9187112d601182910cfa35ca254c9bf08220f42156c32510f50a4601182910a3e330c28082ad013a27fa156c51f1986008c1378269067a20740e78d5509710a460118291013a038c26c87f910ee) (ReplayFast.packedGroup 6 0x2a6c0c58297035a188453184b705aa0a9401786f705c618a415e402f801611e42288187035200a411e8d27081e0abc07e4009801611e42288009005e0612004c173007a012c004805d89b20844432404b88f200c407185ce801300f4209804b00120cdc5eb8091077d012e2b68382805f0f140d480a480130f1419a83370012069c0a8814b0586273c16a818f0b69002619b800b08f211440c280dd01c600f40258211001221aa014c573001611e42288187035600a401784df0dfd00be228800b005211e40c384430356197a014c451001600a465b84e9078900a6005847908a20ee42b98187035611c2005c05d005213141fb8479005e13d41d1800b0ac500be02e8029098a30fc23c8451077200bc2468337031214246cf402f80ba0ec401e805d0052131461f83f708f206dc1fd8469099a0e92014c05d06ea00bc036802900fa0cdc04e826a80fb003c2708628805f0174017806d931232044488335194500be02e8451005200bc234806d1a4e08f41b481dd04d6188421e406d805e11a402e8337012210f41a382010cf2188403e83a6805f0fb42098a3c805300a420982b4805301742288469005205fc03c402988d2017423c845100520624693814d0aa100a6080845108de156409e8b7902ba0344014802f01560db2014cb7915aa2f7c5c88b5909ba01b40148d8481572de41ee8b5d15b22e545f480ab048103460ae8bdb17da2e5c34780d08157198c1e6405d88a2017419b811b0af2151c2998d27133a15f423c841504ea27541ba84cd072a02ac07d851f03c6079c118826d046602743ab83c5075205bc0de872505d505be390886b010103ee4ea826f013a00dc0b780fb03de0fac66183c4823714bc267805c814b1a240ca4075807a1b7a02ec05d007a0294032405d88f2114420a84cd04ea2754299822d00ea349c02e8c41048a0b5444e83f31129017602e811b0a8218da116c22f0452121c26583470af901d6228856d02fe0c442978533082a11e413a8413089a08b40ac8074845b04042c8822d0586063e17182d70f861f5c3e987b90a86063c0ef87ac8b2322bc3ce861f116903f623c84511a4e103407e8c4088871644032823c86db110c1b6469383ee1a4601684d88d1f0f3433184dc8d1b263c344c5fd00591a0e00188a08a0706346b58d3e878300f4281430386060f02011c2e700450d5614d82e706a919be092887c82bf02d4337815f0b7114fe17187d4857f003c39740cb88ee0c0c4bc40418082032a0f9c3b7035e103208bc2bf10910026048853f022e07cc00489f50dd1187e2ce86a48283003c30f8105028119fe2ce827885cb003c172467d801e1d4a30fc0030c3d199627b841687f710241fd41418006003c0a046298006279445a43e987d230c2185c62906161b12286c6e317a911c636f856708e2143432fc56904010d7e05b835e8ca702fc128453f801e14fa30fc801101517ae5e78bd1179217ac5e64397916622545128804860b187c1cb41ad860a06b2327c56b03590c16182810e8c9b18c41df45538f06154a324ca37191919062438a068c7f06ac0d4863e8c7b003c31e463f80ce310a31ec74101d11706401834c8937112c0c5413d827a2d6424d8bdc84871704121463786ba046a316c3a1084901ce03980ca8c0318046d54619946a1d9a300c29d0eb917de36a868a823700dc08d45e982b207d215ecbb317720af458942eb977e2e3417585e88bbb1f5c2edc29d0e45155e641855689f31aac3b340a983ce02a2267c569099d0c062cc830086bf13ec332408580c2021203cc0790d2d059e16e84f882cb00941af41138ba6059c0b28aae8223044c088801c8ba72c945fc816315c517264d688b48b83131c5168d008b631dac14e893883df31442f381ee8b5f25cc0c245a983c217da2d2cc1f18460e3460c4593801a27e2157c409055d163e3a588fc8b1316940c1435386a62b522b7caa1154a0e3454c45578cae09922aac1d311c9154e33c89890bcd0f7e30083df0f49150607780628a57236414689348a5319e405e81948a4306a40d0818289eb01f44c9432d8fee0cb443d41ef942607b40f78049076d136e0618692899f056434444cd80163602264cd37189e14ac6a6436786ce07c2260c1510849088611084f4867f0cfc26d442b8a9a10aa25cccb9126d12b643688690e66222c42344a5978e2eec5aa86c315a10e162098384837b06f46008a88887b000c4a544378eb60a2c465435f87260d7a210c00f07c31cbc28f43d3882e0e3c20643c384be1b321dfc56d0401097e280825e877b0dfc20b436987d231fa1a9cadd072628fa1a7c00f0eb5043e6bf86e1021d06f660181bd150d0cfe6348368863f31cc2b484ad0b110c763e68be30f590c0e00783c2855f0abc0db42e585ca1f5a180c00306a50bde0e28a7285cb135c3ec42bf941621e2142c3ef08bd09fe189832511fd07e62e281f88443243c195881e83f307a42be419b864a24aa0c8c10d02161de2075c32301d504c638c88c10656201a090c1a705ed00b603480e3005903de3c3829b050a1eca033c0f7063d00b619f83bf00d235540c88067024200b46b94121826211dc0348aab00ce0d3c029819b0242273c37d84b910f207e43fb412185aa12fc09042078ad21082090c4b902421d443fb41f98b3a1d420cdc06901be0d1407380670262)) (q (ReplayFast.packedGroup 6 0x3254305860f0b8e191c3378cff0ec6104c660416182c205ac007851f09d20d220b5c161015a000c4d18127191e084c01680bd0942206416180d10d2221e43c687f710c216740dd814506a2181c2ff82f305da14f436782a110b50586093850f0a161a2a09dc15d020a06443e741278276003c21e816f051605843b38127082a1c8c3b587610b320c9408586a508261d8a0b0c00f0e4611bc0e382e3001e26cc3b5413b8c52180409d823d0c0205bc14687d702c224bc092846302760714171862910660414191816b0a56105408c80a512ae0ff4199857b0b8623f42ff814508ca09cc179416b824a167c4ab4161827618040b7828d0fae18a42088929047a20cc0b584130a5504ee0b7828d0fae24e46a8860f0c8e04ec49784130a5605842088928827705bc14687d71272354430585c7064a07141718125138a14ac09d810b082a24a20b7c16f0c021eb40e288db0b3a000c44382e303f60d44307864719fe14ac2ce841511aa042c352818683f70c9419188dd047a20320b7c22f02de0b8c3d641dd8cee157a0b7c00f0e9e0724001888702de18641dc87ad11a6015c05a823b030f104c46b416f801e11bc4d98187057a2f9a0b2c25901aa05ba0aac2990eb5052e293868481a7078c2bb406b80d60dbc596406b96022c5459b830d149a01ac59c80030a2e07f4384848b165e177c25881dd0cc20a4459840a5962a034c03580a5173e2932052cb3700d62ce40a580a51659052e59b80d3046603340358b3916022e7c52685ab10122cbc2ef89550cc22cc425d8b1481a7003c58a8003116a2c540358b390a2e2cda038c0030b9101ae59b80d300e22e6c596806b071a022c59740d383122c92038cb150006293459b820901a601c40a58b2c81a701ac1c983f9165901ae035807193da2ac458a8b9b149a034c038807d80061cf4014807c80e3293458a8b0103f62ac4069823104221cd2035cb1500062cb4038800f00d60ee459b815507260e345268b2f08ce26fc0fb8407055e2c020aacb1500061d6c14c814b86ae2c02035c0710a2a2cb458a8b3700d62cbc3848b0080d701c4132830307522cdc2748515165a2cd458a83ad166201ac52683930c2e0594485890f0c2a11ec218830480d700f4038826506060ed41d6851d09ce13a40078b2d166a119c02381f70402052c2a6837f06260c7c1ed83dd02aa01ac599431f962a000c38a8b0086271d5c0c5414b83ee13a40078b35162a000c21c84f90316098433d8b01030e052c30c4265807a01c45968b35162a000c048826506262cdc459830307260e345268b2f075a0c7c23988b71b3610c421f88b109822012189c6831629099658a8003114201c459683b9166e0e345318b2e817f024439d8c8f045d01c65968b15017e2cc4189807104ca0f1405686010bce078c2098d9884cb2c5401480e304ca01f2038cb1500060c0c1e583a9019a00a40718b0f156201c401583f086272934596830d964a06241c98b36817f2cb458a831306060f2c05f83ad075e00a4310830c8627131458a831300520eec2ab807c86272c5400180ad0c0207dc0f18b01158a0aba186cb2f166e0e341174229820a08a2183c21b0c4207842c582bf0b5a0c32175c1c30b962b6a15fc21b04c908a61718b24821f08a413e810e857b0afc1e54207821a1dd20d1cc6107f9022e23b83ef082e032c1d9820708ee0fbc203840b06fe0af404581a30c5608041e5856b08aa10ac251821483470fbc0458347068a068c1a1858d12d215c42ba80790d16361c2698d7f18f613340c142bd8c9e25b215ac4a30b0e0802149c1f705250abe5968b3516660f7438a4297813a08dc1b0429380aa016402d8722807f21ac53b8bbb177a2f1430b803f09560df2148c49d18d90a1e24c89c084db07141aa41b383660fa20b0c43b02c106760ce863e8053003c01441f9868a07e211cc1cf047109ae291858d19861b7c25181e3092508f604e8337046108de2fe898e8463003c137802904c908be33e8436838f13a42104161838e341a089c1130ba62b940b08b288053128c4cc8029086508b605e856081e7314c079415582aa12e2106c59d0b3224e2103c3ad019507761d68980800b0e4c24c8461000a0a420d6c7b505161c9a0d5c0a715a5063e01e86fe83130b8c3e24187851623720bfc1a9034206120b7c18b10090146251805109620e241c38da30dbe124c291852708d6144437241518a4a0fea0a7c4f7081905363c1886a814b0094052414b88761c5208dc03d05f504060a784c9060d03f6082853a81f7016c0e2859d096608341aa40d186460c4c40b40ab894608042618236814b0e4c28b84970006059423d833e80f301e404e8029013f002414983ca80f300a44c2406d801e24a2025c693148e3332014c4e909c6081a004c02905260022017c0570e69002e2d7818a8013002c2288479001206140d5802f031500260048029001611e4228803d0096224419b899d013e061c2bc8079035218e42a383b707021a2a025c02908a200bc11e800b08f2061c004857f00f206a41db804b081e1e0a025c451005200bc11e8009001611e40c381ad0cf200241dd835d001600bc2bf8451005215e42a283d900f20dbc005847908a2061c0a7857f00120eec1438afd0bd60f7c2ec402f8c9a00261b783c5001611e42288009030e053c0d48029047a) (q (ReplayFast.packedGroup 6 0x64601e83be82eb00f40ba4187807a0f4a0bcc03d0aa1019e01e806682df00f42404063807a018a0b4c03d071d024e01e809282c300f43734153807a1a720a4c03d0291051601e846c828700f436440f9807a03e2095c03d0b75049e01e8650824700f42be411d807a108a080c03d040103ae01e81b6819f1c5457f40c5863601aa04bc1c319f101fe06a82451009019601e806480e3025c09381df024e01fc048807119860eac055c47300fb00f40554071800601fc3ce8895024601f445a8071100a06ec2ce82dd1132182c2fd8d65115e104c45989e7082222b203fc07f012e049c069807c81470a84177407f819e01fc080881511ee0474427812b00fe040440a81bb01d6049c305860f0bea17540a188e904360b8c08280a3082223b40a382c9018a23c2051c07f0202205409580a3001e033c10688ef12ad050e2ea8647019e01fc08088f7102a04ac0758145089223b467f841511e504ae0c8807f81d6028c00780cf041a049c03f8779037e0b5c4ba81790c16183c3e185f50bf6175410d8d650fa2104409d87cf028e0b2406287d280ff048c07580a3001e033c1068127012e071416e83510c1617ec095895700fd029609d8119014904ae10d8ce10b160784165829f061e18940a985b3131d03ae0518097024e0c4409580d0819f03ac09380970146075c2ac80cf00ff034400787791066205c0e282e300fd03ae093809703be049c04b80a303ae23a40e088148147050c0b080a30ab2033a051c143020205a4051816101d608342ee8105024609e20b4c1430bba050c0b0876902021d540758105024619fa010c4e70a0e078c01040d3807a034a0a1c03d024e025c069c50704d60802067c03d019e025c093818702de03ac47f81430b62141c661820109ce034a0a1c12704360b5c0df800f19c224e410687d90b16226408281230c16171c2fd81370596014c14f830f0286263c043816882df025c0938c0f02de071c0ebc3330255071e47e87c30b3a0a520cec5330a5e08b20b7c127181e04040b7819d053a23f20cec21b0666152c1cc819d061105be0938c0f0bba04143ac8333064605ba0c3c101012e049c47488f70666303c09580a30ea9033e0678187020207063dc8101024e303c051875511ea16740a2810505c605a404381270ea2144c029855511e5064604b812703be1ee20bcc00f02f1061e150831b028a0eac0bc81bb020a048c16c8187059e160c6a04187863617e42f9838a82f30a8418d81450fae06fc16b88990c16181c2fd85ff05e2160c166416f80d614d408c40cf86360514174833d020223dc16b82a10fb20414091806b05a234dc4ba820d001e2784067876a80e30c4404b8127000601c403e80d102560c8c402412b817a0c1a08ec2e3012e049c0ef80f185ae1ee203ec03d024e01c405e8097039e040403e811d1032094403085fd05f614442d480f102560a5c2a9844b082d04760938097000622d43ce88b3112a078401e812305ba073c09380bd0006085c67f80530c8623942fd82391aca22ba03ec0710202025c09380cd00060024106811d116a1e7403e889503c2078c16e8009116e22841dd8963115613ec20980cb115e0de42238c0d0ab6302208ec03d082a049c04b80710202073c05e8819013a017c2fe85890776104c0bc810781960a5a080c09703be049a051c29d11e901c604b812703be028c18885dd023a040403887690eaa1d640e2807f820e2262038c07100fe01e42d88101023a17740e1829d11ea23f46b881078542182c2fd82ca80ff040408e80a3062217740b0810500fe0a7447a88fd0246051415080cf05a216044ba407f82c20f5408e80a3062217743b481870eaa1d6403f8898820301c4093821b02dd031614f80b28147025c09381df023a17740628161020a06440388127053a0c8c47a822913ee048c05180cf057e23f2062c5dd05c601c403c8191053a0314106810700a6025c0938a230d7103160388079020e025c093827f043625140ef8101018a1d5c290419180e2064419283230ed601e439541918bba061c083805305c6184c3b44187812e049c09181df0ea905be6a3812682c320cc14e872a823b1efc17185da820f084404b40ad88ee169204bc161015a041c0b781c1007a061c0b080ad020e05bc0168127017a074c1dd84150aaa298c08e8cf3012e06443a1827d038e1de43e2813b04f5071e007849f001e049c138800300b609ec127856f03ae106422e8105106620d441584b3086a2aa20c3c161015a061c083416f805a049c00780030db205ba0e0c107015a00b409381870382278c0c841c1815a00b40838187024e02f400780e9032a06e410683e50cf211d4109821b0c96034416d8611170d064609380bd19be323c12e80d10405061e007800302df0a6c45a4107815a05bc20a803d10ca00b40938003109215540e980bd10321fdc3c68871023a33cc083827b08261e0a0b7c0ad005a049c05e8003109220640aac2c3187102b6093834902aa1cd443d80ad1986135427385d10a7a07240b78187060621dc33c899f043a098410d886106321c0c24a887510e2126c2a681eb0221061e0aa80ad0e6a0ee443780b503922194209878d10e6015c161823a82df055443d80ad024e330c2e8853d09aa1fdc19581c110ee10540b5c03d07a1055614c876b0e460b8419281c502aa) (ReplayFast.packedGroup 6 0x4b4293812b0022004c3c282b30a9e13ba028c02d007a0dbc02886b702d60fdc13d82c50505057e2ac851509e61e7426b811f00e20cbc1054133824a070c02b815e823f1de408f80710265047e418811f0ef2003c395881f00ae070c209882d024a003c39580710772057c414411f906220cc0b3859d0ef209b430585c705ce071440f866f023d059e41887f702ce047c40f877900e210040b9878306de0b8c5d841738ef220cc0388173102a0b744f982f682e7207c3bc81250b3a01c40ef880d06be0eec4144167906220cc395881f0ef201c4209882d024a0b8c175411f882620b2087c119039e075a026c4770196364c0ca84548093059c0ce8cc3001e18d428f850504be094c5408049025a004c4f8804d139e19c434981d100e20ab428c40ff81fa1dd4086878e80e7003c20983e08093012403940eb820215340bc40cf96260adc58840a7819e2c5a050c2c516b1025603881648087010c3ab408f80622644050817b021d018e14e8728802f029c00b852712e6023c1698062811f0dbc03880a7012a292c066852712e615d42b9855902e603ac08f82ff1312023c29a81ea811f009c5918b0d155a2c5c24e808e81d705cc05380950a4e25cc2b9831101fe199c1f383d708120ccc0d980ea82e7149c4b9857518e205cc1f389cc82e7149c4b9857518e2029c04a8a4b030103ae0b981b901d505c617f8200814f15cc0ba83330aea32c433389d502e2029c01e8269131201c40c0c2ff0a6a08020bac573014e00f4188833907aa05ce2a7817305c61e720b9c29f0a9e01c4402879d020a170416440178a6a149c158800d1b0e0ccc00b83350aea140c0c6898d188a25cc2b9817300c6153c3bb839707760e841b8807115f905ce6c38333066a15d4281807102e6201445888ad0b6a0c5a0b9c573014e361c17a8b7882e3149c0b882b3001a0dca0b8c171001a0ccc01e85d706e105c619982f505d2029c01e855902e202445bc85d707ea1ddc5918aad15fe2c3425e821907fe09020b8c527056215b436740a7807a05c419980a682e3149c01e89e8825705640f8409f86ae2d8201ec09f0ad201e4297803d00c9011610880450bd1049e2b58100821f049c3ab409f812a027a070c24304b102662d38210812b14d4095809d001e0194095809d01c2073c13a8095001202640b9810f054a050a04cc12b01320254004866500c5038609584530132025406e80e102e904ae0e78009025618f20a1c0710f3a22cc099c2e3032d04ae0f0812b0302114c01680df036d04ae038812b12f60024329412b839e0024016805f02660c4419b8205001200b402f81cf02660cdc06f81e102e203ac0a1812b066a0c0c2b981f303c6089434541f396f212a435e822b0c8233120f0c1e10d1a0d820f0c1cf001218f4016806100be15d4340404f882a013a0edc3e70b4106762518cc902ce00b40ce847d0d260b0c0de8864833b131c130818e82cf003c5044047875a011c0b34195883e153420e84b103e5059e28d8168805700ac649413f85aa0062090c12105a904c60fb802d03fd03b621283b10c59021e02b81c30c8619142e385bd027e01b60cc8096803b003c00e816700da1ebc47184b5038a0b9c17b860b0c1e171c32388cd19fe19bc470841311bd01b60768131003a059c007806d0a220eec33c87cf05ce021c49f891301f70a6c07d4087817a00b440c87cf05ce087c66f800f010e10bc2a481590d15021e20d89b905361d1a036c01d026200b40b380bd032a021c40c806d053606743e3877b0fb612cc19186f8833b1674173826d0c16183c30685c70baa18ec0ce8323139103b60b3800f01da0eec49487cf0b3a09b4306863b123a05b4483419d904205b441b40ed826202f400e802d103204640b3845f1892067414d80ed163e07363f081051075067600787e3107a250449f82e70b9903b662487cf02ce0b9c0764167803a21c2098c01d10e2003c494819d02ce0b840984167839a07143f041318f9e241c007801d026229cc30585e502ce016c25981da833b059c00e82e1077606740fd81c5037e07843bd866d0012184414787e483f7003c098890714e6183431d816d123907863e3816d0fb5067600781310fc624540e2819d0c16171c209866f1279076e0ed820e833b0d3418083271282002441e4167801e007445f884b0f421674136860f0c1a191c31d88a302da33fc45c83bb117904c600188bf0536212a00ec8d5003a059c0f1813101220f02098c167033a129c05e8d1b1396073c0e98131040506760b380030f42003c45f81df112e228c0fd81e1033a0eec2098385117222ec0de8053079d06760b3819d040508060f58afc82cf08440ef805f00a60804007820d0642078c10b88eb02ce1f1a10bcd1b17ae258c582420d917e1e8444b81c5175e0bda100c1df0401080e00188bd03be07ec4e2420185c60b5c3dd41fb912e0b743d041b7839e17f407181b6833b0c8419288c0803b235405e801d039e1b6404e823703ae01841b080eb047a003c63b89b51362038627b8d92803b23540f081e3001e0844030819d0a5a02f400789b1003a2e7c19e8cdf043607ec070860283f7337c10d850b0ace09a20f5c13b1055075e2b18033006e03a20e3c04505bd070653b8bc507222ef201ec03d0569054601e8150837700f4185412f807a04ba0dbc03d0b11)))) (q (q (ReplayFast.packedGroup 6 0xf2c00e828900cd0346483887100e2019c0688761001e007449484fd09660d92068c07101a224a407bc3b9123a04cc079c4131245018e031872c81e3003c17c80f68023062c00840ef81fa081a075c07117ad036e2b5845881ab2d1410481fd14cd034e071828081a30b9c07d403b813a00ea051c3e7014503062ce826c817701c411040b380e213c2052c2470545028e0d78150812b015c5ec819905d5021e35d800d01e5019e038801f0faa029451b401f8f8a019c3eb801f0fb2165403880870e4602543d68325019e227a04ac0b300ce021c0388723078a025400f87d903be34bc33c87b90f86084c18c83630c0e17fc05140b380ce021c03887d70e46072400f87d90b2a1e3401784b305861bb2043c3bb082a1f3c00f87d900ce1f5c03887cd09f6021c08f84410cd20cac30480b3137618cc3c680bb08ee298c18a40bb80be346c64e853d02d2032c48d40878f9a074c04a8415013a030405d806101be017c04380cb0d3502ee20a80950f9a030403888190176041c2f7838510d5030603387d7003e1f643c68325016701c40b6866d0c2204c44e340958f3a02cc39183bb0f9a007c3ec832900ce1f5c26b84fb036a1a7c33581930c0a31ac04a40b3803e1f643ce832900ce1f5c26b85950736093430485850c66157a052c01f064a1f6200fc53500ce1f5c038801f0f3a0c840528009023e334430785d5037e1f3c08c813b028e01ac3e98575002e0ce466a80b30106134404840a5803e1e741908071146e1f5200fc01f0586019c3eb807100f2012c20a80c08097047c08c804a803f019c3eb807100f2047c1918cd1014a1c8c0df859d0f8a0dac3e680cf0f5a077c33c801f043e02445dc40cf8c0e17b465440c1982a1f52052c0670fae01c403c811f06463344307864719fe1f5420a80a5023204ec57f8017019d0296052811e80cf019c3ea8071032e003c39180670faa01c46b38a370c96184406080d107861f62068c32b0016047a060c0710f8603441b1803d0fb1025620987d080cf019c1dc87c508261f4406987cd06f201c43d6831d0c5e17c413b406788260dbc00780710f8a01a40a6404b82760102024c071007a15cc06a811e808b01c406a80448077003c024401f85c603c2006c033042200cc26c801f00e200cc01d8037001a012c523886b0362092400c404b806e00ec038801f0d6e129200fc03b006601c4119804b09b2084404a803b006601c400f80c114f5007e00f803b00e204f401980bf03aa178430d803706a6036c4ac83db056e0b040338a7481b700ec0198071018321ac056802e80cf096c2518066817f2d6452d839316bd02b6014847c812b00cc02e409389222542048c56d0bed02261d780ea810f04640e78562810b01c453b4015824a005203fc59700e201fc171808480ff0b8c0388c1500fd021604381ca80ff22d4007873c80fb1c9c02d875e80f709bc0b240678a4e005c29c40658ad20402028c0db04a9011e15b8bb680270144001801300aa003c0238065007a019c5e389c51919019e032803d00aa014402380670676004c01685fd007a000c03082e305ae0c0c08d87b90aca14fc5bd842d0d4e0e7466a40678006019a032c04700a2000c02a80650682019e5dc8bd505c60b92032c051005a015402f806101c6037c07382590672152c0ab8b7902b21a2c113822300f5011e0288327023e0c44023802c80a3004c0a140478bfa037c07186a1036d004e06f80e3002600b402f806100cd004e032834101b600b403081d3002601440358047023d0146462811d022a03bc0d480bd0375011e032800f020a1f640af87d68027019401681d300aa017c03080e300fa036c1a08245100a004c0d381a9012601ac082879c802701f4071805500ca0d04122800f01b6004c1dd802d00c20144357808500d61ddc023807f0122323c0a04047885a011c22280ad01820e7a028c47700fa038c02a80650682091440280db03a6037c0b0806b02260ae4028407d81c600b402f806101be019e20a810f08ee1572009c0bf0025019601e8067005a018402f833902ae019400b817c80cb105468d802d00c2017c01e80670672055c1dd86570f5201940e9800f0aea01c44cb80df02de05c2033c02d00c200f4032805501c6019c227809480cf00f403388050eee0c8c035406780aa0962032c1d301be047202ac00f00c9014606f80e301ce019c5fb816315c100be02a8293005e1e32027c41519e501360b1811e809300f427940458316047a020c0711625004e009800f011206aa009c4f30a190046089811e801700440a4800a8023002c01e851d008211fc080801107de0132008c011001e034c005851d0082040429e803d046a004c0ce84d503160614188804f0372079c3568045146e0b8c0d640458792165c0ee404180161474313807c802700440078098801718d4661851f009214043438013001613343c2400b802201040f280130c6a147c28086870a0a012410a80cb031612fc19882d50cce149c00581d1030d01066618215008a0042009ccc3042a00440228635001e147c280868700920044009814b05aa319c0d3819f025208444c88d9302a5004e00881e5001e147c28280491986085401e84830422164c69e899100822bec00986590241004e00782d3056619c40e883e08023014410a86351986147c02480190a02) (q (ReplayFast.packedGroup 6 0xee002876e806b00143b94033800a0f12018c005078d00a60028770804f00142d34021800a104c2c981db082a11dc0108035006601c40874023806a00c401981f705fe01ec053877718ea02442144021800a260a009c0630e9a163c08680c4802300141e5400d801a003e0008420801b003c0348593001a11dc000809900e2105400e82ff00e61682006c00f038d002e279800182b6008428280ab0042141401d800b076e06bc1dc8001001a136c07a83f7154d0006010836f033a004401d800b0bce14141db81af018e004c0fa84e70466030c1dc83a90a2a12240d081a90d8231940c283e701da10e401180810001008e038891a802300842828101033a00ec00583b70342031c06181af0352179c09781ef0022116c1b380fd18c900460058021033a141401d83b7034206a41dc8183050a067401d836f0022008c35b400b804e084400540278042003c262800b129e26441d2850509ce282433a808903c60114262870500420dbc00583a90076145411980eb000307dc0388bbb178a2ef414386550cba168c2f180010ce62d52005c02d0076002c1b7802380e20342005c36f00420ee4011800b0175008e0108071075200ec53b8bbb178a2ef424c82a906f50086026804b004200ec0078515005a07dc5cd80d30b4e01c401380230051013602580210196034c00785a7173600ec0388bd70576092c48d800b0099012e027807106de012a027c21109b2008428e800f0922056c4a8841509590086010805d06de0084038804b807621aa010c04b00e200b402984e9069e241448780b5039203642dc85bd0bda183436883631196008447c404b973600ec0078071080a2f5c2d382c505750116007899100161bca01dca6300ea063c28284b10922189a011c023162e2c643858b2080532ef45e2870b1775008e01182c516b5008e050870b058a2d7a009c4e701520b52002c0130046013c002402380460274002c029000a004c108869302a900a602f8005004601e429985350a5e046401d85c500520104078802a805314bc299803b0b8a017c0118029001e00fc00b8631132e099a01fc019095e04b2015c197005500ee01180790a6a0464297853300be00a4002800f0322040413385470a92152c06d803b06b2006401580f3032e271414d88ce80770a9c022402380ce0b8c011803d0a6a012a015c1190082041c0e640258a6a0072011c07100ce0b8c002802306420d2a011c02300520dbc00980cd178e2eec53b80511772009424e815d039e00ec19d802b01d22b44174861d017a02942db8b8d011a020c0378bbe804700140118067116e01fc459402380522f1c19080228053004c10886930052016c432402980aa00a404d82630026084404e80dd01ca04741b786b7015a0b1a014c05500c20dbc009881300be00a435b8019027e022c01f8087015a09ec078881b03d21a1a014c029002614a402f805b00aa0014007803f0d2621e43c588690fea166c02086a9001a1aec462886718ce07b2045c0c910d5016e1b7801300b5018602a800500c213ac297806503b20c0a030c093001e26da02dc0ad037900ae0158623148100ee01e803b00462f1a027c1cf000a18f201fc1cf000a004c31e4023800a003c324401b820a019a004c0d51ac5001600982110586001401f83bb001e019c0e2800910f2236c490805b016e08ec209892e8013071403882f70c1e1834302863b001221bc4298cb3082621ca004c07101f605b44694005807e0eec007822f00ce232c482890d000a219402780c0800b00241198023007e08bc46583bb120a13fc03381c5001e243400980cd03ee0dbc0c4801b17762b440028a768013008c01f822f11960eec48284ff00c2003c48688a10dc6002408f81a50c0e17b44e98213031208fa030c00f121a019c0e2818906b5013e30385ed04ed00fe01181d300262392011c071009e0eec53180130776017c0458bbb00c2003c23b8415178600fc033890d004604942ce83e30345022e53186b700c335b4435405f80260842024c03d0231004e024802d00c2038c06f80e7022a158c0098477180a0c440098477085a00b403080df01ce04542b18d7d00e20074033808b0166042c15d4013805a018406f80e7022a158c0248d7d00be038c2ae801300e2011400e833d05fe335407c4013802600b403080df01ce04542b180e300be1574024811102420cf4312811b014635ac089412181c6011208ac3f701c600b402f806107de157420a85310a6e04440248013060601140ec833d05fa0402089c98904d104460078049094613b451784c302010126297811101be039c29a89530091044607380df01c600b4030805f007a058429a85330a5e0dc4009803d0ac208c413483330ada15d46d7817700e205c407cc0f916350416082811e809300f40b080e30091043e17f801c820f042c35f40fd867a112c088817e81ef14bc2e2812281e7046422b804081a300b4435401d920e019c00e82e3009500760688009125600743b080f7125201c41718094803b007406883bb123a03f405b80f281fb066c06880090646047a079c0d100e20eec48e8067038a03dc4948ccb0c1e181463580f281a3019c17180d081ef019c171800f0ec2019c03880f701a103ee25986a281a301c40cb8926804721c406880fb001e249c3b0802300cd03ee49389071252) (ReplayFast.packedGroup 4 0x1fa200fc2e3003d00b6033802105c60212015c03d005a00bc018802b05c20212018c03d10f500be01e890e8057016402e4005800a2432013c00510f100960028116802700142134011800a00d2007c0050fe100360028010801300245418027001900265e3802500a60024007800d06ea2d840068013008e153c4ea402580a600240078d6d001a00dc5b0801304660fdc01c8bc705561baa007c00f17be0dd4006400f87262fba006cb23178e0b145b04005801e003400283b9004a00bc042402580e2019c35b82e7082621bc025813310e5008e05880d8800b00341084001800a00043188064800b001410884d9003200cc29785330a6a00f401185790202005c2e280ff007e0102011c0050422136400c80250a6a00f42b6854b119e03bc03540198a6a0122002c00d004200c401e805100c204042a385490a9614cc091819100ca00cc2978535005a015402683bd194e05141ec8019029e010c015800500450186297853303b2161c018c021006100ce2978533024e161c0ec803280bf0a34067402b84660382000c0010065006629781f901ee078c03880190055004e04f8bde800b0014009405d800a01f202dc005011d010e002804280ab00142c9402f800a00ba028c0050171013e002865a809b00144c8404b800a1cd2022c0050e4d))) (q (ReplayFast.packedGroup 3 0x70c0368138800708cc007800b002a004415280770466262c00a82a50022000c00482330026013c12d8257017d004e00180130011005600a80110466016c10840158d26000c004800f04660092009c00f00250046000823304b22de437784e513b604040088211009a2bea008c27d007d003e007803d0035003e00c800300822bfc15b82c11622005c0354005807a003c3e58415122e0014038801108262462008c10b05c60052007c415007a00b400787e500ae00ea007c071005a014c015803d003e003c02b801105ee104c23b860b00522f0c20183770381003e0078045090a182c02f85fb0f6a077c20987c11aca) (q (ReplayFast.packedGroup 2 0x140058ccb004e219400e86b30d6a001a005c325000b00240028001823e012c0008071004e019c0e28ccb0c1e16fc30585c700162192000c0010659002603382e3004e012c2478876800f183c2df860b0b8e0a740e48009000e0252005c057012e066409b4007826a040c08480d901ae008c05780068013) (ReplayFast.packedGroup 0 0x41088021001900063498067004e000c0e2800900e2012c000815d082a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19453 : (runProg 6 (evenMask 217) (s19453,get4 s19453 0) p19453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u122 (R u108 Z3100 108) 122) 124)
  have u128 := (R u124 (R u122 (R u108 Z3109 108) 122) 124)
  have u116 := (R u124 (R u122 (R u108 Z3111 108) 122) 124)
  have u92 := (R u124 (R u122 (R u108 Z3113 108) 122) 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s19453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5073,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R Z6472 u92 92),Z985,Z985⟩,⟨Z2189,(R Z7646 u92 92),Z2189,Z2189⟩,Z3591⟩,⟨⟨(R u65 Z238 65),Z5309,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1184 32),(R (R Z6803 u88 88) u116 116),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u113 Z2526 113),Z3988⟩,⟨⟨Z459,Z5704,Z459,Z459⟩,⟨Z1491,(R Z7042 u82 82),Z1491,Z1491⟩,(R u127 Z2834 127),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨Z716,Z6120,Z716,Z716⟩,⟨Z1810,(R Z7255 u82 82),Z1810,Z1810⟩,(R u63 Z3235 63),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5150 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1057,(R Z6560 u116 116),Z1057,Z1057⟩,⟨Z2340,(R Z7702 u116 116),Z2340,Z2340⟩,Z3661⟩,⟨⟨Z294,(R (R (R Z5373 u38 38) u100 100) u102 102),Z294,Z294⟩,⟨(R u26 Z1236 26),Z6848,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u49 Z2551 49),Z4128⟩,⟨⟨Z512,(R (R Z5793 u38 38) u102 102),Z512,Z512⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z7092 u88 88) u116 116),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,(R u49 Z2932 49),(R Z4736 u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z6184 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z7434,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3317,(R Z4945 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5189,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1083,(R Z6719 u92 92),Z1083,Z1083⟩,Z2367,Z3759⟩,⟨⟨(R u79 Z340 79),Z5402,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1299 26),(R Z6915 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u113 Z2727 113),Z4284⟩,⟨⟨(R Z591 u44 44),Z5851,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1552 u90 90) u96 96),Z7139,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u63 Z3128 63),Z4793⟩,⟨⟨(R u15 Z762 15),(R Z6228 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z7506 u88 88) u92 92),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z3420,(R Z4990 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z5249 u38 38) u102 102),Z179,Z179⟩,⟨Z1112,(R Z6754 u82 82),Z1112,Z1112⟩,(R u63 (R u15 Z2411 15) 63),Z3813⟩,⟨⟨Z390,Z5490,Z390,Z390⟩,⟨(R u32 (R u26 Z1405 26) 32),Z6960,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,Z2783,Z4468⟩,⟨⟨Z688,(R Z6048 u88 88),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7213 u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3200 u58 58),(R (R Z4869 u38 38) u102 102)⟩,⟨⟨(R u83 Z949 83),Z6407,(R u83 Z949 83),(R u83 Z949 83)⟩,⟨Z2145,(R Z7535 u88 88),Z2145,Z2145⟩,Z3495,(R Z5038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5083,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z6486 u92 92),Z989,Z989⟩,⟨(R u108 Z2219 108),(R Z7656 u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3615⟩,⟨⟨Z261,Z5320,Z261,Z261⟩,⟨Z1189,(R Z6820 u92 92),Z1189,Z1189⟩,(R u113 Z2531 113),Z4032⟩,⟨⟨Z474,(R (R (R Z5756 u38 38) u100 100) u102 102),Z474,Z474⟩,⟨Z1495,(R (R Z7050 u82 82) u116 116),Z1495,Z1495⟩,(R u127 Z2846 127),Z4652⟩,⟨⟨Z721,Z6134,Z721,Z721⟩,⟨(R Z1815 u100 100),(R (R Z7280 u82 82) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 (R Z3247 u31 31) 63),(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5157 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u81 81),(R Z6590 u116 116),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2345,Z7739,Z2345,Z2345⟩,Z3683⟩,⟨⟨(R Z298 u102 102),(R Z5381 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1254,(R Z6878 u116 116),Z1254,Z1254⟩,Z2594,Z4164⟩,⟨⟨(R u79 Z550 79),(R (R Z5799 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1515 32),(R Z7114 u92 92),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u113 Z2955 113),Z4753⟩,⟨⟨(R u79 Z748 79),(R Z6192 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,Z7444,Z1977,Z1977⟩,Z3326,(R Z4949 u76 76)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z5199 u38 38) u102 102),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1087,(R Z6728 u116 116),Z1087,Z1087⟩,Z2378,Z3763⟩,⟨⟨(R u79 Z346 79),Z5440,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u26 Z1311 26) u58 58),Z6936,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,(R u113 Z2738 113),Z4304⟩,⟨⟨(R u15 Z634 15),(R Z5962 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1617 32),(R (R Z7190 u82 82) u92 92),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u127 Z3153 127),Z4800⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6310,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7512 u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3436,(R (R Z5017 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5273 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z6779 u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3830⟩,⟨⟨(R Z400 u88 88),(R (R Z5589 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1447,(R Z6980 u92 92),Z1447,Z1447⟩,Z2794,Z4512⟩,⟨⟨Z692,Z6062,Z692,Z692⟩,⟨(R Z1735 u38 38),(R (R Z7232 u82 82) u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u122 Z3208 122),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R u83 Z961 83),Z6428,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u108 Z2166 108),(R Z7555 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3524,(R Z5046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116),Z6500,(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z7675 u92 92) u116 116),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3619⟩,⟨⟨(R Z272 u38 38),Z5326,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 Z1193 32),Z6829,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u113 Z2537 113),(R Z4060 u76 76)⟩,⟨⟨Z492,(R Z5767 u100 100),Z492,Z492⟩,⟨Z1500,(R Z7082 u88 88),Z1500,Z1500⟩,(R u127 Z2852 127),Z4680⟩,⟨⟨(R u15 Z727 15),Z6156,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z7401 u88 88),Z1828,Z1828⟩,(R u127 Z3261 127),(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5161 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u81 81),(R Z6664 u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2351,Z3697⟩,⟨⟨(R u15 Z305 15),(R (R Z5385 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6890,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 (R u83 Z2636 83) 113),Z4192⟩,⟨⟨(R u79 Z557 79),(R (R Z5807 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1534,Z7120,Z1534,Z1534⟩,(R u124 (R u122 Z2994 122) 124),Z4769⟩,⟨⟨(R u79 Z752 79),(R Z6200 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2007 104),(R Z7486 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3372,(R Z4962 u76 76)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z5212 u100 100),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1091,Z6739,Z1091,Z1091⟩,Z2390,Z3773⟩,⟨⟨Z359,(R Z5472 u100 100),Z359,Z359⟩,⟨(R (R Z1366 u19 19) u31 31),(R (R Z6947 u88 88) u92 92),(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,(R u113 Z2745 113),Z4344⟩,⟨⟨(R u79 Z648 79),Z5994,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z7199 u82 82) u116 116),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u127 Z3164 127),Z4806⟩,⟨⟨(R u79 Z788 79),(R (R Z6356 u88 88) u92 92),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2116,(R Z7518 u88 88),Z2116,Z2116⟩,Z3452,(R (R (R Z5023 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5278 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R Z6790 u116 116),Z1129,Z1129⟩,(R Z2477 u44 44),Z3861⟩,⟨⟨(R u65 Z437 65),(R (R Z5620 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u31 31),Z6990,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R Z2802 u102 102),(R Z4572 u100 100)⟩,⟨⟨Z703,Z6080,Z703,Z703⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7238 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u122 Z3220 122),Z4893⟩,⟨⟨(R u83 (R Z966 u81 81) 83),Z6442,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u108 Z2175 108),(R Z7567 u92 92),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3543,(R Z5055 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,Z6528,Z1048,Z1048⟩,⟨Z2295,Z7693,Z2295,Z2295⟩,Z3635⟩,⟨⟨Z284,Z5346,Z284,Z284⟩,⟨(R u32 Z1199 32),Z6840,(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u49 Z2544 49),(R Z4100 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5778 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1504 32),(R Z7086 u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2883 u40 40),Z4712⟩,⟨⟨(R u15 Z735 15),(R Z6174 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),(R (R Z7408 u88 88) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 (R u32 Z3268 32) 63),(R Z4939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5171,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z6704 u116 116),Z1079,Z1079⟩,Z2358,Z3724⟩,⟨⟨(R u79 Z328 79),Z5390,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1291 26),(R Z6906 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R Z2671 u60 60),Z4256⟩,⟨⟨(R Z587 u44 44),(R (R Z5815 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1547 u90 90) u96 96),Z7126,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u122 (R Z3016 u90 90) 122),Z4784⟩,⟨⟨Z758,(R Z6220 u82 82),Z758,Z758⟩,⟨(R u104 Z2064 104),(R (R Z7501 u88 88) u92 92),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3392,(R (R (R Z4982 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z160,Z5219,Z160,Z160⟩,⟨Z1095,(R Z6749 u82 82),Z1095,Z1095⟩,Z2397,Z3795⟩,⟨⟨(R Z378 u40 40),(R (R Z5477 u38 38) u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1397 26),(R Z6953 u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R Z2774 u38 38),Z4424⟩,⟨⟨(R u79 Z659 79),Z6032,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7205 u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3177,(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6390 u88 88) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2134,(R Z7525 u88 88),Z2134,Z2134⟩,Z3463,(R (R (R Z5028 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5282 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1155 u19 19) u31 31),(R Z6795 u88 88),(R (R Z1155 u19 19) u31 31),(R (R Z1155 u19 19) u31 31)⟩,(R u108 (R u104 Z2498 104) 108),Z3875⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R Z7006 u116 116),Z1480,Z1480⟩,Z2806,(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z709,(R Z6102 u82 82),Z709,Z709⟩,⟨Z1770,(R Z7248 u82 82),Z1770,Z1770⟩,(R Z3227 u128 128),(R (R (R Z4912 u38 38) u76 76) u102 102)⟩,⟨⟨Z981,(R Z6454 u92 92),Z981,Z981⟩,⟨(R u122 Z2179 122),(R Z7639 u92 92),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3574,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5075,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R Z6480 u92 92),Z986,Z986⟩,⟨(R Z2211 u44 44),(R (R Z7649 u92 92) u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3596⟩,⟨⟨(R u65 Z239 65),Z5314,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,(R Z6804 u88 88),Z1186,Z1186⟩,(R u113 Z2527 113),Z3992⟩,⟨⟨Z463,Z5706,Z463,Z463⟩,⟨Z1492,(R Z7043 u82 82),Z1492,Z1492⟩,(R u127 Z2837 127),Z4624⟩,⟨⟨Z718,Z6128,Z718,Z718⟩,⟨(R Z1812 u100 100),(R (R Z7262 u82 82) u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3237 63),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5153 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,Z6562,Z1064,Z1064⟩,⟨Z2342,(R Z7727 u116 116),Z2342,Z2342⟩,Z3668⟩,⟨⟨(R Z295 u102 102),(R Z5375 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1239 26),Z6854,(R u26 Z1239 26),(R u26 Z1239 26)⟩,(R u122 (R u113 Z2572 113) 122),Z4132⟩,⟨⟨(R u15 Z518 15),(R (R Z5796 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z7093 u88 88),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,(R u122 (R u113 Z2943 113) 122),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z745 79),(R (R Z6186 u82 82) u92 92),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z7435,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3318,(R Z4946 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5191,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1084,Z6720,Z1084,Z1084⟩,(R Z2374 u38 38),Z3760⟩,⟨⟨(R u79 Z341 79),Z5408,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1300 26),(R Z6932 u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u113 Z2731 113),Z4288⟩,⟨⟨Z618,Z5859,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7142 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3140 63),Z4795⟩,⟨⟨(R u15 Z763 15),(R Z6294 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z7508 u88 88) u92 92),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,Z3432,(R (R (R Z4993 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5257,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1122,(R Z6755 u82 82),Z1122,Z1122⟩,(R u63 (R u15 Z2420 15) 63),Z3817⟩,⟨⟨(R u104 Z392 104),Z5491,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z6971 u92 92),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,Z2788,(R Z4476 u100 100)⟩,⟨⟨Z689,(R Z6054 u92 92),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7227 u82 82) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3201,(R (R Z4870 u38 38) u102 102)⟩,⟨⟨(R u83 Z950 83),Z6410,(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2154,(R (R Z7536 u88 88) u116 116),Z2154,Z2154⟩,Z3496,(R Z5039 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5085,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R Z6488 u92 92),Z990,Z990⟩,⟨(R u108 Z2224 108),(R (R Z7657 u92 92) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3616⟩,⟨⟨Z268,Z5321,Z268,Z268⟩,⟨(R u32 Z1190 32),(R Z6823 u92 92),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u113 Z2532 113),Z4036⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1496,(R Z7051 u82 82),Z1496,Z1496⟩,(R u127 Z2847 127),Z4660⟩,⟨⟨Z722,Z6136,Z722,Z722⟩,⟨Z1817,(R (R Z7290 u82 82) u116 116),Z1817,Z1817⟩,(R u127 Z3254 127),(R (R Z4927 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5158 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u81 81),Z6594,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2347,(R Z7766 u116 116),Z2347,Z2347⟩,Z3684⟩,⟨⟨(R Z299 u102 102),(R (R Z5382 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1273,(R Z6881 u116 116),Z1273,Z1273⟩,(R u49 Z2597 49),Z4176⟩,⟨⟨(R u79 Z551 79),(R (R Z5801 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1516 32),(R (R Z7115 u92 92) u116 116),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2956 113),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u79 Z749 79),(R Z6194 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R Z7450 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3352,(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5201,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1088,Z6729,Z1088,Z1088⟩,Z2381,Z3764⟩,⟨⟨Z349,(R (R (R Z5464 u38 38) u100 100) u102 102),Z349,Z349⟩,⟨(R (R Z1362 u19 19) u31 31),Z6937,(R (R Z1362 u19 19) u31 31),(R (R Z1362 u19 19) u31 31)⟩,(R u113 Z2739 113),Z4312⟩,⟨⟨(R u79 Z645 79),Z5970,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1621 32),(R Z7191 u82 82),(R u32 Z1621 32),(R u32 Z1621 32)⟩,(R u127 Z3154 127),Z4801⟩,⟨⟨(R u15 Z767 15),(R Z6338 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7513 u88 88),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z3437,(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5274 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1126 u88 88),Z6782,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3831⟩,⟨⟨(R u1 Z415 1),(R Z5610 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z6982,Z1452,Z1452⟩,Z2797,(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨Z694,Z6064,Z694,Z694⟩,⟨Z1736,(R (R Z7234 u82 82) u92 92),Z1736,Z1736⟩,(R u122 Z3209 122),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R u83 Z962 83),Z6436,(R u83 Z962 83),(R u83 Z962 83)⟩,⟨(R u122 Z2170 122),(R (R Z7561 u88 88) u116 116),(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3525,(R Z5047 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5101,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z6512,Z1023,Z1023⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7682 u92 92) u116 116),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3620⟩,⟨⟨(R Z273 u38 38),Z5340,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u32 Z1196 32),Z6830,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u113 (R Z2540 u81 81) 113),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z503,(R Z5770 u100 100),Z503,Z503⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z7083 u88 88) u92 92),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,Z2855,Z4684⟩,⟨⟨(R u15 Z728 15),(R Z6158 u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R Z7402 u88 88),Z1834,Z1834⟩,(R (R u127 (R Z3263 u123 123) 127) u128 128),(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5162 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z6690 u116 116),Z1076,Z1076⟩,Z2352,Z3716⟩,⟨⟨(R u15 Z308 15),(R (R Z5386 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6902 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2666,(R (R Z4217 u38 38) u102 102)⟩,⟨⟨(R Z562 u76 76),(R (R Z5810 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1535,Z7122,Z1535,Z1535⟩,(R u124 (R u122 Z3002 122) 124),(R Z4774 u100 100)⟩,⟨⟨(R u79 Z754 79),(R Z6202 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),(R (R Z7489 u88 88) u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3375,(R Z4963 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5213 u38 38) u102 102),Z141,Z141⟩,⟨Z1092,Z6742,Z1092,Z1092⟩,Z2393,Z3774⟩,⟨⟨Z365,(R (R Z5473 u38 38) u102 102),Z365,Z365⟩,⟨(R u83 Z1381 83),(R Z6948 u88 88),(R u83 Z1381 83),(R u83 Z1381 83)⟩,Z2750,Z4356⟩,⟨⟨(R u79 Z656 79),Z5998,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z7200 u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u127 Z3165 127),Z4810⟩,⟨⟨(R u79 Z793 79),(R Z6366 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2130,(R (R Z7519 u88 88) u116 116),Z2130,Z2130⟩,Z3454,(R (R (R Z5024 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5279 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,Z6791,Z1132,Z1132⟩,(R Z2478 u40 40),Z3866⟩,⟨⟨(R u65 Z440 65),(R (R Z5621 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u31 31),Z6992,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R Z2803 u102 102),(R Z4576 u100 100)⟩,⟨⟨Z705,Z6088,Z705,Z705⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7239 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u122 Z3221 122),Z4902⟩,⟨⟨(R u83 (R Z967 u81 81) 83),Z6444,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u122 (R u108 Z2176 108) 122),(R Z7574 u92 92),(R u122 (R u108 Z2176 108) 122),(R u122 (R u108 Z2176 108) 122)⟩,Z3564,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5135,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z6534,Z1051,Z1051⟩,⟨Z2300,(R Z7694 u116 116),Z2300,Z2300⟩,Z3639⟩,⟨⟨Z285,Z5348,Z285,Z285⟩,⟨(R u32 Z1200 32),Z6842,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u49 Z2545 49),(R Z4104 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5785 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),(R Z7087 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R Z2884 u40 40),Z4720⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z6178 u82 82) u88 88),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1896 u38 38),(R Z7409 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3272 63),(R (R Z4942 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5174,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1080,(R Z6714 u82 82),Z1080,Z1080⟩,Z2360,Z3745⟩,⟨⟨(R u79 Z331 79),Z5397,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1293 26),(R Z6907 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u49 Z2706 49),Z4268⟩,⟨⟨(R Z588 u44 44),Z5834,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1548 u90 90) u96 96),Z7128,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u63 Z3037 63),(R Z4789 u100 100)⟩,⟨⟨(R u15 Z759 15),(R (R Z6222 u82 82) u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2065 104),(R (R Z7502 u88 88) u92 92),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3394,(R Z4984 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z5238 u38 38) u102 102),Z161,Z161⟩,⟨Z1096,(R (R Z6750 u82 82) u88 88),Z1096,Z1096⟩,(R Z2398 u102 102),Z3799⟩,⟨⟨(R Z379 u40 40),(R (R Z5478 u38 38) u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1399 32),(R Z6955 u88 88),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2776 u38 38),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u79 Z660 79),(R Z6034 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7206 u82 82) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3185,(R (R (R Z4859 u38 38) u100 100) u102 102)⟩,⟨⟨(R u26 Z875 26),(R (R Z6392 u88 88) u116 116),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2136,(R Z7527 u88 88),Z2136,Z2136⟩,Z3488,(R Z5029 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5284 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u83 Z1167 83),(R Z6796 u88 88),(R u83 Z1167 83),(R u83 Z1167 83)⟩,(R u49 Z2514 49),Z3881⟩,⟨⟨(R u65 Z449 65),(R Z5671 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,Z7007,Z1481,Z1481⟩,(R u63 Z2814 63),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨Z711,(R Z6104 u82 82),Z711,Z711⟩,⟨Z1788,(R Z7251 u82 82),Z1788,Z1788⟩,(R u63 Z3232 63),(R Z4914 u76 76)⟩,⟨⟨Z982,(R Z6456 u92 92),Z982,Z982⟩,⟨Z2180,(R (R Z7640 u92 92) u116 116),Z2180,Z2180⟩,Z3575,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5079 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z987,(R (R Z6482 u92 92) u116 116),Z987,Z987⟩,⟨(R Z2214 u44 44),(R Z7650 u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3613⟩,⟨⟨Z244,(R Z5317 u100 100),Z244,Z244⟩,⟨(R u32 Z1187 32),(R Z6818 u92 92),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u113 Z2528 113),Z4024⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1493,(R Z7047 u82 82),Z1493,Z1493⟩,(R u127 Z2840 127),Z4636⟩,⟨⟨Z719,Z6130,Z719,Z719⟩,⟨(R Z1813 u100 100),(R Z7263 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3238 63),(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5154 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,Z6570,Z1065,Z1065⟩,⟨Z2343,(R Z7730 u116 116),Z2343,Z2343⟩,Z3670⟩,⟨⟨(R Z296 u102 102),(R Z5378 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1242 26),(R Z6860 u116 116),(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R u113 Z2573 113),Z4140⟩,⟨⟨(R u15 Z519 15),(R (R Z5797 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z7107 u92 92),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,(R u122 (R u113 Z2946 113) 122),(R Z4748 u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z6188 u82 82) u92 92),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R Z7441 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3320,(R Z4947 u76 76)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z5193,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1085,Z6721,Z1085,Z1085⟩,Z2375,Z3761⟩,⟨⟨(R u79 Z343 79),Z5411,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1302 26),(R Z6934 u92 92),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u113 Z2732 113),Z4292⟩,⟨⟨(R u15 Z621 15),Z5956,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7159,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3151 127),Z4796⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z6298,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R (R Z7509 u88 88) u92 92) u116 116),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z3433,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z5268 u38 38) u100 100) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z6761 u82 82) u116 116),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3826⟩,⟨⟨(R u104 Z394 104),Z5503,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1408 26),(R Z6978 u92 92),(R u26 Z1408 26),(R u26 Z1408 26)⟩,Z2790,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z690,(R Z6056 u92 92),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7228 u82 82) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3202 u58 58),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u83 Z951 83),Z6414,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u108 Z2163 108),(R Z7537 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3510,(R Z5041 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5093 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z995 u19 19),Z6494,(R Z995 u19 19),(R Z995 u19 19)⟩,⟨(R Z2241 u123 123),(R Z7658 u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3617⟩,⟨⟨(R Z269 u38 38),Z5323,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u32 Z1191 32),(R Z6825 u92 92),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u113 Z2534 113),Z4040⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1497,(R Z7068 u88 88),Z1497,Z1497⟩,(R u127 Z2849 127),Z4664⟩,⟨⟨Z723,Z6140,Z723,Z723⟩,⟨Z1821,(R (R Z7399 u88 88) u92 92),Z1821,Z1821⟩,(R u127 Z3256 127),(R (R (R Z4928 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5159 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u81 81),(R Z6620 u116 116),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2348,Z7783,Z2348,Z2348⟩,Z3686⟩,⟨⟨Z300,(R (R Z5383 u38 38) u102 102),Z300,Z300⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6887 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2632 113),Z4180⟩,⟨⟨(R u79 Z555 79),(R (R Z5803 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1519 26),Z7118,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2958 113),Z4765⟩,⟨⟨(R u79 Z750 79),(R Z6196 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),(R Z7458 u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3357,(R (R (R Z4957 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z5204,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1089,Z6737,Z1089,Z1089⟩,Z2384,Z3765⟩,⟨⟨Z353,(R Z5466 u100 100),Z353,Z353⟩,⟨(R (R Z1363 u19 19) u31 31),(R Z6943 u116 116),(R (R Z1363 u19 19) u31 31),(R (R Z1363 u19 19) u31 31)⟩,(R u113 Z2743 113),Z4324⟩,⟨⟨(R u79 Z646 79),(R Z5974 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z7192 u82 82),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,(R u127 Z3162 127),(R Z4803 u100 100)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6340 u116 116),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2084,(R Z7514 u88 88),Z2084,Z2084⟩,Z3439,(R (R (R Z5021 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5276 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1127 u82 82),Z6783,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u127 (R u79 Z2447 79) 127),Z3832⟩,⟨⟨(R u1 Z426 1),(R (R Z5618 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1468 u31 31),Z6983,(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R Z2800 u102 102),(R Z4564 u100 100)⟩,⟨⟨Z697,Z6066,Z697,Z697⟩,⟨(R Z1737 u38 38),(R (R (R Z7235 u82 82) u92 92) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u122 Z3210 122),Z4886⟩,⟨⟨(R u83 (R Z964 u81 81) 83),(R Z6438 u116 116),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u122 Z2172 122),(R Z7562 u88 88),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3536,(R Z5050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5118 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z6520,Z1025,Z1025⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z7685 u92 92) u116 116),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3632⟩,⟨⟨Z275,(R (R Z5343 u38 38) u102 102),Z275,Z275⟩,⟨(R u32 Z1197 32),(R Z6836 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2541,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5771 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1502 32),(R Z7084 u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2859,Z4692⟩,⟨⟨(R u15 Z731 15),(R Z6160 u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z7405 u88 88),Z1871,Z1871⟩,(R u63 Z3266 63),(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5164 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z6692 u116 116),Z1077,Z1077⟩,Z2354,Z3719⟩,⟨⟨(R u15 Z309 15),(R (R Z5387 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1289 26),(R (R Z6903 u82 82) u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R Z2669 u60 60),(R (R Z4219 u38 38) u102 102)⟩,⟨⟨Z579,(R (R Z5811 u38 38) u102 102),Z579,Z579⟩,⟨Z1536,Z7124,Z1536,Z1536⟩,(R u124 (R u122 Z3003 122) 124),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R u79 Z755 79),(R Z6204 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2010 104),(R Z7490 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3378,(R Z4965 u76 76)⟩⟩,⟨⟨⟨Z158,Z5215,Z158,Z158⟩,⟨Z1093,Z6744,Z1093,Z1093⟩,(R Z2395 u102 102),Z3793⟩,⟨⟨(R Z375 u40 40),(R (R Z5474 u38 38) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6949 u88 88),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2753,Z4360⟩,⟨⟨(R u79 Z657 79),(R Z6018 u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R u127 Z3166 127),(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6370 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2131,(R Z7520 u88 88),Z2131,Z2131⟩,Z3456,(R (R (R Z5025 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5280 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u31 31),(R Z6793 u88 88),(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R (R Z2479 u40 40) u44 44),Z3868⟩,⟨⟨(R u65 Z441 65),(R (R Z5622 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R Z6998 u116 116),Z1478,Z1478⟩,(R Z2804 u102 102),(R Z4580 u100 100)⟩,⟨⟨Z706,(R Z6090 u116 116),Z706,Z706⟩,⟨(R Z1762 u100 100),(R (R Z7245 u82 82) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u122 Z3222 122),(R Z4904 u76 76)⟩,⟨⟨(R u83 (R Z969 u81 81) 83),(R Z6450 u92 92),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R u108 Z2177 108),(R (R Z7575 u92 92) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3566,(R Z5063 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5137,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1052,Z6540,Z1052,Z1052⟩,⟨Z2327,Z7695,Z2327,Z2327⟩,Z3641⟩,⟨⟨Z287,(R (R Z5354 u38 38) u102 102),Z287,Z287⟩,⟨(R u32 Z1202 32),Z6844,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u49 Z2547 49),(R Z4108 u76 76)⟩,⟨⟨(R Z510 u90 90),(R (R Z5789 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1507 26),(R Z7089 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u104 Z2888 104),(R Z4733 u76 76)⟩,⟨⟨(R u79 Z742 79),(R (R Z6180 u82 82) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R Z7423 u92 92),Z1912,Z1912⟩,(R u63 (R u32 Z3273 32) 63),(R (R (R Z4943 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z88,Z5175,Z88,Z88⟩,⟨Z1081,Z6716,Z1081,Z1081⟩,Z2361,Z3756⟩,⟨⟨(R u79 Z334 79),Z5399,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1294 26),(R Z6908 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u49 Z2707 49),(R Z4276 u100 100)⟩,⟨⟨(R Z589 u44 44),Z5840,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1549 u90 90) u96 96),Z7131,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z3124,(R (R Z4790 u38 38) u102 102)⟩,⟨⟨(R u15 Z760 15),(R (R Z6224 u82 82) u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2066 104),(R (R Z7503 u88 88) u92 92),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3395,(R Z4987 u76 76)⟩⟩,⟨⟨⟨Z164,Z5243,Z164,Z164⟩,⟨Z1110,(R (R Z6752 u82 82) u92 92),Z1110,Z1110⟩,(R Z2399 u102 102),Z3800⟩,⟨⟨(R u104 Z383 104),(R (R Z5480 u38 38) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1400 32),(R (R Z6956 u88 88) u116 116),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R Z2778 u38 38),Z4444⟩,⟨⟨Z671,(R Z6036 u82 82),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7209 u82 82) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3198 u58 58),(R Z4865 u100 100)⟩,⟨⟨Z887,(R Z6396 u88 88),Z887,Z887⟩,⟨Z2141,(R (R Z7528 u88 88) u116 116),Z2141,Z2141⟩,Z3489,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5295,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u83 Z1168 83),(R Z6797 u88 88),(R u83 Z1168 83),(R u83 Z1168 83)⟩,(R u49 Z2524 49),Z3886⟩,⟨⟨(R u65 Z450 65),(R (R Z5677 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z7034 u116 116),Z1482,Z1482⟩,(R u63 Z2815 63),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨Z712,Z6112,Z712,Z712⟩,⟨Z1789,(R Z7253 u82 82),Z1789,Z1789⟩,(R u63 Z3233 63),(R Z4916 u76 76)⟩,⟨⟨Z983,(R Z6460 u92 92),Z983,Z983⟩,⟨(R u122 Z2181 122),(R Z7641 u92 92),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3579,Z5070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5081,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R (R Z6484 u92 92) u116 116),Z988,Z988⟩,⟨(R u108 Z2217 108),(R Z7654 u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3614⟩,⟨⟨Z247,(R (R Z5318 u38 38) u102 102),Z247,Z247⟩,⟨Z1188,(R Z6819 u92 92),Z1188,Z1188⟩,(R u113 Z2530 113),Z4028⟩,⟨⟨Z472,(R (R (R Z5754 u38 38) u100 100) u102 102),Z472,Z472⟩,⟨Z1494,(R Z7049 u82 82),Z1494,Z1494⟩,(R u127 Z2841 127),Z4640⟩,⟨⟨Z720,Z6132,Z720,Z720⟩,⟨(R Z1814 u100 100),(R Z7279 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3241 63),(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5156 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1069,Z6572,Z1069,Z1069⟩,⟨Z2344,Z7735,Z2344,Z2344⟩,Z3680⟩,⟨⟨(R Z297 u102 102),(R Z5379 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1251,Z6870,Z1251,Z1251⟩,(R u122 (R u113 Z2575 113) 122),(R Z4152 u100 100)⟩,⟨⟨(R u15 Z531 15),(R (R Z5798 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1514 32),(R Z7112 u92 92),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u122 (R u113 Z2947 113) 122),(R Z4750 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z6190 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z7442,Z1923,Z1923⟩,Z3321,(R Z4948 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5198 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1086,Z6722,Z1086,Z1086⟩,Z2377,Z3762⟩,⟨⟨(R u79 Z344 79),Z5414,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1305 26),Z6935,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u113 Z2733 113),Z4300⟩,⟨⟨(R u15 Z622 15),Z5960,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7188 u82 82) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3152 127),Z4798⟩,⟨⟨(R u15 Z765 15),(R Z6302 u92 92),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z7510 u88 88) u92 92),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3434,(R (R Z5014 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5271 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6762 u82 82),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3829⟩,⟨⟨(R u104 Z397 104),Z5505,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u32 Z1411 32),(R (R Z6979 u92 92) u116 116),(R u32 Z1411 32),(R u32 Z1411 32)⟩,Z2792,Z4500⟩,⟨⟨Z691,Z6058,Z691,Z691⟩,⟨(R Z1733 u38 38),(R (R Z7229 u82 82) u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R Z3203 u58 58),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R u83 Z952 83),Z6416,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R u122 (R u108 Z2165 108) 122),(R Z7553 u88 88),(R u122 (R u108 Z2165 108) 122),(R u122 (R u108 Z2165 108) 122)⟩,Z3517,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z6498,Z996,Z996⟩,⟨(R u108 Z2269 108),(R (R Z7664 u92 92) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3618⟩,⟨⟨(R Z270 u38 38),Z5324,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1192,(R (R Z6826 u92 92) u116 116),Z1192,Z1192⟩,(R u113 Z2535 113),(R Z4052 u76 76)⟩,⟨⟨Z481,(R (R (R Z5760 u38 38) u100 100) u102 102),Z481,Z481⟩,⟨Z1499,Z7071,Z1499,Z1499⟩,(R u127 Z2850 127),Z4676⟩,⟨⟨(R u15 Z726 15),Z6148,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,(R Z7400 u88 88),Z1822,Z1822⟩,(R u127 Z3260 127),(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5160 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u81 81),(R Z6662 u116 116),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2349,(R Z7794 u116 116),Z2349,Z2349⟩,Z3688⟩,⟨⟨(R u15 Z302 15),(R (R Z5384 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6889 u92 92),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 (R u83 Z2633 83) 113),Z4188⟩,⟨⟨(R u79 Z556 79),(R (R Z5804 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z7119,Z1520,Z1520⟩,(R u124 (R u122 Z2992 122) 124),Z4768⟩,⟨⟨(R u79 Z751 79),(R Z6198 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2006 104),Z7459,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3359,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5205,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1090,Z6738,Z1090,Z1090⟩,Z2386,Z3769⟩,⟨⟨Z356,(R Z5470 u100 100),Z356,Z356⟩,⟨(R Z1364 u31 31),Z6944,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2744 113),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u79 Z647 79),Z5978,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z7193 u82 82),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R u127 Z3163 127),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u79 Z786 79),(R Z6350 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2108,(R Z7516 u88 88),Z2108,Z2108⟩,Z3451,(R (R (R Z5022 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5277 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6784,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,Z2454,Z3854⟩,⟨⟨(R u65 Z434 65),(R (R Z5619 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1469 u31 31),(R Z6989 u116 116),(R Z1469 u31 31),(R Z1469 u31 31)⟩,Z2801,(R Z4568 u100 100)⟩,⟨⟨Z702,Z6068,Z702,Z702⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z7236 u82 82) u92 92),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z3212,Z4888⟩,⟨⟨(R u83 (R Z965 u81 81) 83),(R Z6440 u116 116),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u122 (R u108 Z2174 108) 122),(R (R Z7564 u88 88) u116 116),(R u122 (R u108 Z2174 108) 122),(R u122 (R u108 Z2174 108) 122)⟩,Z3538,(R Z5053 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5129 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z6524 u116 116),Z1046,Z1046⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7688,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3633⟩,⟨⟨Z276,Z5345,Z276,Z276⟩,⟨Z1198,Z6837,Z1198,Z1198⟩,(R u49 Z2542 49),(R Z4096 u76 76)⟩,⟨⟨(R Z507 u76 76),(R Z5773 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1503 32),(R Z7085 u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2872,Z4700⟩,⟨⟨(R u15 Z732 15),Z6164,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),(R Z7407 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3267 63),(R Z4937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5165,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1078,(R Z6702 u116 116),Z1078,Z1078⟩,Z2355,Z3721⟩,⟨⟨(R u15 Z320 15),(R (R Z5389 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1290 26),(R (R Z6905 u82 82) u92 92),(R u26 Z1290 26),(R u26 Z1290 26)⟩,Z2670,(R (R Z4220 u38 38) u102 102)⟩,⟨⟨Z586,(R (R Z5813 u38 38) u102 102),Z586,Z586⟩,⟨Z1546,(R Z7125 u116 116),Z1546,Z1546⟩,(R u124 (R u122 Z3005 122) 124),Z4781⟩,⟨⟨(R u79 Z757 79),(R Z6212 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z7499 u88 88),Z2029,Z2029⟩,Z3380,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨Z159,Z5218,Z159,Z159⟩,⟨Z1094,(R Z6745 u116 116),Z1094,Z1094⟩,(R Z2396 u102 102),Z3794⟩,⟨⟨(R Z376 u40 40),(R (R Z5475 u38 38) u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z6950 u88 88),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,Z2768,Z4368⟩,⟨⟨(R u79 Z658 79),(R Z6020 u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7204 u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3175,Z4835⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6380 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2133,(R Z7522 u88 88),Z2133,Z2133⟩,Z3460,(R (R (R Z5026 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5281 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1154 u19 19) u31 31),(R (R Z6794 u88 88) u92 92),(R (R Z1154 u19 19) u31 31),(R (R Z1154 u19 19) u31 31)⟩,(R u108 (R u104 Z2491 104) 108),Z3874⟩,⟨⟨(R u65 Z446 65),(R (R Z5624 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,Z6999,Z1479,Z1479⟩,(R Z2805 u102 102),(R Z4588 u100 100)⟩,⟨⟨Z708,(R Z6092 u116 116),Z708,Z708⟩,⟨Z1765,(R Z7246 u82 82),Z1765,Z1765⟩,Z3223,(R Z4905 u76 76)⟩,⟨⟨Z970,(R Z6451 u92 92),Z970,Z970⟩,⟨(R u122 (R u108 Z2178 108) 122),Z7584,(R u122 (R u108 Z2178 108) 122),(R u122 (R u108 Z2178 108) 122)⟩,Z3572,(R (R Z5064 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5148 u38 38) u100 100) u102 102),Z35,Z35⟩,⟨Z1053,(R Z6558 u116 116),Z1053,Z1053⟩,⟨Z2329,Z7701,Z2329,Z2329⟩,Z3642⟩,⟨⟨Z290,Z5356,Z290,Z290⟩,⟨Z1235,Z6846,Z1235,Z1235⟩,(R u49 Z2548 49),(R Z4112 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5792 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1510,(R Z7091 u88 88),Z1510,Z1510⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z4735 u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6182 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R (R Z7431 u92 92) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 (R u32 Z3274 32) 63),(R Z4944 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5177,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1082,(R Z6717 u88 88),Z1082,Z1082⟩,Z2364,Z3758⟩,⟨⟨(R u79 Z335 79),Z5400,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1296 26),(R (R Z6914 u82 82) u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u49 Z2719 49),(R (R Z4280 u38 38) u102 102)⟩,⟨⟨(R Z590 u44 44),Z5847,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1551 u90 90),(R Z7134 u116 116),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u63 Z3127 63),Z4792⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6226 u82 82),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u104 Z2076 104),(R (R Z7504 u88 88) u92 92),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3397,(R Z4988 u76 76)⟩⟩,⟨⟨⟨Z173,Z5246,Z173,Z173⟩,⟨Z1111,(R Z6753 u82 82),Z1111,Z1111⟩,(R Z2400 u102 102),Z3810⟩,⟨⟨(R u104 Z386 104),Z5488,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1402,(R Z6957 u88 88),Z1402,Z1402⟩,Z2781,Z4456⟩,⟨⟨Z680,(R Z6046 u88 88),Z680,Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3199 u58 58),(R Z4867 u100 100)⟩,⟨⟨(R u83 Z948 83),Z6406,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z2143,(R Z7529 u88 88),Z2143,Z2143⟩,Z3491,(R Z5035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5307,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R Z6802 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2525 113),Z3980⟩,⟨⟨(R u65 Z452 65),(R (R Z5679 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z7039 u82 82) u88 88),Z1490,Z1490⟩,(R u63 Z2826 63),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z714,(R Z6116 u88 88),Z714,Z714⟩,⟨Z1808,(R (R Z7254 u82 82) u116 116),Z1808,Z1808⟩,(R u63 Z3234 63),(R Z4917 u76 76)⟩,⟨⟨Z984,(R Z6464 u92 92),Z984,Z984⟩,⟨(R u122 Z2182 122),(R Z7643 u92 92),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3589,Z5072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19453 ok19453)
