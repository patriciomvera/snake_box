import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 1080973871933161496) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 1638520) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 12348686392) (lf 16577880275) (lf 16577880275))) (node (node (lf 84122371432581) (lf 1008895937198424092) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971407) (lf 123155772080156) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248956297302) (lf 14966636582) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329366109) (lf 828760195219259442) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035389081661512728584) (lf 10939727936) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1515700) (lf 98960341893164) (lf 1515700) (lf 1515700)) (node (lf 1153045214564941984) (lf 14965997648) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326211)) (node (node (lf 10537361547) (lf 9664200720) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 837768491032854580) (lf 581699) (lf 581699)) (node (lf 131957033582820) (lf 828739303156154380) (lf 131957033582820) (lf 131957033582820)) (lf 3522875))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 85764860084252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 117661569302606) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 134153036005436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403029131) (lf 123158389325864) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 131948911886376) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510733373595) (lf 14966898758) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 8560181064089500958776) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 102262634922028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547)) (lf 3195157)) (node (node (lf 51131384569869) (lf 8855401004873196158992) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 524342) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 15570108436) (lf 68727060930667) (lf 68727060930667)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 85769960390684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16443400389) (lf 15033368672) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077753) (lf 13288439878) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887652997285959254020) (lf 119857706909740) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950966136882) (lf 102258876825640) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218715) (lf 884799) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 8560280143281303289912) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 1008923977362178134) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977645) (lf 138551887888428) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 270359) (lf 83570937102360) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 102262634971194) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 11140726822) (lf 16175194319) (lf 16175194319)) (lf 3162451))) (node (node (node (lf 11208417415) (lf 878300893584719896) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 102265050841116) (lf 59926403964941) (lf 59926403964941)) (node (lf 103366625961301253300994070) (lf 14966390792) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255266875) (lf 15570108504) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956875) (lf 1335350) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558569) (lf 14630469672) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1099000916034355242) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 127550328864848) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054252196339615170568) (lf 8264843985735028801552) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1135011022429913244) (lf 119854821228588) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781927) (lf 91268860657676) (lf 16577781927) (lf 16577781927)) (lf 3506479)) (node (node (lf 1564823) (lf 9297969744653746339864) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 138551887888448) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242064) (lf 11409391658) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3277149)))) (node (node (node (node (lf 548869) (lf 3260781) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 117657945423896) (lf 15100813457) (lf 15100813457)) (node (lf 999912930287337614) (lf 1008919579651211342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 127555697705016) (lf 16309182643) (lf 16309182643))) (node (node (lf 684626317392527492) (lf 107214463729704) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1966254) (lf 8265069172313467502620) (lf 1966254) (lf 1966254)) (node (lf 1794139) (lf 12819251250) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 8117414170323392626744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88520417976457) (lf 113263121031246) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 1008905279020367916) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 115455096979538) (lf 942181) (lf 942181)) (lf 3293449)) (node (node (lf 14698111123) (lf 981894679593959440) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 13423247412) (lf 1630403) (lf 1630403)) (node (lf 131957033566408) (lf 76971720179724) (lf 131957033566408) (lf 131957033566408)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 10469310492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512451469747699730) (lf 13825409102) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 115461874925636) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624270987) (lf 138549404860456) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376418857106) (lf 109962840096808) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191345281055680184474) (lf 778320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 909828285704781880) (lf 1056887) (lf 1056887))) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227823600260169882) (lf 113254932676652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (lf 3375385)) (node (node (lf 103914386186381) (lf 900805697581842456) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504384708614) (lf 113263120072758) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 101162317971476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 734172510832263184) (lf 1006706695) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 95667980976156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16376365266) (lf 16912449656) (lf 16376365266) (lf 16376365266)) (node (lf 113643749955258445950943288) (lf 13556711498) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 702640716170477700) (lf 138549404860460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702859493557) (lf 113254932676648) (lf 134702859493557) (lf 134702859493557)) (node (lf 139103053766813) (lf 16376127604) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 1098979471933669432) (lf 2056383) (lf 2056383))) (node (node (lf 14429642899) (lf 123158389522528) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 15033172012) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 221207) (lf 83567179038744) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 1135017069743407162) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 11140956198) (lf 16040911055) (lf 16040911055)) (lf 3359063))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (node (lf 1351139265865949196) (lf 10469507100) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 135804116164807) (lf 14966423564) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 14764834908) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 123156241842230) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 16912449576) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555800657) (lf 122607492759602) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657838145) (lf 1098999263142838352) (lf 8657838145) (lf 8657838145))) (node (node (lf 101715631349897) (lf 1008885487810969616) (lf 101715631349897) (lf 101715631349897)) (node (lf 532543) (lf 138546787581996) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 103363488743436) (lf 66528037642343) (lf 66528037642343)) (lf 3309875)) (node (node (lf 8191210140627507527822) (lf 102264782405656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 15033172032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952553) (lf 107764085456946) (lf 17248952553) (lf 17248952553)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 10201530392) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 117661166927958) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867109) (lf 108864268189756) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 900803498022609028) (lf 10939269160) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1466419) (lf 98959536521256) (lf 1466419) (lf 1466419)) (node (lf 104575551798932480008470554) (lf 14966784056) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245757) (lf 7453367412465659838520) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 720655664502898824) (lf 123158725681248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648939) (lf 442412) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 1098993770618060882) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 117657408552976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178127595151426) (lf 117659824472116) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742763) (lf 11945787412) (lf 7315742763) (lf 7315742763)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 810733698323677212) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 8121147507) (lf 13154222148) (lf 8121147507) (lf 8121147507))) (node (node (lf 7453250302387237781643) (lf 10939269164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 837768490630152232) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 14966997074) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 1044936275599687736) (lf 1007711) (lf 1007711))) (node (node (lf 10182836929063844724740) (lf 1335416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738222026781) (lf 138546787123244) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 103363220307976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077)) (node (node (lf 121508719763613) (lf 9297861658262689251352) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023060679) (lf 13422755894) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314358828) (lf 7248478228) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342667))) (node (node (node (lf 4764852231) (lf 10939924496) (lf 4764852231) (lf 4764852231)) (node (lf 129205167022219) (lf 810733699129049116) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 963883578008715342) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 14093533264) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85771370446980) (lf 98966985687092) (lf 85771370446980) (lf 85771370446980)) (node (lf 134153036562613) (lf 1638440) (lf 134153036562613) (lf 134153036562613)) (node (lf 16980353181) (lf 1004400584578973734) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 1044938474623008828) (lf 1958079) (lf 1958079))) (node (node (lf 48929945346057) (lf 684626311821590544) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723570810909) (lf 963883575726948396) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 7748524298456525225992) (lf 6912794663) (lf 6912794663)) (lf 3326251)) (node (node (lf 1319063) (lf 963853888912719896) (lf 1319063) (lf 1319063)) (node (lf 1044945627757707400) (lf 9298167921729048674362) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 103365502009386) (lf 1974385) (lf 1974385)) (lf 3178841))) (node (node (node (lf 9739988966106397196292) (lf 107212585238552) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 1134992876326354972) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999917328870719638) (lf 1004418175020449804) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 828753596807315494) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 102265520652346) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 123153356161064) (lf 66524816023605) (lf 66524816023605)) (node (lf 70925010280529) (lf 1004418178912763974) (lf 70925010280529) (lf 70925010280529)) (lf 141304157569248)) (node (node (lf 101165338640520) (lf 9664036880) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564859) (lf 13423198254) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 9395896332) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 6509830173) (lf 1008889885857677336) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 1080987063388209216) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 11946098738) (lf 7852679219) (lf 7852679219)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 8855401009271242670104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271053890756686) (lf 123158725066848) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724918087124272316468) (lf 12617187388) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5033271307) (lf 1335336) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319406406267060242) (lf 360488) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733439179) (lf 13153894463) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 882806689282687032) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5570453523) (lf 138551888470140) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 102258876825644) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 127550328922200) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 18143888187405) (lf 9664659472) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 138550545711156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 13288128532) (lf 16846250187) (lf 16846250187)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 109961632120860) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 131956025983066) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 115462009143366) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559941) (lf 1597484) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538930286613) (lf 4295409704) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057693) (lf 14764728412) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 945857084065988664) (lf 2105595) (lf 2105595))) (node (node (lf 1677910035) (lf 963883583041880142) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860085) (lf 119860189937708) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 9127460872) (lf 7047258181) (lf 7047258181)) (lf 3440927)) (node (node (lf 990895282853224602) (lf 109961363652632) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8486466157489772093634) (lf 1008923970718318646) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 103365233573926) (lf 7449731119) (lf 7449731119)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 1008892084880850972) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 65426915254343) (lf 1080981566367072342) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 884816) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301739535) (lf 1008913530995081268) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 13422755880) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1044926379995160614) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 9003056046445689634876) (lf 8658067569) (lf 8658067569))) (node (node (lf 48932092846101) (lf 684626316250775568) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100906021021) (lf 981902372551442476) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 74774039166984) (lf 15638257831) (lf 15638257831)) (lf 3506477)) (node (node (lf 1269911) (lf 95667712540696) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 119860189937728) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695761) (lf 11409162282) (lf 62129722695761) (lf 62129722695761)) (lf 3391835))) (node (node (node (lf 9740061028098951421956) (lf 89620667170844) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11745452175) (lf 1135017067730141212) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769431) (lf 778260) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 7231952432688632627242) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 44531361882121) (lf 1135009371618508858) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953443865) (lf 95665565057068) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471083827036192) (lf 1004418179181199434) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3227907)) (node (node (lf 3959660571) (lf 79169132609552) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 119858445107246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044840) (lf 9396125708) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359035)) (node (node (lf 4362346513) (lf 927851484602286104) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 14362935382) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 103366441533496) (lf 16577896691) (lf 16577896691)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 109961364307992) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 16913072252) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 115461069619256) (lf 16577880243) (lf 16577880243))) (node (node (lf 110510650499205) (lf 1008913529384468508) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781505959233624260750) (lf 131951865233436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549291054346977304) (lf 12819185706) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727329366077) (lf 7231970454783723536440) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035389081661512712200) (lf 138549404860480) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12416614552) (lf 109963242799148) (lf 12416614552) (lf 12416614552)) (node (lf 140752589668512) (lf 7248535632) (lf 140752589668512) (lf 140752589668512)) (lf 3178761)) (node (node (lf 12550643867) (lf 1008885487811166224) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 9297996781644673400884) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 8560117989505461846028) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 837755296490520604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 119860592590926) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662517) (lf 108864805060676) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476770955) (lf 131952334995496) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376486105250) (lf 8053424168) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 138003407855819) (lf 13556768842) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054572732) (lf 891813888537444408) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161436819) (lf 14631329882) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 1135009369000722476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 9126969352) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 85835946946058649289785356) (lf 702645107706527768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736550504854511682) (lf 117653516058678) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792478765) (lf 884756) (lf 68726792478765) (lf 68726792478765)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622626) (lf 1134992876326191132) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16443482309) (lf 138553498501216) (lf 16443482309) (lf 16443482309)) (node (lf 66528305946681) (lf 134153707094086) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887652997286160605188) (lf 123156241842220) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103916265447603) (lf 1135009369000722472) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709890977949) (lf 1564780) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 9003002001051137835064) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 1008926174237950042) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 13825065004) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 9127690248) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 270351) (lf 783709901133545496) (lf 270351) (lf 270351)) (node (lf 128106595147973) (lf 1135009369000771642) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194287) (lf 11140792358) (lf 16175194287) (lf 16175194287)) (lf 3195219))) (node (node (node (lf 13355901063) (lf 89620398653464) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 837755300651417628) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215151126) (lf 1044909887320743944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 884824) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 1597494) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 15033172008) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1004411580500721714) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 134148203937872) (lf 8658034753) (lf 8658034753))) (node (node (lf 84628054252200188107210760) (lf 79167790317584) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551150198940) (lf 123153356161068) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 93467883945996) (lf 15503777959) (lf 15503777959)) (lf 3522863)) (node (node (lf 1826967) (lf 83567179120664) (lf 1826967) (lf 1826967)) (node (lf 129207314768011) (lf 13825065024) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323209296) (lf 134151828045866) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3318163)))) (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 319523) (lf 119856968712216) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 113263120416846) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 12348915768) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 900799099506311300) (lf 10939187240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 9298167905236374257692) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278219) (lf 11946156082) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8560136028093227171896) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731940489) (lf 117661167280214) (lf 9731940489) (lf 9731940489)) (node (lf 33539064487979) (lf 1080962874132037676) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 122609640079442) (lf 876647) (lf 876647)) (lf 3326217)) (node (node (lf 12550627467) (lf 1008916277358231568) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 963880283500363828) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 990868890010124300) (lf 1925227) (lf 1925227)) (lf 3473729))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 126455045701766) (lf 927827290380107804) (lf 126455045701766) (lf 126455045701766)) (node (lf 12470512453668770955282) (lf 138552290541646) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443547829) (lf 13154058308) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476885643) (lf 107214061027372) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 11677319208) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 1826896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 909828287046959160) (lf 1056879) (lf 1056879))) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 117653516058668) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 93467615510536) (lf 1990851) (lf 1990851)) (lf 3424537)) (node (node (lf 121506572230797) (lf 85772107743256) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 117661166649398) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429734148749317144620) (lf 103359462211604) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162443))) (node (node (node (lf 2617319431) (lf 89619861700624) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 8264925057125391384604) (lf 102816082649227) (lf 102816082649227)) (node (lf 16376283332) (lf 8043744299713359953998) (lf 16376283332) (lf 16376283332)) (node (lf 113643749955258445950812216) (lf 127556905664586) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 702640716170477700) (lf 11678277678) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103366442524850) (lf 123151745286184) (lf 103366442524850) (lf 103366442524850)) (node (lf 16980386013) (lf 16375513183) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 103359999246396) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 1135030262339436640) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 16107044908) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 828737105475076104) (lf 7449944167) (lf 7449944167)) (lf 3244331)) (node (node (lf 221199) (lf 109961363685400) (lf 221199) (lf 221199)) (node (lf 127556839325892) (lf 123157785346106) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911023) (lf 134151559610406) (lf 16040911023) (lf 16040911023)) (lf 3424599))) (node (node (node (lf 22541666164743) (lf 10201096216) (lf 22541666164743) (lf 22541666164743)) (node (lf 1433647) (lf 927827290380304412) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1004400582834143244) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 15570141288) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 123158389325878) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 1008919572671741992) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555800609) (lf 107758515585092) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050865) (lf 1099005860212703312) (lf 17249050865) (lf 17249050865))) (node (node (lf 828750302635278472) (lf 1134986279256391696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516155) (lf 6862999539014284247086) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 107761535320076) (lf 66527500754985) (lf 66527500754985)) (lf 3326259)) (node (node (lf 2214830105) (lf 109961363849240) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 16107044928) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541480) (lf 108863597101106) (lf 140753663541480) (lf 140753663541480)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 138548666662936) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 1008926176720978010) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 111063291478076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1138699) (lf 4496818216) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 3624239144) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 12616982588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 882806687403638840) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1204243) (lf 131954818703472) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 123151745204268) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 1099000918718709842) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 1286173) (lf 119856431841296) (lf 1286173) (lf 1286173)) (node (lf 178125514752004) (lf 119858847760436) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 12348489748) (lf 7181262891) (lf 7181262891)) (lf 3178821))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 85765531205660) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309248211) (lf 14362280022) (lf 16309248211) (lf 16309248211)) (node (lf 8121147479) (lf 134153572876356) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 13423108140) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 98960341893160) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057755) (lf 1564760) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 101162318168120) (lf 974959) (lf 974959))) (node (node (lf 10182836931262867980292) (lf 1597560) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723839311931) (lf 1638444) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 121508719730829) (lf 83565836828696) (lf 121508719730829) (lf 121508719730829)) (node (lf 118210990497927) (lf 13825065014) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 93469628776486) (lf 1957999) (lf 1957999)) (lf 3490127))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 837765199679471754) (lf 98966515908636) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106587207) (lf 8265123242996786741326) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 720976) (lf 2056315) (lf 2056315))) (node (node (lf 85771571798148) (lf 98966985769012) (lf 85771571798148) (lf 85771571798148)) (node (lf 30239992635415) (lf 113263120072744) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135030266232520860) (lf 1004413778718703654) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 1098981670956761148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48930482233365) (lf 684626312492679184) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723570745373) (lf 1008919572671741996) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040927463) (lf 74772696924168) (lf 16040927463) (lf 16040927463)) (lf 3375405)) (node (node (lf 1319055) (lf 1008889885857513496) (lf 1319055) (lf 1319055)) (node (lf 127556839325832) (lf 1135009369001230394) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129856946281) (lf 107763548586026) (lf 62129856946281) (lf 62129856946281)) (lf 3211609))) (node (node (node (lf 9740061023700435124228) (lf 89620666974236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 13423050780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 122604942458892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 828753598149492774) (lf 16846250171) (lf 16846250171))) (node (node (lf 7600842263877932630150) (lf 12483584058) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638497305) (lf 95661806960684) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287299617) (lf 122608834773062) (lf 53332287299617) (lf 53332287299617)) (lf 3162371)) (node (node (lf 828750302635278472) (lf 1008885487811002384) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564847) (lf 963880283097710638) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 9395961868) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473719)) (node (node (lf 2214797329) (lf 83570937298968) (lf 2214797329) (lf 2214797329)) (node (lf 61028331806795) (lf 1135030259721961536) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255332435) (lf 127555295051826) (lf 8255332435) (lf 8255332435)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 30239321546759) (lf 8855446045267516456984) (lf 30239321546759) (lf 30239321546759)) (node (lf 1513262256791076880) (lf 1135030264822464608) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724936101522781798452) (lf 120958896275516) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2885804043) (lf 117660831105064) (lf 2885804043) (lf 2885804043)) (node (lf 102816485367955) (lf 113254932512808) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139091) (lf 13154902084) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 7748524324844804292664) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013723795) (lf 13825761358) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 109963645501484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 14966161496) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369576645) (lf 8855401024664405458996) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 13556596756) (lf 16846250155) (lf 16846250155)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 10469343260) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 14630715482) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 13288276038) (lf 16577781975) (lf 16577781975))) (node (node (lf 24740957921293) (lf 113260637044780) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524332597) (lf 13422215208) (lf 64325524332597) (lf 64325524332597)) (node (lf 1567320846489067610) (lf 14967079004) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105591) (lf 9002956965054864048184) (lf 2105591) (lf 2105591))) (node (node (lf 1677910023) (lf 1008919577168183374) (lf 1677910023) (lf 1677910023)) (node (lf 33539064438813) (lf 123158724870188) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 115457848393736) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 990895282651873420) (lf 10200875032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7896134315035445444742) (lf 123153356161078) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110620845065368920025317422) (lf 107763280150566) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260753))) (node (node (node (lf 13355786375) (lf 89620398571544) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 85769960472604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106488855) (lf 1080987063925211232) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 16375513168) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301723147) (lf 102265520603190) (lf 5301723147) (lf 5301723147)) (node (lf 35737953558581) (lf 138551887888424) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 1099000915765919782) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 107759387934788) (lf 8658067553) (lf 8658067553))) (node (node (lf 48932092846089) (lf 702640709391581200) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100905971869) (lf 1008923970718318636) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911047) (lf 9003001974662858768392) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 1269903) (lf 810731500105793560) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 123158724870208) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186193) (lf 11409227818) (lf 70926084186193) (lf 70926084186193)) (lf 3440987))) (node (node (node (lf 84122371432583) (lf 10940022812) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040452267) (lf 113260167282716) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 1826836) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732019261) (lf 828755795293700138) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10035172900632860393480) (lf 1335360) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023593) (lf 1135002771930857516) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589668572) (lf 122609103208522) (lf 140752589668572) (lf 140752589668572)) (lf 3260675)) (node (node (lf 6107144219) (lf 9664118800) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 123156980039726) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860028456) (lf 134149814779916) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3391803)) (node (node (lf 6509830161) (lf 963880281621315608) (lf 6509830161) (lf 6509830161)) (node (lf 100948774286038799349235726) (lf 14631370842) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 107764488110136) (lf 16846332147) (lf 16846332147)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 1135017067461705752) (lf 10805780625) (lf 10805780625)) (node (lf 131405532717199) (lf 963883583377424462) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 12348751928) (lf 16846315731) (lf 16846315731))) (node (node (lf 110511187370117) (lf 1134996726765027356) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174669969) (lf 10469965852) (lf 16174669969) (lf 16174669969)) (node (lf 1549304248486510616) (lf 11409285162) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68727329235005) (lf 7748479288848530505784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956877) (lf 1638563) (lf 9731956877) (lf 9731956877)) (node (lf 1515672) (lf 12080021548) (lf 1515672) (lf 1515672)) (node (lf 843877) (lf 14966161488) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 14698127515) (lf 79172890787856) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 12080119860) (lf 680003) (lf 680003)) (node (lf 128108541542600) (lf 9002839847275296391180) (lf 128108541542600) (lf 128108541542600)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 85766202261532) (lf 95668720124038) (lf 95668720124038)) (node (lf 12470512453668972421186) (lf 123159127523406) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 111063828348996) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624254603) (lf 10939727912) (lf 13624254603) (lf 13624254603)) (node (lf 1089970077883973778) (lf 138546786959400) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 120410684874907) (lf 14966931530) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 9002902921859335503928) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 945853788618670227) (lf 15033172003) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227824150620029082) (lf 13422297132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 74772159561736) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 85837127663781805736280084) (lf 702645108377616408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 8053588022) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 16375513108) (lf 68727060930605) (lf 68727060930605)) (lf 3260743))) (node (node (node (lf 107761535877253) (lf 3506559) (lf 107761535877253) (lf 107761535877253)) (node (lf 90068884478223274941366282) (lf 783712101364776988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134155184259268) (lf 16107110512) (lf 134155184259268) (lf 134155184259268)) (node (lf 70926621024345) (lf 13556645962) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 86321394720907) (lf 123158389325868) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025331) (lf 13422297128) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353243) (lf 884831) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 1044936275868319800) (lf 2056431) (lf 2056431))) (node (node (lf 10268893319) (lf 1008926176385433690) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311925) (lf 14362001452) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845)) (lf 3424553)) (node (node (lf 516129) (lf 810731499300421656) (lf 516129) (lf 516129)) (node (lf 110514274869385) (lf 981894682412531770) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 120957419880486) (lf 16040943823) (lf 16040943823)) (lf 3277139))) (node (node (node (lf 13356032135) (lf 89620398735384) (lf 13356032135) (lf 13356032135)) (node (lf 1351112876580225036) (lf 9297996768450533867548) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 103367511432038939215052822) (lf 12818939916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 16375513176) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 113260637044790) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 16107044904) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1004413779524010034) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 1044956066809086032) (lf 8657969249) (lf 8657969249))) (node (node (lf 84628054252200188107194376) (lf 79169132494864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135011022429913244) (lf 1135030259721961516) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9076870068535266164902) (lf 97865930522636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 1564815) (lf 10200989720) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212802) (lf 14362001472) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132188991568) (lf 101167015591986) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3408225)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 1008923977697722454) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 134152767569976) (lf 2007157) (lf 2007157))) (node (node (lf 900803497552822404) (lf 102265520603176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16107552912) (lf 1080949680529866780) (lf 16107552912) (lf 16107552912)) (node (lf 67626206978131) (lf 14966734898) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 846777892263657528) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805715085) (lf 117661167542358) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 1135006070465789996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1044950569250971730) (lf 942183) (lf 942183)) (lf 3178765)) (node (node (lf 14698111115) (lf 109960827437072) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1008916279774150708) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 11140382740) (lf 7449976939) (lf 7449976939)) (lf 3506497))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 1008892084880736284) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698602707) (lf 119861129461846) (lf 14698602707) (lf 14698602707)) (node (lf 1135041812513980596) (lf 120959433146436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624369291) (lf 98966985670700) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 1008901980485435432) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029609626) (lf 14094426194) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 101160975990840) (lf 1056863) (lf 1056863))) (node (node (lf 10182728842672787832836) (lf 16107462768) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738222026805) (lf 123151745286188) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 97865662087176) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 121508719730843) (lf 8264843990133075312664) (lf 121508719730843) (lf 121508719730843)) (node (lf 127007486189767) (lf 123158724870198) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314407980) (lf 5906235412) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195211))) (node (node (node (lf 4764803079) (lf 107212047745040) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 783712105122873372) (lf 129205167055019) (lf 129205167055019)) (node (lf 134155184259268) (lf 8265105228598277226574) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643491687329514818043960) (lf 13556875338) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 79174300680324) (lf 13087653934) (lf 79174300680324) (lf 79174300680324)) (node (lf 134152768102578) (lf 8053588008) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101304989) (lf 16376389748) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 990895278289190972) (lf 2023615) (lf 2023615))) (node (node (lf 963853893275631750) (lf 131954482544752) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661785629) (lf 983084) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274567) (lf 846751502105542664) (lf 7047274567) (lf 7047274567)) (lf 3260715)) (node (node (lf 86441664369572614215221262) (lf 10200907800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 110514207752328) (lf 138550948364346) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040714415) (lf 97867943788586) (lf 16040714415) (lf 16040714415)) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 13087473688) (lf 22541666164741) (lf 22541666164741)) (node (lf 61026049777679) (lf 1008892084880932892) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 860288693293219852) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 134155988795496) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 10939727926) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542185) (lf 1008923970718318632) (lf 35737953542185) (lf 35737953542185)) (node (lf 70925010313297) (lf 1004413780866187334) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050849) (lf 134148204101712) (lf 17249050849) (lf 17249050849))) (node (node (lf 87971199107208) (lf 810727101253910544) (lf 87971199107208) (lf 87971199107208)) (node (lf 516151) (lf 109962840244270) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 108861046964236) (lf 66528037642341) (lf 66528037642341)) (lf 3375413)) (node (node (lf 2214830097) (lf 10201071640) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 983104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 111062620389426) (lf 1990771) (lf 1990771)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 7896134288639582126104) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 1135026966287581274) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 12617121852) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1006739467) (lf 13423108136) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 4295327784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 12819333180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 882806687940509752) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3422724115) (lf 13423108216) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 8053506092) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 120952655151192) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 15944730714125) (lf 123154966773776) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 123157382692916) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 12616957972) (lf 16040943819) (lf 16040943819)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 837755296490553372) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698569875) (lf 138552827412566) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 111063962566726) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944059559947) (lf 13423370284) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299827) (lf 109963242799144) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555816989) (lf 1826904) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 1098979471933440056) (lf 974943) (lf 974943))) (node (node (lf 10182836931263069331460) (lf 16912769148) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064504365) (lf 113263120072748) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315726437) (lf 108860778528776) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 846764701413228684) (lf 83566507917336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127008023109831) (lf 15033172022) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 97867675353126) (lf 7584211023) (lf 7584211023)) (lf 3178833))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422562) (lf 85766202376220) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426915254355) (lf 8265123247394833252438) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615731) (lf 14764703824) (lf 8389615731) (lf 8389615731))) (node (node (lf 1171471) (lf 927840490224205876) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 117661166649384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1004418176765280294) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 990895279363031100) (lf 2105473) (lf 2105473))) (node (node (lf 31337759285257) (lf 83572547584016) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399665309) (lf 113257751363628) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577798375) (lf 74774039101448) (lf 16577798375) (lf 16577798375)) (lf 3391789)) (node (node (lf 1564833) (lf 83570937135128) (lf 1564833) (lf 1564833)) (node (lf 127556839309448) (lf 1638464) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129856946257) (lf 108863060230186) (lf 62129856946257) (lf 62129856946257)) (lf 3277145))) (node (node (node (lf 9740061028098481635332) (lf 89620667007004) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943849737030778894) (lf 981894680399265820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553853078) (lf 1099000914021089292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 846767996659007526) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187857) (lf 1008908582051905594) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 11677319212) (lf 66524279119913) (lf 66524279119913)) (node (lf 106390194929471084095537184) (lf 1044943972181205062) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3187075)) (node (node (lf 101165808427144) (lf 1134986279256424464) (lf 101165808427144) (lf 101165808427144)) (node (lf 11806208975238779568160) (lf 1008916279371497518) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960349040680) (lf 120955675049996) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506487)) (node (node (lf 4362346521) (lf 1134990677303099416) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139599) (lf 138546787582016) (lf 44535523139599) (lf 44535523139599)) (node (lf 8255332403) (lf 11946262578) (lf 8255332403) (lf 8255332403)) (lf 3260771)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 1008889887468552216) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513271052884099088) (lf 131954818089072) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724936103172250566708) (lf 127555966140476) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5033517067) (lf 119857706909736) (lf 5033517067) (lf 5033517067)) (node (lf 133603213615283) (lf 117653515894824) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439131) (lf 13154115652) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975676) (lf 891813887195267128) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161207443) (lf 13826023502) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 12482723884) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 134155384815704) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 51129237020685) (lf 7896134284241535614992) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495621) (lf 102258876825654) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 655380) (lf 15772246187) (lf 15772246187)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 58827026571307) (lf 963856087935975452) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832787653) (lf 138553095848026) (lf 14832787653) (lf 14832787653)) (node (lf 135805928259798) (lf 120959567364166) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9887580933094851559428) (lf 113262784528428) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 442408) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567320846489067548) (lf 15570108511) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105583) (lf 990893079266000952) (lf 2105583) (lf 2105583))) (node (node (lf 3691192343) (lf 1008919579315667022) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860077) (lf 131954818023468) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 9127526408) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 990895282853224588) (lf 927825091356852248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8486430125394151096454) (lf 109963645550650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 108862791794726) (lf 16175194347) (lf 16175194347)) (lf 3293521))) (node (node (node (lf 11208351879) (lf 107212584615960) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 837755296893321244) (lf 33538124898317) (lf 33538124898317)) (node (lf 65426915254295) (lf 122608834625599) (lf 65426915254295) (lf 65426915254295)) (node (lf 8255332411) (lf 14093746258) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301723143) (lf 10939269174) (lf 5301723143) (lf 5301723143)) (node (lf 31339772813353) (lf 13825065000) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 860288695306485802) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 1098986069003206724) (lf 8658067521) (lf 8658067521))) (node (node (lf 84626873552489231146975240) (lf 702640711002193936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916332548252) (lf 117655797940268) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911015) (lf 9395404812) (lf 16040911015) (lf 16040911015)) (lf 3408175)) (node (node (lf 1826971) (lf 98966247473176) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 131954818023488) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 120957688315946) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490139))) (node (node (node (lf 110510650499207) (lf 13087506460) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419407) (lf 117658213859356) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882073) (lf 127550328922132) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 8560118005998136262698) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10035389073414974177288) (lf 1597504) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023577) (lf 98959670804524) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709958095008) (lf 1099000918181838922) (lf 123709958095008) (lf 123709958095008)) (lf 3285391)) (node (node (lf 6107389979) (lf 79172890705936) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 837768490630168628) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404873) (lf 7231952416195958210572) (lf 132506789404873) (lf 132506789404873)) (lf 3440955)) (node (node (lf 6510092321) (lf 981894680130830360) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929432590) (lf 15034024032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 108863999754296) (lf 16443662547) (lf 16443662547)) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 113259898847256) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998051014) (lf 981897981886939214) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 120958627840056) (lf 16846315699) (lf 16846315699))) (node (node (lf 110511187435657) (lf 10939105320) (lf 110511187435657) (lf 110511187435657)) (node (lf 1425552) (lf 138548935098396) (lf 1425552) (lf 1425552)) (node (lf 1549304248956297240) (lf 14966669354) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 68726792364093) (lf 846777890921480248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956873) (lf 1638595) (lf 9731956873) (lf 9731956873)) (node (lf 12416614552) (lf 963869282075574316) (lf 12416614552) (lf 12416614552)) (node (lf 876645) (lf 134155384815696) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 12550627475) (lf 13422952464) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1135006070465888308) (lf 1614019) (lf 1614019)) (node (lf 131957033582792) (lf 846753701128798220) (lf 131957033582792) (lf 131957033582792)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 109961632088092) (lf 126455515504802) (lf 126455515504802)) (node (lf 12470404365078690807826) (lf 131955220676686) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664461493) (lf 13153992772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476787339) (lf 13087211560) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 95661806960680) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675210) (lf 1564752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 7748542339243313807416) (lf 1056891) (lf 1056891))) (node (node (lf 29138736029715) (lf 15033720928) (lf 29138736029715) (lf 29138736029715)) (node (lf 9224227824150619963546) (lf 524332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 74774038609928) (lf 1925315) (lf 1925315)) (lf 3326229)) (node (node (lf 85837127663781805736280076) (lf 702645109048705048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 1638454) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792429613) (lf 846777889042399252) (lf 68726792429613) (lf 68726792429613)) (lf 3293511))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 900815593455075356) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14765670596) (lf 138554572243056) (lf 14765670596) (lf 14765670596)) (node (lf 66527500640313) (lf 115462277578826) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86321394720901) (lf 131954482479148) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460787) (lf 524328) (lf 134702859460787) (lf 134702859460787)) (node (lf 14832853149) (lf 1826924) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 9003056044246666379320) (lf 2056415) (lf 2056415))) (node (node (lf 14429659287) (lf 1080987068958376032) (lf 14429659287) (lf 14429659287)) (node (lf 35738221912093) (lf 14630469676) (lf 35738221912093) (lf 35738221912093)) (node (lf 134155989721284) (lf 6936804508817045258248) (lf 134155989721284) (lf 134155989721284)) (lf 3457321)) (node (node (lf 778273) (lf 83566507950104) (lf 778273) (lf 778273)) (node (lf 128106595147913) (lf 1008916280176803898) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 127554489745446) (lf 16040943791) (lf 16040943791)) (lf 3342675))) (node (node (node (lf 7305658333200028598407) (lf 10200834072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532865973856059404) (lf 109961632284700) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038389123694614) (lf 9396019212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599019) (lf 127558113624156) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 119857706909750) (lf 13892722831) (lf 13892722831)) (node (lf 31339772715033) (lf 983080) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 122607492530226) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 120953527566416) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715094462601) (lf 9664004112) (lf 101715094462601) (lf 101715094462601)) (node (lf 138551150149788) (lf 131949449314348) (lf 138551150149788) (lf 138551150149788)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 1826959) (lf 83570937217048) (lf 1826959) (lf 1826959)) (node (lf 981897982089117834) (lf 14630469696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 103366038880306) (lf 16175194345) (lf 16175194345)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3211631) (lf 155659) (lf 155659)) (node (lf 417827) (lf 131951596797976) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1080981571735781462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 107764756545596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 900803498022609030) (lf 4295295011) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1966224) (lf 1134992876326813724) (lf 1966224) (lf 1966224)) (node (lf 67626072694811) (lf 12819300408) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792886373586534460) (lf 9002857885863061717048) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805715081) (lf 123158725419104) (lf 10805715081) (lf 10805715081)) (node (lf 94905178124558541550600218) (lf 4295409708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 122609640243282) (lf 942187) (lf 942187)) (lf 3244301)) (node (node (lf 14698373275) (lf 113259361976336) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1080973873812209716) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 11408850964) (lf 7315742795) (lf 7315742795)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1134992876326158364) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309215443) (lf 123159664394326) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 10939187244) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 98959670804520) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 14093639762) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 990893079265935416) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931263069331474) (lf 16107724912) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35738222026797) (lf 8053588012) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 101164197019656) (lf 1597603) (lf 1597603)) (lf 3391773)) (node (node (lf 103914654638221) (lf 702645112806801432) (lf 103914654638221) (lf 103914654638221)) (node (lf 113812943986823) (lf 131954818023478) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788191944845590572) (lf 120952453726228) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244363))) (node (node (node (lf 2617368583) (lf 109964250185744) (lf 2617368583) (lf 2617368583)) (node (lf 129204361715851) (lf 6862999529118679597084) (lf 129204361715851) (lf 129204361715851)) (node (lf 16376365252) (lf 8855401038958056620110) (lf 16376365252) (lf 16376365252)) (node (lf 113643749955258445145505848) (lf 134153975529546) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771571798154) (lf 1008913530592428078) (lf 85771571798154) (lf 85771571798154)) (node (lf 134153036538034) (lf 138546787123240) (lf 134153036538034) (lf 134153036538034)) (node (lf 139103322218653) (lf 1004396186532397094) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 1044938474622943292) (lf 1958111) (lf 1958111))) (node (node (lf 1253401) (lf 684626310882066448) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 16912449580) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274535) (lf 846751503984590856) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 1319067) (lf 927825091356885016) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 981886981401952314) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855513644349823500462) (lf 101166478721066) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 1008913529116033048) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594852390) (lf 85769960554524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951430) (lf 122604942393356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 16375513196) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 138549404860470) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 117655797940264) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555735073) (lf 122608834707526) (lf 53332555735073) (lf 53332555735073)) (node (lf 17248952545) (lf 1099005860212736104) (lf 17248952545) (lf 17248952545))) (node (node (lf 101165808427158) (lf 79169132527632) (lf 101165808427158) (lf 101165808427158)) (node (lf 516143) (lf 11677466670) (lf 516143) (lf 516143)) (node (lf 66527500738601) (lf 111060070252556) (lf 66527500738601) (lf 66527500738601)) (lf 3359031)) (node (node (lf 4362346525) (lf 963853888912883736) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 16912449600) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 11946033202) (lf 7852679251) (lf 7852679251)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 927825094175735832) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 1080987069293920352) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681396) (lf 115461338054716) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 2885787659) (lf 13423370280) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 13422133288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825607806998102042) (lf 12617244732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224522429) (lf 8560172056890246201400) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5570207763) (lf 13423370360) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 138546787041324) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 122610311200856) (lf 1990885) (lf 1990885)) (lf 3440913)) (node (node (lf 51129237069845) (lf 131951059927056) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221259480481796) (lf 12080578612) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 13153894420) (lf 16040943787) (lf 16040943787)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1333122668064743432) (lf 85766202294300) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16309182611) (lf 123159932829786) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 13288210502) (lf 7986667575) (lf 7986667575))) (node (node (lf 24740957888523) (lf 1335340) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987412501) (lf 12080021544) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 14765514844) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 8560235107285029503032) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 117661166649388) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 111059801817096) (lf 7852597349) (lf 7852597349)) (lf 3408159)) (node (node (lf 990879889489084556) (lf 83567179005976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486173319) (lf 983094) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 101166210285606) (lf 7584210991) (lf 7584210991)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981793255562) (lf 10469425180) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106587159) (lf 8855446079352376918102) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615723) (lf 15570108496) (lf 8389615723) (lf 8389615723))) (node (node (lf 3154255887) (lf 1008905283517022260) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 123158724870184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 122606687289382) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 1044938474891575356) (lf 8658067577) (lf 8658067577))) (node (node (lf 48929945329673) (lf 8264825971336519286800) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021045) (lf 1135020364117164076) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257863) (lf 1098953083654373384) (lf 15638257863) (lf 15638257863)) (lf 3457325)) (node (node (lf 1826977) (lf 1134990677302935576) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 113263120072768) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 111062083518506) (lf 62129856913489) (lf 62129856913489)) (lf 3342681))) (node (node (node (lf 9740061028098951421958) (lf 89620667088924) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11745452199) (lf 1008916278163537948) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 1564692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 91265371340838) (lf 2072701) (lf 2072701))) (node (node (lf 44531361898509) (lf 1008913531397734458) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279119897) (lf 1008901980485435436) (lf 66524279119897) (lf 66524279119897)) (node (lf 106390194929471084095471648) (lf 1099000917913403462) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3219847)) (node (node (lf 1269787) (lf 95667175669776) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 113261375242286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757368004648) (lf 127552744914956) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522871)) (node (node (lf 6509830169) (lf 13423018008) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806791) (lf 13826064462) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 134152364916786) (lf 7718199347) (lf 7718199347)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1080947481506611224) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513271053890756624) (lf 138551887888504) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980549875) (lf 12617351228) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 123156241842216) (lf 9597722763) (lf 9597722763)) (node (lf 133603213598867) (lf 123151745122344) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 14966882372) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 8117459206319666413624) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013756563) (lf 14362632278) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 1008908577555300396) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 134155384815724) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 51131384569877) (lf 8265105194513416765456) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 13422297142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1126030764498567338) (lf 720916) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 1008892084880769052) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443482323) (lf 131956428636256) (lf 16443482323) (lf 16443482323)) (node (lf 66528306077785) (lf 127556637229126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9887652990688889487364) (lf 117658683621420) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325524299797) (lf 8053506088) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101305051) (lf 15571083368) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 101162318233656) (lf 2105567) (lf 2105567))) (node (node (lf 5838675991) (lf 1008923975214694486) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 13422755884) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 120955406614536) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 270363) (lf 1008889885857480728) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 12482773050) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 111061815083046) (lf 16175194343) (lf 16175194343)) (lf 3342673))) (node (node (node (lf 13355835527) (lf 810737553325326360) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 900822190524940316) (lf 59927477723179) (lf 59927477723179)) (node (lf 103367511432038939215151174) (lf 9127321608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255266907) (lf 14764703832) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301985295) (lf 13423108150) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 14362001448) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 122606955724842) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 108857557385286) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107210772) (lf 85771570872336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551150198964) (lf 1135024762163740716) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577781959) (lf 76971182817292) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 1237135) (lf 8855247886883911794712) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 13422755904) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577312605488510992464) (lf 127554758180906) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539291))) (node (node (node (lf 110511187370119) (lf 981874339434151964) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452263) (lf 119857237147676) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 12819152934) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889492541) (lf 9002839863767970807850) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10035389081661512728588) (lf 123156241842240) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279021593) (lf 837768490630152236) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564941984) (lf 122609640030288) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293443)) (node (node (lf 10537361555) (lf 102264245534736) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 98960341909556) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 828739302619283468) (lf 132506789388489) (lf 132506789388489)) (lf 3506491)) (node (node (lf 10805813401) (lf 1008916277895102488) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644899552838074382) (lf 16107765872) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 111063023042616) (lf 16443662515) (lf 16443662515)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p29446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefe1c483be88ef138c23b447589c611d2239c4e308e50aa610a82a88547085415142a7842a0a9a12dc21304b50f061c483c0877b0e241de43b987120ee21ddc38907750fa61c583e887d70e2c1f5446f89c611ba238c4e308e112be27084ae8957138425544a989c212a2256c4e109593be61c58ef889fb137c27e44fb89be13ea280c4df0a013f061c48ffa957f084c7e0452f8a5e2afa0dec215037916b610885aca02f057c80ac7e70e57209c39550139f4e08ac2ac83d08e6f1cdc0e65011807a0e62807c133201b3ea41cc500b822e0e5a804c5410b02401e28f862c8e8b209c3a24fdf828e3f7c0b647cd8fda1f323b8c8270ee1401630c900387321e6c40f5001822a0e5a7ffc279014e095a7fec725103d3fee0328563078103b607680e9005d3fe626b86e909e913fe26584fe9fef051c7f04ff5831a03840f447338f221cca7eec1fd1fb93fce0438fc89fe319ac1914fef849a0c8a27cc4d709f13fb62ac85849fd716fc2de85309fd31f9c412c827104926d64f18fe9136e0b944da4fe985fa0bac55c49e385fe0ba417d89e29fcf15642c04fe584ee09524f3c6bb0d861a6a1cbc37f007a04c47d483969383279c4e04fe3871a0e1c2254fe189c618ec1d884749fbf138c7d38fd10c7611d24c6ca0300de26327eec4d70dd213d47b58f02974b0e2c2ce8530957f1484011822a864b0dc419249f3840e13fa3a8c7830ea1279e4f382f905c62afa4f3cacd05ce2e924e0c9e713820b844f94fdb8036008c0444fd99f9e3f427ebc01f01113f56154802f0496062c1934fd38d7a1a827e8c05904553f3e2b0855d0da50a5610782949f9b19ac1924f618dd63d827e5c07510032004384c7e30e113f2610281729f8f08442ac82269f8b035c139432786e20c9a7e1c3710cd60c9a7e0c59d015e09627dfc6d70c261a2a7dec5cb0b8e14c2242c4530909140e37785029f77261c53980bb1665091e13082469f7311f423d8c189f6f3c743864fb59872311c2598c3e9f67051c239439580760e527d8c1cf03b205b2123c53d0b220dfc10680970076091a3cdc7e30f353ebe0e781d902e51c963f187249f5b17a42f386d29f570bfc30c4fa98f3a1c9e3c187269f4f158c782437b8db60da40fe834906f53e9636e83789f47135c372841709ed3e861bf83958a7a0e527cfc0971e9d3e763b2871e9f37055c0984f99850602a407883e88ecb20bc3b24f97969216946214f95840a3e4e07381109dbb37ec1168dba9db738c429d8e3282eb05d476d853f1dd905d629d853d1db905c60b881d102e93e46091843a85ab0db416a4f8f806e0e540388f8d8e0a1e527b4c3691ed13e2e01b83949f130e2402f80f107813e1e05283e69f0b06140c083e69f07138c0a5802f02fe07a24c7c4170822263a7c0c7850eb720f43ad4f7f83aa0794088472f906e1cba7bec14702e53dee23f8f328ccb199c332853081a712d45a340cf819e00540694229842208a27bcc0a507d13c161088f049eef16641f483e5004e19b42984f758a8216027b9c1cb01fd102e27280f108153dc605283ea9edf19b421984aa9edb135c0fe8f6909ee3dae3c687eb8fda1faa7b4c1fd06f93d9e102816c9ecb198c0be830c9ec70dc43398f618b7a1b4a7afc4df099a13fa0dec60902460a920ddc1bb039e06f27aec2b7022a04ca7adc55100a60ea2382c8310e093d6613580f505153d5e33586d29eab06cc0684f538dd61a6a3e4c7c9107a1ca27a8c6810b5d3d3e01980f9017d0e461bf83909e9b1a0430d4f4b8b1e16aa7a4c03f021603321ccc37f07313d1e2c882610b553d160ff816e9e870e542d788078f2e1d264108806821306bc08480c88dfb1a0c30d46f58dfa207430d4247848e1d2437a879307311eae3d5882f0f253d0629f803d07313cfe08b81328e4720443914f3d839a1f6441b87369e771eac417870c9e73010c1cf40c3833a030a79bc13f0c66058c3278f358e5a1fb44154f3386da04f431a82d71e63193c3b7883d10453cbe33484aa9e5b028c0644091842634aa047c0910026023a794c4df0a0516c61c58f288b5b1564030822a8a0f16c428385ac9e57163c2d74f298b3a02bc1f44f278ce60c8a790c0a304ee095a78bc46d0c791d0679087408817173420546a59bae097c70946a38d461ae4352400980c600ba001c00900063c5a792c4e50815001e12f80068f4f1f8c3d34f159e2a1d22791c82f0f551e7e37a879e9e4320bc3fd4f1f8b22163c6eb4f1d905e1d2278dc7a10f59001e00380030b22091278cc14703d115de3fd881b0aed1f1637e87c48ffb002400086f78a9a0e9a30ac6f70ff915de2bb850d0c291d9e37e87668f431bdc3d04f178b1e0f6a78ac82f10053c4e2a085431c653c4641787408e9720843a54f0f8a9e15da786c7e90e33205438c4f0b8402031c0db414b8292052c0174f09828a050c0174f078cd206142554f0580ca08aa419c779107a20ca781c36906f53c0605d80fa9dfb3bf417882db05da2afa77ecefd174a0b745664efd85be0bd455c4efb9422310423d8c329df306040c283ea855b0ab477d8efd1c410ab677c82bb055a37da77fc6c10d72060c1924efd8562379a77dcdf91df3383415a8de49def2ff420b89869deb017403081e887270dfc1c94ef39de63bd40198d5c9deb348c779c03500723482778c1fd06f1) (ReplayFast.packedGroup 6 0xdc484f50cf9fca02223f2c7e509e943362ce8f24a197082428150c98842112a863c6ef09f543163c1817b0cb2073422b8492a1873e9c1e950c18412424285fc20909f942f61d7840ca1771bac35050b987560f2a7afc2030dde3d7a85bd0451ff542d678181a70e621e32859c0d901fd36ae0ce8daaa16305fc0da50af8c0618f2856c18303713e0e0638f82a11305e484450ab82fe06040175089867e42227e1c1831f8542a60ff8fb10369429e2d790a58e262032851c66b0d41428631c86d2a13f19bc192909d8c061b4a84dc5b904e142663c690978fd613e284ac673064d424e21684ab0d8611ca848c6ed09fd423e0bc8331034d41761a5905ca11b1b6c27b5079869641e2845c1792113196c18750878dde140278cc4e31e31421636e90839e064206346907f903a1e1a811c6ed204540f60fe903ca02b13e480a8162a0fb0de483dd02102c541e60f784b920e541de21684aea0eb18dc0a08464a0e7105c81e50719e06411407f506fa0561782399c733107141ae0be8663061d3c2e0ff80871e1641aa836c61f0d3541ae784816ca0d3074c0ef816ca0cf1564832c05904513dce7b981a6837f06fc18750258dde4092831c5c30bd541868228f02a0bf04fc0b1505d8dba3c0a82dc185095941662b183bea0af080c27e505583b60442829c17b096e125632c8494a0a3080c26684fc9f2b021c7ca504f83fe06da826c18f0cea12b22f2c3ab081a1b2c23a45df8bca1aac2ef504b83de41263738f02a08f082479450458e361e32821c4e3085a1322811c4cf2045410678182690eae1e2a81fc6e91e0540f637490371e0540ee0439039860205c281bcf6b09ed40d638c8100a06715042c250319026178a80ec6e9203940be05280d0a05b19a4256502b8f1e2062814c6f30f25409e1048500a04b082427f502384061402810c72d0f19407e7f2808aa03b0be43ee501b8b6a178a80cc4f7102f1fac40b50138b7209ca802c5591fa11c76080871d0bc53fd632c849282e7077c0b947e5903a1f92786cf0d02013fbe1038f288e7b1e6c39e4fe580aa015c0f44fdf8dfe1cf27ecc1cd0ff13f5607f85e10e3b1c7440c4fc58b8210327d2c0c91f3f00740444f9b8a7e40127ccc8110a213e3e0ff816c9f1717042f54f7b875611d27bbc0d902013db636d84b909e93d8610a8fd49e870dfc7a14f5d8422404a7a8c2111fbd3d361088fd89e6f0dfc7c74f3387163e62790c47d1e6d15de29b85769e0300d47cd40c38072030a778c2eb1e65270629d8f4c936b14ec7a8484786d23db2422c2eb1ef5210e0f68f0089ff137c27f484189c23fd241fc3731fdd20f63338f60906f08447f2483586de3f12418c9b5138120be1b48fa4904f0dfc7c5482184c23e7a37bc3810ded042601f8108902b0e2c7bb47ed807a3d723f1c2131e410df61b4837c84e30dbc1384243841a090a124c20d04910916106824489ef135c27b43a387020e8a1d4c38107510b5e1b682d68447082c111422184160882139c36f04e50f6e1c183da84eb0dbc13a426f86de09ba120c20d04810a661078298852f083c14b47dd86d23bc21bcc36906f10dde1b4837686eb0da41ba4791807a0e4a214c38508510e961c083a4874f0e041d34425870a1092213c385084d124626c8490892b136424a47398f221ce23c7c7910f1d1e063c887808eef1e443bb47638f221d8a38ec7910e3907363f681cc8e631fb439847b38fda1eca3c1c7ed0fb91c6e3f6871a8e5b1fb439640118f060042389c7830e251c2e3c1870a8ed71e0c3b546ff8fc61bfa3dec7e30f79204e40a88128ebf20543af4757902a1d5a3a3c8150e8d1f2e41387ca903b20dc41a47d9906e1f623bdc8370ef51d5641b87548feb20f43fa4701907a1c023bcc83d0ef11dbe41e876e9023204440e47e190221f823eac8110fa91ee641087b88f5f20843d7470f90421c3a2ddc8310b751f4e41887d28f6f20c43db47f1905e1fc2379c82f0de51f0641787c08d6f210c35b483b908e1ada407c83f0d6d1fe642286b68fef210435b47f590761ada2ddc80f0b7514463fa85108fe71fcc28847f18fe2144239fc7f90a211cf63fb8510839b1cf40e6473b8e76073239cc73f03991cd639c81cc8e031cd40e640118e02004237fc6ff00211bee37d80108df31be400846f38de60042186c36b06190c3e1b5830e892f136424b449389b2124a22fc4db08bd118e26d846288cf136c233446189b61182232c4db08c90fee26e83fa87ff13741ff43fd89ba0ff21eec38307b90f661c183d888570e1421544f589ae13d27ffc2131ffd3fe60fe8ff89fe30dc47f84f2f89c23cba281c4df0a0527ce26f89f29fa71b147e94fd184223f427d9c4e31f652e961098ba49f9b0dc47e64fa383f63e8a7fdc6e91ed13e161c58f849f0f0e2c7c34f918c123e427b8c38b1ee13d061bf8f409ef3080c7af4f6586d63d927b7c38b1ef13d6e1c08f5a9e730e1c79c4f2789c23dba783c3711e4d13262648f0685070dcc141440f89ca103a129c21304a5095e109825684ab084c12a439f870e0e7a253c4e1094d0fb61c583ec87cf0e2c1f343e587160f92204c4e50811101e2728406881b1394206432986e20ca2191c37106450c861b883208457084411542278422089a12cc21304b10a8610a82a0854b0854152443b871a10ea112c2110449)) (q (ReplayFast.packedGroup 6 0x472e043828ea35319d40c78326a1071b7432c9082a0b314f48d445f58bea196c14b406580ca41627abc6eb1ead3e7608a85f1056e04c47ce8296a39343442ba5055839e41528b9c53722e5471e1848258a38b014c11051c38ab208aa8e0c277045146fe2ab83bca37b1c8c38851bb86222afa8dcc6cb0bd546de31f8480a36b19a425351b38a3a08a28c8c59d07d5025604a81cca317026405f51758bb216aa85ac0990b1e0f6a288c5a30a21400e2a6804d074d1bde6db82c31b7110ae21587a50ded32b639381309913189c34e4c7787720f0402d83d498cb0cfc30d4b7d8e021e125b5c1ef21692ac608c85f7085501d60ab80748ed70ccc58045af8f1e20b2027c5af1912326c632804f0ed631dc64a82b318fe0dc41b9916519060c2c5b58b7d04322ac23b5c76b18ed202640888088ed70aac64a8c89059e32b40c9803d022a04cc38f87230eca1e648b28c8306160a5c28483988e7f0a5c3b5873e9a2320b43c7837c99931b8c1be4cad992a4594641830b195a18a41b88cc914ca0d2452e4cc986e20d1c1a98bc2995b0dc451a8b190c521b261a58b22809f16bc6448c9b0d92323c63b804f007a04541b8835d195a064c3ce8727232204b2656cfa11985013e1b882ab059231dc6648115007a17c4656881f0e4a04cc0c9804f06c532b629f803d06e2186c33b83630326403a027ccc90be214fc01e82ab0cee400c30d40118416026c02780108d9346cc36449c1891610aa364cc7719120454157839702b232ca2d7d1b51936319436482ab138233241638c771a2231dc64a91651906330c2c8825f007a0dc41cc879d0f2e1c9c3a481330b5e0d2c19f8bbe9383330c8b78cad0bde46d463286c90556326c63b8371236e186c33b86fd138232548ba8cb68d9345bc1b882a10546044c2ff86c906e20d740d9844c8d9333246568c9b18ee3254364918b19851b2636486c10d39462e01e8371057e1a0c37e8b83170e207c198918aa36f207c3cd8f40a36b326c8d9c53d198546c600b8025019946be2c885aaa35b007406651ab802e009406551a98732201c2d54d11822634428d3c017004a03428d2c04b1f191bf62f786fca2a716444da4c7f8da21b0463f9152a34701cc8d0c8010ae93c6e3cf83a68ffb0fc40018f1b0ff9467e2a68574a33b3c6c1ed519b822e04c2688c11706e245bc15485ff1a213e3601b83991f1a01ca8ccc2eb05fa2c3a8bec25522fa094a8cbc04d00e946563208b96a32714943165191829e0c0a8c7c51d0a923dbc1f783a684b70dc41b9859d015e096a8bfc5910fe1446677d8c2f2232282263fd17f18fd4636009839ea3171c9409950978b260f6a77dc4511df611e423e8a0c8eeb425c3ba51899ffa3c028c3c47f18a9460e29b82b7230546161d4850d08511f1621487a58f8a1e924a9c4dd01be07324a8c95105ca254a8c1c5f122e5158e2b1918180ca08a28bfc3731f8d45f628e801d045145ee24c8f70a2f3016c1df5177813a164c1ee517583660d8a8b9c63f0c3145c619f8b18a2a70dcc8a9516f86e245b60918609055145ae1e4916980820e7a3b1c7631075459e3af873aa2cb0dc41b9915aa2c72cbc1718b148ed317c408a9163052a1da43b2872510363eae7d58130a2c70b9c17481311ffa18628b0c5ff0545457e04b80c0a2bb18fc5cb515b8146094a8acc54d22af01341d451558bee046421451538bd60a220eac1e103aa05b28a8c373229f0164112512788fa449a8a6c345105d452e1b5865b0fe945263b78784a28f1b9c838c1f920e145163c7883aa13b181c84e51438cb61a328a0c5451e7144fe3779026a27b1aec23a513b810e44e60a3816ca26f3e341c9400983d204740045135831e19d4255513381c2038c0175131830205fc897c08100f600ba896c843225741141be50b383f6104c85951298c6e050416b5127827e18cc231458982f20cfc2c4908a9b53352c0ab8da8a24b30742088c0aa02b0bac80a512385d604f431a82d69f2f3e5c61f5121887e12ba88fd11f1d8a190c777511f8c7e191c7644fb993fe3ee4606511d8c66446c41587eb0f9a13e40e08462a03715c480d468f8b4a1a3a608c1f702c527ee88e8c1108fe27ea88ec47908f6280a88dc6330c95405609e9014a23311fc77d411d824204740f45117886a134a88ac42d08dd444e50984b91355405637081f708fe4052888c18306aa06d2887c371030607a285ec0ef0b8242f2886c183064d442e37285a50cb212cc34650cd84ae171486651098b9a03c420650e9828243a281fc32f047641aa3a9c1fd04760cbc331817d207e0c3c3bd878684e316dc197823b04ce1d4c3ab875b0f1609c40e19048a20f3e041384fc386b23f0a882c1fd207d440e331817d0ef20c3a86ec1831f99162686e81a68b0f161c28985889ee707b438d87311ee5440601f80c8a1ff10b423950f3a1e6062415050fd8096088a87dc435088d43ce0de90f3054543e62cd8258a1ef310487ac4b9150943ce30384aaa1e305fc0db4f6585263d92877c14708e943b63bb883aa1d710b436184aaa1d318dc16a4fd581763f52873c1410c6e3f62872c18903d1438e35c86bd21c312b486fc1db1e491cce39981a6a1bb1cc43bf50db828e3dea86cc1db0959435e01d8399017e4356389879ca1a71bfc3a750d18c2a1e52843c203210d41ee83d837ca13f) (ReplayFast.packedGroup 6 0x18dc8769128983b073c2554c17983a305a3e4c7c902c54b3625c834b25054b2e268869ea59304f416a52c78682426281bc6e9206e1f72962c63308c93e667cc861aa5871dc416b4775a24611fc3ba52c186b61a7a940c04d2502467a14dc2cd05360d8a95fc63505d6193a8fdc39b0c56151a2e7c3ab0b9d05860fa8129068647ec0b052bd823e07a295dc11708513cd623f86e102c63cd432552b986b21a828e2c55123893cc67989128a56f074423a52b583a23ca294dd29b16b94a7e08f929e905f07bc1a5882ea1a31f643c34c8988222a7a1b2c3650959070618882cc82cb1b1435e8c8882c305940e0816098b743441c84c5998b6287c23d8c58a56727dc5ea82fd18014ac61888362a55f06cc1b352ad8dc641f2955c35501a141f60fa907ca52f028494b52a98b4a300a953cc4508f230c2952c18f06514a8e030822aa3eb169457447418a9e47d43a08574a2931b8c0fa9148a5430de42d7864ea4ff1b1435e927e86cb063c0c28364a53f0c4c1534c1d88fe3072904c03524114a7600a801d01193f6631a813d1fb14a2637081f708fe13e216dd289162a0b6c59749d193a611e44e8529b88fe11f45ad4b5d93aa2d8c23d8b5ca533004c94752978352032294ac8071f411e9e3a187a71eb54a4e23e905ea523059c23a509983fa4262947c0a1035203428a4d12322920de2946c2e5138d4a2e18b8258a5130b7c1788b0ea02f405c27c41a382be07240d152878366033a942c4d1019d4a0e7fc8f6b0fb9426637490990fb94a064008072a4ff132c34d527d823a10ea3c0c78109f149ee31a864ea4f31cf47a05277878e016c8df4fe99fd213e2591c61305e23a3a58ccb19068a0cb45914b1996320ce4598527581460332939cb4f163a0ccc593527182360a92904c04b23ea4824039526f807e0332936c201036949ae02d83bca4d317c408a8296a39347241cc5267959e0d4c51241338266003c0605265822a0a52510caa514420d2c54a5263803a095a2fbc3850bed44b60fc912c8ed30af43b4511d88f244727a1c53d1e851bf615f86fca2eb14d48ba468f8db21a3a7a6d1511e993cce1b98f32a4c3042c88050118a7240427abc3711ead497e01d839892a70dbc4a9507383f641ca422c6e1108909161308244a0970d1c825505d83de417241fc673107d0e561bf83948fbb1ba43ee525d81ce3f12264c4e10991496e1af836703060ca292cc539104d495e021902ea4ab2b742098ae2848b025c2c88244a4a714fc1cc525189320faa927c5530aaa1b4a8e0c559238145ae2a1916aa49b150c79c4c07898e301a16ac63505a9130e2619086980f10b49254989982626242098c06a497061425552498ab60ef2923c05f03d10fee06c841307f50ffe06f85b907fd491610080e303d1490e27280e703d149060fa815ea47f3bec617847f141148b623c922ca47b1714298523b8d8a3c92423c6e9108d48e62d286d90bc148de06c84150b6a0ff291ac0ad09420faa919c0a304b148c635e86c50d3548be1028841225e439627090e4a11f07bc8474a1d85ca0b8c50e522d8dc2446a915c7ef0f1e3fea914c3f1184d345e21e8d1699c333f48ec8ce0852b17c414a5227856e3232912c4e309c212d4616522389c629f2910c4b31425270608b89c0a43f114c8aa521d858a0a9259ac4111669486e27184e1243317f421d52178bfe18b2909c03f242548561648306a427016490251ef89c613948f751c78eca083c3f882970b16471a908c03f0216022a907c2a5003e08aa8f4c04123d1483601e83990f261d9408a829522460e5a905c7970e9216a2904cf110e0547c627184e523e1481e0518256a40b042c044520389c213947c352018f3e3d6a8bfc20d0a6a45fa8ffc2ef23fb057c8fdd02106f117de08c85f70e7d18662f78618a3f30fc48454c65866e31928fbd0d10731435686a80c0a3eb153c0258231044147ce29c8398a3e3153c2a691ef99023f0465051ed83fa1ba41be8f6b1ff147ae23c8572a3d3016404651d189162ac27ebc0171fad1fde41287f6a117014c2a883a698a317bc8e88f3e8fbf11fc62847af8f5e42d23edc1f70dc213d43c0cfe90c9d17d662184d1150100462f887270a7e0dfc15b87ed022a186c30c81eb02f617d414b8295096e124c19f813d0fb61f7c3b887810e72448c008908aa30f137c27184e108fa461a8f3c2ff1e41479629e8390a3c71e4c1c851df89c613948ef46f58dea1e628f0cb9514a612d45c951df80b60f141dd515384c2454a8eec4e309c213941f383e5004a476e292843a995b32b43ce51d989c21394057859d07d9401e2899006a24b449460c46ab8822283a06ec3fd0d5613da06dc0db01ba1bca83fd07f0d11475e27184e11f21475625a8a0aa3a718a434f51d19ffa186a8e7c6a105921a6a84dc35b0371313e06f909a9343138c2708c2d096630d24cfc6290d352676306869a83cf138c272899f133a313c0f384131341441e7d4812c9ed31ba47b48c0f81be16e488341e789c6079c0eb8111010e303a818c6e70b6a07e420a8c0da0620df2602c6e5082e3e8c2f1c8170bc526760f384e303ae13942088417180a473c4ce499f83ce137c27181d709ca313462b8415181a267c8e7c087022140c6818878a98e341fc34547ff90221ffa635cc7118d63e461c68f90a39b2d3c5a484b3168d))) (q (q (ReplayFast.packedGroup 6 0x5c22a3d025143a170436286cb0da21b3c7d6928d06b6450c059832b06ae1af434d84b117aa49245e2854717fa07f47ee91050f1a131432e9321179d4a364838905251940968128a1ca51b1b1435e869d02ca18863108fea946b0cc49a24a1d851209fc2e6927f01661b1435e86cb0b0e18a451a869d0d364a348a1832b249228748778bff26864d8c9b2cad915ae11e456a5343a6862b4250ec4b1146a28745ea5363a6b64d865fe932122494d7e9ae8e00a68730045d38a7317aa15c49a1535d9a7208b46e0535ba6a634e2999d33318014d6656c8ad708fe26e29abc27f05114d566ef82311b654d4e72b82311b814d466bb85d91ae14cde2cb8255266e14c29a7cd9f02aa3812853c03b214d4d3601e8f9aa6970b1434e50a78b22098404b90a7017d4d2629e8edaa68f189c2a34a5fa57a0b324d6ca5f14ce2c9419d8bbc922f26b448b51cf9be6272258dc6c50d7a473a52fca5f068e0cc458d4a5f94720cbc52f534582f22daa9a1c1ef12f14a3636286bd06ae4c3a4d7cdf3251a27524d2c9a5135d4d065a6847f13994cd63af8c4ea64707d417e933e922f4c8c48b52f586620d1c58e464d8dc619341be508f8d7a411a5eec33b177d269617e89a4978b006401380d093d727ac5ef4a1d935a28743c687eb0e622f143748fdd26664bd25e2ca77211e2f1a4f5d33513d528764d68a1d0dc63c0a523c3750f1a1e143988bcf0ef21b8c5238b6b211e05ec5e24bd797b62f5c5ee533f8dce0df25dcc63317714cf62088bf6a6771b9c2f04a3586b61b1435e8a34a6731d6c1394bd788222f5a99bc357053a3f32137c2d70ee609ba99ac47f17b54c160fe86e909f23dac88245dd8dce177281fc1571b4d3f367f893051f992a360e881df022128764d68a8d135e287488283471be62752546c37506fa1b9c5464b75978e304c81f8b74948f29d452f8a47207e28e2999c47f13ed117e319845e96cf2cec23f89ca951b2a341a38b66a64b0e241c383cc935b4c8c0fa81ef1359296e091844a935f296c17189aea57b4af41544bcf8e622a145e781a6977743fc2694a1d943a2eea97ac4f717a74c946224a6397a60ccc1a58a6297a72a3c1988bd28b9f156c2e746518ca24bd27f4c6e108f23fa4916430d83b2077c0588f0883930b540e4830ca663131434d532f830a413a326c5af0c99088e02982228ec31d8484452f78dc64cba3b9c75f0ee54ade35489f0a02b40545f7514d8c261b5c0fc82f1229a3ad62d7911a9d633ac431f8eb49dc73ab477186411dc126160fe84f88f031b8431984790f011306260869a92fb4adc79449798c6a0b949504959882e2faa4a8c95912a20bf4175897892b326144ac82e312f9068e0f581290345354e36592f72479032e00c8027019527ee6a989fb1d5941b636286bd20d91976365846f22c6197296fc6c50d964b7a4d2c9a705ca2692997c6d717e5217642e89fe8fcb12e43f252bd8da21b3c08d92bca65b1b8c1bc50f7896a2f9a62cd0f71891286662c8c571432286a62bc47f08fa315a50cc47914314cae2ad83c0a1db136c87653298bfe0a92993c0e708112fc637086e317e14c962088c28a5431b8c95040e381c6019a8d2c53d23494c8e0fe81f103ee269a5d1c63317453ee6269843d095d27ee0aa8dac93e327ec7dc46a9a2c61aa248bc9f103d629b2304c5ff0c11244648b891108f224325b9c47916e54c8623c8bf8a63f2fac5f4841117c52ee631a8bb8979f05ec0bc8bcea63b12dc61b531b8c4a48c298cc53d1f192c8e1a28b22a62f16541f453158142027c0f45209a412259a989c04301914c462cb8256a52349ac9485301815607a20b5cf0902d54b061c683870889450e009801d01a11826304844a9f3318a496048338b7a095412b835701564c02267c4cf227d1d8641991428cc300741de465d885e3faa13ac63506de037c4a9876110561fe413a927b0c961974330821f0a6e3e6296bc59704a9405625b8be693f316945cc485d882227e23bac1f725ae1f9c412847f0dc204f43ba885d20294bc626392f0a61f18a434e4c7798ee0f2a986c21922514c2e3d9878c8b07154c2c1530983f6104c27c52cb85de2e5a51ac629259528c651a8a3106622bfa51ac343065a28d2983d14b0f094c160c58256a60710bc23953018b7a1b141928327042a0a7412b80291fd54bfe0ec8f2e8bef083c2fb527f8c5249fa97ec597240d4bee36286bd06b61a723ecc7d9101d4be62a98580a5ef0eac974523d8b9248f297ad1630a614bce00d802901a147f617791fc86a30d4451b52f18866492a8fec1f523f94bbe36286cb085e188c30551fd82520d0c8fe5199965e11e45955163871a0e242374df3a332458a42ecdf324f5182610a838d0c1214c242dc85b10ba14c2462c8c3118a14c2976c1ab01a14bae172927a9be30adc6f846a9829611d2328c42f1f65193632886a90c994ba6217846ea5cf081c28152e5830a06da4aec1f112b94b8e0a390fea5c3029c12b52df895e076423b52dd827e41f23f2c7e522854b6e96d82fd05e2271296dc9c905ee2c0296cc34b147d43b632d90ec96ef2dec2098b76a5af11fc96ac6e109f14956012801f01e548262739254a02f05042314df3a412405a6d0cda11be639b2969ce5b1b3a0adc6f74aef88f62bba968c2a905994b3e02d84089be70adc6f950ed86da) (ReplayFast.packedGroup 6 0x9bc21783830b96059407a8b1b15722b6436590ef1c0a22e401389110cee4d1c70093610b7e170c99b879a91731b2c87786771c024d842e193110f371e6c705442f8b96059413786cb253a2b342178041011a016c354883124fe3812217c6bd208e09bc0b28acd0706172c3658b1b157220c470289f122c611bc21793471fd622e258dc5cd0b820a22410c82116ba2c6c5f64b5d85c20bec5db4b1b85d22e8256ccad916360ba417d8b9e96372ec41708bde8c4f145c31382d1059a0d5c95e416584de021c418816504de172c35e9047010e0f1436286bd0d9618a434d843d08de446470249d196ba4a6c4e8416584de021c4188164948f3f3462241658b960e0c13780870cee03d4083810f1c1605941e593470712156c3cd821304f64cda3cdc79b1b0505962f392f90a2e189c0b28357148d1e6e29a8d7f0bb21e6c2d485911b9d1e6e405879b249237ea4f1c9e316362fb26c1ce970a7a360a6bfcd7f1cf6429c7494d839b0639f48538e96a52346047055249873200ec6b348b985124dec9249291117222dc7de53698dc213d29a5c5a9100f201c1c853218b521edc4025291a6e2382c2ec93209f9b30fc23f8a0e96370be450845cb84de0e0c18285cb0d96432c2e093690b7e4a442e18fcd16362bb65768c00a04b460470f45cba04a18a42e54b1b91262cca2e5c2890d8a1af434e832b04de4da458d84b10d96172c085937b060a4a44823934b26c24dac9b8d3711cb14d2e449934b26d549fe93f89f0a28b198c8a2537d9ad609846e9537396862d242088b4aa6d309bc9b3c08706094d5e11a93518e8a1e228c0d20123014ce659392f514754c869a8930f84c2377a924c92f125a3ef2900c26304be358a8c0d3751ad140ae2ec8e1c95db4c845fe4acd803200840464ab980b64922553c16703d12a265788aed08fa26fa52cc16320420dd2525c059251926de0ec84aa906748043c94775807a36721c1c10b04df0e0c3ba8a8d10663f2486585e70b8609bc2ae88311b8e4d647024893a6e6398a137c7750706179c2df85c307a6460482a8a8d10663f24865826f06b649b2137c6c50d7a4c3c4188dc70b860d5c13792d7111e2a7c4d9847f1545223e9b48e0a90670e0c13aca8d1ece0c12137c26f0b86157448b85c10cee0aac2d9835726ae12c44198dc710622ae49b38acd154e26dc449888f15822b2c564813d0dc208ec0bc84d704e920ce1ab832b0b864b5c2ae8831122e17042d9937c84df170c2ae88310d8a1af413781650d4220cc258933884df170c41889170b8216cc195835726ae12c48158a4b146e29545378a5d134e291431a813d047609ba525d02b1fba2a24525821914b14df67ee83750f0a1d6c9be8a9f16a62bdc58980df043209ca9becae326ef32249a25339a0564d146448a3f23da28da544cfdd06ea2a24525878501be4ce2815ca2d23da289280cc1ef2055297e52f8d3e8abb157411345e18dca40642f04ad9958a2b641728aba95df11fc577502ba0564cfa9b5cb3b207a2c929b4cdcf04c2359a9abc6c50d7a267a59acb3d166a2cea9a5cbd71fba2cea644d36d26964d5255ecb25108e2cea550ca9515460b94549482195ce2b1c1728abc8eeb4ddc9b4838301ea4d5c144937b04d617340728111041208149b5877526be208469747758eea4db49b888219b9e20846b3477595422a7c5498aa3136632243ba537b84f60a229bcce0b26f2350a9bbd36926ee382a9bcc22d1b914dde1c1936a9f9b1b1435e8fcca6eb09841318dd0a697098497d4fcd8b2e4b5c1ab934b1f994db69b68d20a6e7376c1308d72a6e335c41308dd8a6df2b1c4238ae29f6f3edc572536d84c234aa644cc8915353ede571841115b920864108fb70489118609f8460a6d30e0c9b45345a68a350a9b4c28901ca4da4182426f843209ba9b5c28901ca20c49b4c20502214cf65628a97068e289a824d02b2091217642e8a00a6774cf45ff502ba0564cea84bc09d212d4d9e54a91ed153d3f7e0298fdea5f735dc1188d6094bf399c1188dc4872f14fc1cb454795be11ec4dd43838a8e0e0c36886c50d9e1b2c082810d1f5a297c31480430a8e170436886c50d9e1af497d869d251e450c0f4936926d63df49b3536b8da21b3c02186c50d7a1a7494781e926d220c46978e0d1c1238146c9863f02ae28429b4d2fb2286151c2e08305028e4d9e99583d2a6c7392c1188dbea68b37241188e6aa687012c0268dbc94bf1b1436586d10d9e3eb41ea46f785f60ba458743838d8a1af49a183830aef1a7422186a0870718a452f92f926860e1c1ad9143178a010c06892570a8e0f4c1448bcf01460cac33b85cd1f7a4d14995810d0bda44e416188311b8e38147048e0d1b9e382c37b8dff0a9e14dc31f8577041a3c7c1c187f0a687297c97c9342a68b17347de92ef26554d0e1ea85469b8f371c6a08d29045e34ba6e3d343046608b46e353439b6e08c470452f38a7a14e4735528d8aba08a2812c5cd05112f3e2ae827f0451297e2a3839b0c4e0a242e6810d020a05941ab92fb0a2e151c1e69143265644e4523c30514bd28762f7861a8cbb34c470e82311b7118862b8864c8a8f2874946835b178a4bcc2a386270c41151e35e86c50d3612c450e82850d964094946835b228617049248357065602cc5ea8547098a10f42378bfd03fa3f7452389f105b2)) (q (ReplayFast.packedGroup 6 0x135c49e893b09b631346a98c4b07b204cc216839d07c60f0c213cd1918c634342138c7c8313062401751e39896135c26e84db23c6313288ac4dd09ae136c6268d53189604cc88a91e3885a112a88ac4dd09ae24f449d84db189a0f1402083e3885a189c88a84710d8618ec0ec814b0a620f8c257517ba47a101c20683df03be4d8429850a783b2077c91d84ae9aa7135c5fe4c8583b6100c2574c5388e211bc0ef86cb0819312e26b84d922f6250c26e8c5309b631544a28c4b0266478c6428d53214e11c28f1d17b236f136426b8c12a2f73f8426e84d922f6308a840d08106f145ee8bd8c4b08de13648db517b98961aec79481d108e213648bd91b787562fea8bdc4dd22f5312e6258fe189b2136c6164d158dda4b12625c4dd21b204cc68a8c4b1fc20eac8bdc4d918453f867f084fd0a0610f42c083ca9fc3137426c81d103a611d436591b6989745ec79486bd09ba13646258fe10762077c8dbc40d1845312e28f851d09ba136426d8c4b08760eb401283eb080d45ee26e84d909b607440e98fe11896437e1d685c90819436626c8bfa9a2b135c26c8c369a13101c20486cb19d7077c23b4cc5880e102436290d8997b129c25486c521bd32e696f84068cdb19b43388530995f17047924ca381ce10325acc6cb080211da3ddc5550c7214c220dc2770ac50f661ec8cc50bb2332c26e84d70836342421287c30f6e106220dcccb16b21f443e08425195d0f666658cc50bb2137426b87bb199633141ec8ceb1946332c20d8cc4994710f468a43d98a6e0f6264bc0ef005d1ee63dc87a2990b137426c84db09ae31541d58c52826704cc64b8c848f5b1edc3d647bb88321eec3ea8b58993b016c1e2808c992f150c66285d90736137426b938c991701041e28d7e990b04cc2a18cbc98f33c8c9c34c67875649725acc4db09ae46da099c133193912ee05280cc8837137426b85d908321eec3f084ba87b34e5c26e84d70bb21062099cccb0a66478c3e08425198a3c8c1ec93990a2a14cc26e84d7194632bc63c8f41007a106c3ce87990f2a1c9c38987e10f6e106425d8cb9093245ec633939b16b2325c0cd8263057e04ca5accf410f3a1c9c01e8b59017609843f68c852376322a5accf4316b21644642539b8ba23c7428a85a516b23214122826b05152d6626c84db015e095c1f68b3919362d629ccc0f50a66106e26e84d708364e5e9748390884b17bc26c84db08494e5602c91c08977136426b84baa727029401744bb8d0212ea213c4db09ae055c24184270f821f429c8c09f014a3c921ecc4dd09b2163c1ec538f80e61c2c3df442789b2136c08b8426a71b2ffc5fb8bfd27171bbc7c5538980f63f229c3c58f07b94e160198072a06f07f481b5383930e2ff42098bf6a3cf07cc03791e6a32302bc8c85381840e13f29bfc35b0d454dee35e840ca6d7006401380cc9deb3bd411453618c7611d287cc31921f14d1e28e85150b094cde84e82a2a617181430086d2a60727dc4c3806f15a14bc620f92e98f721e5a2fdc5fb0bf21b4a75ac1f90dc63ad41be502183da0d4c05d81a6a02719ac1944fd583f23c0e1a48f028be707b47ea45d781be404a27cc5b9043220d2215c6e903fa0df43c488250c66193c3c687eb09f204fc81082fd0c661ba40fe84d706d210442eb91ed06fa1e243c2872b0f961fd49208f71224e17cc2468117009a10aa810c2fd20414b263578688820307e408052c5899613ea7bdc3ab1ef6429e0ef840c9e77462c79d90b4a06707e40378101a2560402810cc1120423fea7b8c13f08fa4b12641c6e51905344637082f11a2248b264dc3ab2211320e0fd841709f1123e17e8ffa88c716e41b784d90f121e343c287cb12a61fd424784628ccf150c2c244c98b821bac2f580e71ee2497426493030b823c9427286eb01ea155c8bc8c83206608048538c9b036e199c34d50a7a4da1a74333c6671df1326e34981ad0da611b40f44c83a2d619dc12d8c83009e326c661853d214d3dc608584c9a606039c2e08f2524ba13941008111099213942e092f10dd617ac92692e889931b342af930b1df23dc40f492c909914c2e37585150b0a17aa981c0e724ba170479284e50dd608041d583ad0bd60f1c1e1811125d24bc498185250c794c0e7b884c90c0218f297bc8311c094bc6375883d0da619a47b852e98166013a964c46b00c60efa03cc079000201da0b0c2ef02c14af62af86d2a5373ec40db527f84220a0a924c1f9209148662b88e8aa1bb113c90c8446a18b07e4781506fa6163c0a3b1c4dd06de16e43b18272a0c344ac07f4fcd83f2193274bc1f920c203ea749c05f080d39f61c68446916b22cc45a802e9cf7022c02a805b0819360e20a914695ff097c70e405f877e017c792476b95fe1dac5864d7f80b6022a310c2fb0c41303e26886a297e31b1435c85ea976f15f42bf8664976318a43514acf981e441209ac6e720de0dda097c20502dd001609a8005025d288e1998a2295832894567833f15812e7e102913103692d760a3816e959b14e492f46fd8a761bf2488c6e125ed22e631c93028f371b7c5f8473f85d64b22313c63925d113fe10384fe8b9719b4978442f86b24372004c38900110e0e26c90c484df083c39f416582ca1b4436286cf0d9609bc7d6858684df0e0c13785cb085e08140b281070c4e45a21c1c6bd208e) (ReplayFast.packedGroup 6 0x21b447181eb0712458c365838b071a11c40ef840f03b21b0c257836d03a21aec4998923123a24dc26c817b0dae19642819047125e214c98080d91fb14e4e26592e9271b00b40118029003621b4495847f12654c9643e84d1126d3f6e0439324918f0da41c188c69e7b3f6c1e648c78f1a4172462c4cd10f922f69968347118922d636e8376915707bc0bd81a4912f02ec5b547ab87e2497c3d590b4909b060c19045e38a561464293852107120e2c44b85671c9238ec72983f1117a4b2479e894d080e1024455884d118e1af40e985e31e52231244bc029005a008c00d88b5070e0e241e5452fa64a14bc69e88970a324c942908584912f398444b93418462370a83dc1f50dc641ea993c44b0d32111a980c5b70b6a233646692c91239088e2a88222a36b1b0c34e4fc38052149c12b8fc29e7b0e241c5932688bb13148da44558ff2115422e8f3d092525361c4838b2581229e17982f7114d178620885e08e3b1b7c06c84150b6a15c438e4949a6022524372894ca6031b7c37089469cfb0e1c73e52f38dbe15c48f351b587160e348da52e987120e3496fc14708e14b5638d80fc89ff1bb427f4c7d870e0e2463e83caa59317341c4838b01e2103a962c1d903a206e2960c5c1080d49fe0ff81b8838307041684b2396462a42931c1ff221d0ad69318da5056a3642931c2b3057e37da928d2e908392ae62e08ab8982311fc09e82eb1821256e966895aa4771ae430551e3a6822d228c9c5152325473e9798e310a6a38ba8dece610c8239928dbc37301d202b40f44a898862112a2a3c547151146ce57189bb08fe2b9a8bdc4d30932112a8afcbe908f22f92070c0e701c20fa288ac5f1052d43ae29c854f2391403e704863f1c193dc601e900e8f9311f409f87c91ee1438e7d38282a1b3170499550b981ce32ba853c1f1096a13da06ec41301b203725bfc2e916fd42960fd92d4a01b40340024ec98756328a19ccec906723612850c6730651127e2cc849f07d541fe057859d04ad419600e83e682bb036426e87890f1a1cac38d81cd02ba065407d5045a08a03f27f0c44303713f7e1b883629ef7147c28b85849ed7138c8504eefa13a0aa26c1c4152091354e22792510895346613e822888db11b41e047e386260aa20e1c2010371040e13b91b30fc503f607e81c302051ce61b6813d0e71343650686ab8d56281a684c6dd02f612dc5b54cf581b2360a675c227044a1474931433984c239fa0e4c3390391320e12980a72601197e17d8ffa8923124c248865f07b5178e2db86e51906105c2f1486d90da21a40174ccb8ae208d2662ccc525962842662c2f105fa27725e6cbcd169e0ccc58e4bcd86920cbc5e649af935e473a65ec53d0a7214fc7774cb98a3a14542c04c7d8a4214642c04c638a46146c2c04b59842649fa4abc5430aae0f0c2c2476da15606d2399d37d1c611ad601c819b01811ac62a785748d5b07d40fc89568d1742948af4549841a025c37944d781763cda213d1bd02610b7e1058fde8583053c79b41358dba1694964813483930b7c149865b0c2607243b682c083931dbc3bc81c88773320c7b5933e83cb0b240b7418d8aae0ee2099c13309ba136461184db09ba04cc0f2818d085a30820c6c427039e12fc25586b909f506260c6818888ef00fc9c94405828e3e3a1ecc42d0951079609984dd09ae30920e3c7330d1504ce09981e5038e24fc6a941c789b6135c617813387b2079437686ef09b611dc2a48c3117ca30d425f81330c1a1ac40e386ad09b64e0482b8a0914fa0bf41a5840520fe4cb22a4c47709b630ca23bc3d918c607921ecc3d91fc11016099860d0d6a071c35685d918f90f660f284d9127e2fea1d1cceb081907960998cc5199607942fe85f9074634241d591b7214e11ca0f2cccb198a04cc26b81e50a8a150485c8bfc874710141d18ccb198a12641ec8c5283cb332c2028477198a135426b81e5085a314c1d5890e88ef0e341c583891971079691e854922f619b429883df1e4a079423b86d2880b0e8c6658cc50266136426b843f080a314a1d1c4d9198a135c1d18c36880b0eac60943a399960e8c2168cbc8747332c6628b5903b6101487583a296b3332c6628b590d8a0f642064b599996331426b842d095607645ac840d07562ff266cc66d0a620f7c2564ccb998a135c26d8c2e998b13ec66284bf1fc1331627d8f2903a2074c2f284bf21b1325e0c78675064932162a085ea98fb0df4625c5af0c9111de361846919090e8e0f281df09aa1b4c1d183d98756354a1d1c4770946101a099cc4b07460f6409983a31896318e35d84bf21fe074427e493f8d7a1aec7bd45498a3e148c1da917a884f12fc27e413389ba136c61084270746312c09984db097e4b0427d84fd21c6073c0e983df1e4e103448f8531075a2fe2213c3a318961af41ecc4bf09f50e8e1ec83a308950f661d18c63189604cc26d84d7071a0f64216893f086648f420384258932113a1eccc631aa6136c26b83ab185d0e8e6318d53189604cc26d84d7070e0e8c1ec83ab075e24fc21a8433073a00bc91e83e101d63c921ecc38709b6135c216893f086a10cc1ce843d247a331420683e1192d0e8e26d84d718c6354c1ec8ccb0746109c1e18c53185d0e8e26e84db078a0f248848cf51a1a10943e187a107463d6c2a4906519b1318e8f1911509ba)))) (q (q (q (ReplayFast.packedGroup 6 0x32442491810f0e207434684b10a02115622a887f90fe12cc44044558d1a115443cc4b71285214e46e884d042236e406582191121213642588b7042a084c1a4835310a6213443c484b916e0854109890310960cbc1a388f9109a2212425c0cb1152212c10c88ee840708ec10148498dba431482e88489113032c135828690b70614263904e8fe70ddc88287f3113d214628184d2909708446dc477784be4d521c4c23b1119080e1098dd081ff08bc6e440d58c524dfa065c8990196232c10a821104260e242e1828301aa076c3bb884b0406230c47f81f901fe1c643c588711296404c47a832f06ea1fce17088e881ff084c07f80b326e1080e42587770422084c46583890b860a0c06a81fb10a21ba4101884709ee4d743f480692069080e1428213004e00643f980c904051fce25882110426170c14186e901aa1fcc0e981db0a5a146c29485231112216c44d90710166413a44dc32b24fd22261099371016641c419581b890a3232c1c4828504261ddc42888b090971ddc4658389050a212c1098851a6d64dc23bbc8cb07121ddc142885090df0d6c93f477791961ddc43780cb124d220e809835c90e31b747ea486f8826246a436c6eb0bd50e2643780cb1196249c1c4936b0be50e264968777123616d410888fb10da17cc0fe82d902160e242b3935a90df032c4658777124e246c208892c90db08449af810b0be5040606c810090c337bc70082af1b3917860fe85e090af084c43e485583f24cfa429c8b112060cf4478484f85f615c41c4483ba5f63482415c1f91b05032e46580cb01ca423c5ac45f38426080e9b888b68197214446582110426080c06585f3125a170c14181d30a0517ce2f986e711f517ce43d88cb0eee246c20a85b501b2084c45b80bb0be648048a388fa84071ddc26682028fe70be481942038406421c496477781e217345ac4203923616d426e820310a20854108821311c21ddc14181db0a02408c36a86b9126a24c447d83290c6a07e4172837d260e23ca3bbc6bd1ef11dbe109937088bb063c22e45c78b8e0a0a3b4c6e30201195e2b886568e7f1b8493d473d8036042c5cf472d97a63102394c03d0a7e1da2331c3250642166c903465783fa10442da83888cab11ec438464b84ee0a22308c9df0b4a27822f1c50b241514be60d8a77096e304a295c03d022e441c1cc45278082022a290c6dd18e20dda16fc55105bd14666c38dab1d99136e0f881ef03da260a22ec215042619d4194445589721a321c6c0f101ce0a1a1c5c93f1f150e263738c0c870f1c643c58374865b1ba419643838cae19543f942d58c22183c93c402d8c6a0b9432540298ae24a82011c1f5267d006e4998383005200b4011801b25d20b547ed893910aa429444d87ef0f1e197c47e42d58052006c974890c8037006c1c182d50a5e0e241c68471026e458c3178069005a008c2f181f71fc6183431488611e690cb6915898485ab00a449042938a7240442a6873c805b178c2658e7c804700a42f18383272e250497488eb10de0bac16a832d1292251c26d8023110600b4396882b0c9e15c4450402da5d221bc0f588eb027a0e0c1c3402391d611744a284d9271a4e5c295802d00462364152842f11ee198c149883b0eee1cfa196d39d071642e449e82eb027a11744a284d9271a0cb414288cf01be1c040bd817d11063f0c47b432da72e1e1422a88f70a32220c01188d911fa0cb4444451991fa0cc499644558a561464293852108aa220c45e88fc88ab13441ac88a685ab4ba443788eb05d604f422e89450706215c0f982d50e520e1e9cc816285ab215c22a84d9271a1dbc380838705aa05f4148842f11ed00a62f1802909fe24ac436884f10da0e0c29780690706214c46681fb1e1a4292427c84f18fa253442984131239213e4278413082e24244a6891290db241c014444d83fa0bc47f440298052006a1c3c883271a215c0bd84550e0100a69cd930d11fa04fc1c1907a804713441c3838d0c52113200dc02d004600a400d886c914f1bac851488983ea1b8c17b8383070e0e341bc87890f1a20943f5864b0c1a113425884d109963fe4441487da6da350a438c13f2481218643088a71111218642c887105ea218242cc2f305fe2e5a2f1c383070e0e3442c85e3088e112c25884bf099a183449b8933124621f436b865906a623f4638905c90b3238c1c18029070e006c1c69393123214bc2f18447010e21649928193017603246b95393a72624aa9cec1f511f94e5e31a88eaa15b0d5485648e3a72e238c495445581b2035c22a48e391c60e0c2978023003602329cdc383273301a42975397926e4e4e73e83830962178c47e83491fb94c3617e88fca6030b749864939870e0e241e68c7d010e253449c4d838b6a360a471c8e318f90e0e1c18e7c91c74b9c47152c986963422483cfdb120d24e642a841312713cf60ff81b5125f07640b748c58912134a26dc5b50b6e115649e92c9119d0e0e1c188c5125611e44994383a71a132c4628f3d120e4b9c49b8fdb10a624bc98086d9097e248c32c88cd09b612c4266887d03da05ec1c18454919b036406b88cc9e7b3cf4499538d86d223f279ec02d004600a400d847d10d9238e1c3838921963cf2462c92125d2238c462938c91c70e248b1838b071a11c40ec86c3095e064c9c984d325d200b401180290036) (ReplayFast.packedGroup 6 0x2306263818524fd20be21690ff098a4bfa31cc17b1fea434441741c388de18e4152400d9f0e02940219257019a3e1426381c28003000400681308f4f0694448457b897e14040e890fe84471e9c11145798af614142bc4075806a01d22adc55b257911de21b85ff0249006e00d8476917f006c66c466d803619b21f1c01b07c51eee00d87ba8313006c0c4476d80361db245dc01b1f0522de00d90aa9167006c5db430d80360c320b5c01b02d522c600d923c915f006c91748ad803644ba450c01b226121de00d913290eb006c7de480d80363c2a388c01b1fd5199600d8f608a63006c33244c980363c220a5c01b029500be00d802e85bb006c298423b8c0a126c21d41bf857a20443918faa8187030c34087110e262044406861b0a1e26d20d2c0cb04d60a1c11d8019034a0b8445841a58032132416e80f5034a08ec101832b019609ac14488b1037e21dc43a816503de0dd43c487850ee21d6c89485d7117e22ec76488b2834b080c19580cb06aa0d5c22e88751192230445881ef20ba12dc964908302f61e343c287310f061d6c0d290530bae00e479d42dd8476132400c82030656032c13588ad05ba0a2414388b1037e21d40f783750f121e143b8875b2602175c45f88bb24ba0eac4594877840606fc1b1486586fe497c01d9028908b245448784791215132606582190477006445740918ae2382200cc2030656032c00c88451112024416c82c910ee02cc085823b0432219447688dd0dc60ddc3c3875504c908ee0a780cb0422084c264823b1b65132610a82111b6a36346e584c91a5121de06580911112211400c8211042621dc10c88c290ef0b64101832b0196219447688dd0dc60ddc3c2875b189e23947ca88de812308440658091043236dc17082e91201024600c82111112211410988651b66024404388de90cb080c19580cb0476236c45b835508ba21dc47388a111b92116065826b050e006410a83010406032c1358213108a2194465823b119a236c14481bf06ce3ebc80948cd8196084410c82dd1b6d219642283010216219417682dd11b9211618088d1108a234a461cd611186372242bc08702d920e629e8f3685cf45a42274019911220e4183801902160b9c4324019911220e4183801910ad232e1088213012236ca42bc21126f2084c42b8865045a3584461c2611b650066065826b004e006414481bf01a120e61828838917b032c1358289050e06fc5e248b78406236c1ab88ee90c704542f8826e9073084445b8db71072211417c8862916f032c1358287051206fc1018219116e0d5c22e883910c621dc47788e705f24b240598864916f032c10c88b68123084c6e7822d012122de06582131072236c431823b05f2373a42fce61268234f2173c2e710c60bcc46842e785ce0b7442f48b5a6aa34aa453c16510d922860f784b725920984841488d83ea2962432c213111d2116065821104320b846db48398196084446e886504320b9c6db452384322112267c08722d10de63db841c837f22dc0df83790216414410988691262148c493442f9aee377c1308e6a86f306fc190c087120906fe0df88a1099e080c0d9888d085e0cac10883211b8e297c9a282d909de13b447d893506f21a043c48825080a20e2450c88d11372a347c7488d84220c841828dc68fcb07c43f246098a2e182232bc2fb0cad22161a488b48f5714f43d548818cd24cc21dcc1fd077111b62af846c8fc7047c3f1487f828a4e22356c1fd0d5921e6052931290a704cc65444d98266340a076c01b04d6032c076401189b200423f9c36d1fb11f9636d87e48c13147c304476f85fa4ab23aec6e122391a9e17191488be71b8c9754455951a05b2190c5f308aa23ec101832b0196238449882190c6a0c8409b8f8e8be711542b388fb03fa080c1958869126211fc4bc88e08a4711fc44944559ebe133c10081bf0196252c47f85f30f0a1d6c22a893b0bae086447444558a36148c92e84551f25133e26782028be7080c19586dd0fe510be45b8203085e1dbc267c1b3227e249a217c8b7037e17cc101832b004e08447a4935d26be23ec84c842f019608541098def1b3a376469c8e5b02ae08ec264c0351f3910be101852d0a360b243164321a20a0b849618788837f032c0df8321047622da190c215085e23ca0dfc0cb04d60a1c1018215085e133c264835b0642214c101832b019623d447f893b05da313c3ae875b0ef61e143f983750d4e06fa429c4c911f6080c19580cb220a1e143ad8c4f12350c86101832b0196235c4698acf11a9080e06588530642080c45b4321842a084c1908ff111e5214e45b8321042a084c7f888f3065e23ea426c4d10375212e0738f24909312c45d84273a20a3e041394839923e48b44984455878e1612190c455064223ca22ac8b7109a080c0654321909a212c45b821504261174190818310a61154473887703de12dc684937521051156424821504260c8c35c83210306117442584550962409c43f84b910f1115610a82130642060c22a80b30196214c42586dd02ee21341088b6b10e608646dc4455916e214c42586dd042a084c19081cf06461ae4329818308ba21348c08455210a1a340f7883910e61e3c17088b488ab1b7425885010fe61e1c40e8454909322dc429884b0dba08541098321039e0c8c35c86530306117442680270032)) (q (ReplayFast.packedGroup 6 0x200c8ba490988f22dcc10c8baa920f1e243d7c745046d078e0f18c9e8f4747e41f887af0f45240e07c8f3692031fdc64648fd879a155c2c048ed8a2e1602442cb8b171a11e45cb4833805610f465d47f78a7e1fda179c2f305560c020f1c02b088632ea0ebc1e309be138c0eb8cb502da4462179cc91196a00ac65d8833087e0bcc44288ed09ca08bc1168cbf19623184229927719410bce44282ed05e60b640f184e303ae05bc4f748ed9962114c8f7488585b2078c65a81d702de215e26f84e30a8d20ce66682bd18f51ec639387b08fef0adc80047dd9962466c63d47d982b200f465687908f4b155c1e0475388a6125c3d291548d8f3e44678469f807a403224bc4531eb50e566408cc71942327c6348cb1196a0e542298832891b17bc2f881dd83ba32c223dc58f0b2232948ec8c8688c7108422443f989c613846728f9119f10bbe27184e119d23e4468741dda3ae32320cbcce519ce0fc4671415f86d2036443881f916f904fe0fa88ec80db114c1f8845907ee1f6424b402b89621b1c35f84df005601b45ca899f0056137c0368b95027e057c21084e1186e13946128b4909c630bc26a891318860d5432c8be917961b740be8c410c66065c5da888502821e243c687850f961e0c8a5846707f2125a0cbc4df05ca2ed209fc4b103ae077409f81b9122504fe36386bf23a501b627084e3027e3e4426f806c827f241c09f819302be486c220811309be138c6638c9f18f632d401e8fa10f3a1c9c096814f2231057e26f84e100db00ac61b8b4902be31a403691d9198e0984643415f89be13840158c3709ca3e1c036413f92261b1c35f84b10d420aac0ee815f027e4764194835c82bf00ac26f8a812436469c634819d18f504fe26f84e1005630dc036cca5091632c2015c4e100da00ac48088fd091a215c0af890b120607dc09f847b09c21ba417791fd147629fc963834108261f744af8a85050a18cc2318a4882bf01b447e84e1091a215c09f847b1226240401584b10d8e1afc26f8629122e1a7c19589030fee1f7484c87890f1a104c395815f0ea629fc4c9819712a60a145bc475380da240436389130d7e12c4314869f0656138448188fd091a215c23d802b0fee42642098357096a28ec530895f0ea60a145244903a1ee29a242bd1d513551fde27082f915c212d4514406d891a13840368903038a215c17c87f6920701b4246890305ef33145f689ed05ee2e12481c4b1120501b625881d703ba01b4484909b121d2426246891480db01b4271848d09be48fc370802b096213842728a9915c22b7456f89bb0fee18cc09f81f712062adc5638341258e1f749048463050a2aaa32ac99b0966264a036c4b1091a246448a82ab03fa138c26f923f0dc2064c0eb81dd09c242b448181b7179a268448481c5016623a480e863300da1e243c392a10e561f2c41287550ade1954893922d04d21a046284919891a12c42708857120624561838c9092071b1c35f8f98891b123425881dd209e00ac25886cf03c61afc27181d709c205b408591b121ba45ac2f5485797ce12cc5f747f795d212cc57046e5803a022a246c6e5150a1234534875d85f628a2246c6e5005628ec534891309621b1c35f848d06560d0434f8629121512360fe9223150a18cc23c86cf0d7e123495046e589c2064c25a922512022f9c61d84e1168e0d1c23c86e505f62b82372c1e303ae138484c8bfb0826215c4c9448d8ace17aa0e2d221141500ae25886c70d7e075c0ee84e1005606dc4808913122a240c48c8a830b6a1b9434d84e114fe23f448984d50c1a18a44858a8508f218cc48d875d1fd2446c24681c50fed246e17a8a28923312c40ee81d7005606dc48a84e11202240c63d819d18dd245663d84b103ba075c01581b709be2a040ce8c689227137c270890d889a310c61b84b7150111361788a87096629fa015c4b109be1134015890d1f2e331a486ccb509c212c4226802b05e224244d084df1f6a13a423d890d03c62a1c6018a1323963e3a487c90f09663122487c4e118750bc625a84b9187900ae36386bf0d361a8490d832b0c52009401591a723620d641788cb509be138c0ee890f223220345fc490f89be077477d8479101a3002178c4df09c6135427084e5185e309461b8c3f18822e545f48bcb0dbe16d4319836905e245141bb444d89c213947c38ca51962137c27084e5091630e461b8c23168e10442268c3d121b1694682444d89be138461b84e3185a12c436386bf0d3618343148b93187611345f3490b89be13848f04909968e12cc5a7490798f6489c666490388222a0c25a8c389203137c27084e51846309425a8a7a91ff004c8d648f5809a23d247ed225244523ee31b901691f3005400e80ab011205a455347df8fbe285c23c8a148fbf11ec3ef48f7835e3cb247ac45302ae045c24187d10f3e1f048c248f38a7e1a0437a8fa091e30aa415282c32351070e0e1814908e123be1308e6e91db04fc8ff48eb8cb212dc290482f91021aec41748e988fa4b72473c1ff125e413a472c4b70c71238e0e98f2891c3069444c48df885a11c2111c13d027e088a46ec1a5110d227e0d2889e91b713240b648d980c6491a46bc0bb20e1235645b81b691a71fbc3c7848e91a3388415b8de6919f03bc01748cd868e40f2465c0c724d923260ff81d9036a230e06280c70991) (ReplayFast.packedGroup 6 0x18a4180493b9cb239543438e1492734d5c1be423585c2086411a49378cda12b249ad04d1f21109e01c8427231524ce22981170bde1f1424b49319caa06746b8492d9ada39041308dd4925737746ba82611cd1249e59f8b3708f22cea491c4b9096629d2490c11d005d247e0c5891d830e00ba48dc0ad07d5246627e84fb03a244f2174c21905d23cc20b9c1d302e5234e4699288922b0814072819891a323446ca4235846a4d447fd491381da0a0a3b0c27720fd1cde030805d0331186e0ed8f851df2171420640518a7e00ec2f88381022a3d043fb82b70fda1e4c3cc81eb1f3606543b2881124ca0a5c30d813d0cb61b5c3468761103a15240288736921f14dc787490b821e066247cc2b724c91fb63f68fa924a5236622691ec90af03c47e2484b8156066241ecb3310674aa45ff47e587d20f9c2cc84aa8fbb062c0cc46d38d96157c42583bc8d8f1b1c367c6cf02b6055c6c946cf9a5e056469146c7a69e34f235fcefd155e2e5c1728ab28023004446c45fb8022433a2adc0110ab5176e00888f88bab004499b4589802246da272c01124c5138e0088c8289c3004477744df80224c5226ac0112615123600885fa87f3004477a43db8022407a1d3c01124890e56008924e872700447d642f380223d5a177c01121390026008800885ab0044887411d8022047214ac011213d091e0088fe483d3004441e41e380223f3a0eec0111e99075e0088f62837f00443694199802207a20cbc011261649f2060c03f240902fe20590cc812b0fc4026938f083900ae00888d90779004663d81e3002200f401583930f263c7490191d9084213940eb82d524ee0e3c6438395198e31a4122826b20cd00ae0f1801109ca075c16a9277007a0e4c3c9879f005633ec6768497200a334a015c4e503ae0b5493b802b1942078c008803d07261e4c3e08f230f3e32ac22983f101824aea015c1e3007a0e4c3c98f230f3e0b5427281d724ee32ac67983f123f2425c66b939519bd004627281d705aa49dc0f1803d195600ac65d81991f421e4c3cf80bf002210fc678809519f1004605f81e3007a06647d087930022065c67e40bf83c600f40cc8fa10f2e1d243ce87130f263c7429e801107ae480c0df8ce118ea025c7a38261048a17447ac80be837f00ac65d843f19610666008802b1976347c21f8d0e832f32ac00884e503ae0b5493b8cf70f3e47e48028cda8183143c28681be812b47e48028cd48023004430688328023025417781e30a7e00f41cc879910221e7439387930eca0b542b3885703ae01a417984df09c613842f887f7022a1ca414a87ed052e4d3430d836d18ca07ac36b80111e42461c3f28c54812b078c29f803d07321e4c79184e503ae0b5493b84e309c202540608199041a16440ee8197240631aa0cbccab09c613841fc9097032e0fc436341dd83c614fc01e83990f3220443c987650f3a0b542b3885706fe0bcc2f887f7022a0a549a6861b0fe20db436b821d0022461c7784199812a078c29f803d07321e64408879d0e4e1e4c3b282f3005606642f887f7022a1fb414b861b03d616220dfc3db00160e9a0ccc1dd0183078c29f803d07321e64408879d0e4e1e4c3e082d50ace215c0eb806905e6045c2f78f3f143a402c0df92bb269a07ac33e8f20812b0b540608247012a123433e819909a912360f1853f007a0e643cc881105e6123430d44d589ca075c93b8cab03c6321c8ec83f90f56328204ac20b03c614fc01e83990f3220443ce87270f261d9442b82f309aa17c43fb8115052a1fb416982970c3607ac1b6821b032a422443280950efd091e06082468333078c29f803d07321e7439387930f821e6416a856710ae075c03482f3022e17bc79f900b25764d340df81991e41091e0f1853f007a0e6427281d705aa49dc655890b0f56401448740c183c614fc01e83990f2e1d243ce87130f261d943cf8f1d0c1a13940eb82d524ee159c655838f05e600ac26f84e309aa164404b82471e8e09841228f4306d6196c2ea85db018202fc13580d703320654602841520ce3134873890b0896499484591d719a10b560f1803d197e47cc3cb874905aa476490181e30a7232ac6438c69198e11ee2ec8f4685ab329436786bf0bd6078c01e8cbf23e61e5c3a487950c2a1e74393853923e20dfc179802b1976137c27189150ae6244c8f7820b198e11ec2d482d5196a333462b843f0fb9244e4898915995632fc2ec8cc692271b3c35f8cab0bd61394914490185920d9a42bc8570f22078a215c2fd0855215e480879d0e4e078c01e82f3005632ec666843f0fba053c42b8cb4921f334c8ec8cce9203078c30684df09c620cc65a8cb10a8e475c0a78900921731740f1860d0f3220443ce87930eca00f41798cf3106633c48eb8ce30be21fdc0089187269920ce0f1838f2191079e6148999082631020f1cc9f03ae477c0f184e322d632fc48581e71a0e33bc4198cff0c7e114c61948339066327a0f3c90b193e075c8b586bf03c61b3c2f58cbf09be13940f385d91a3e18fc39641e79216327c0eb916b0d7e078c36785eb197e477c26f84e309ca2864622863f19ee48a467e920323ba079c2298d129217327c0eb916b197e47c436786bf0bd6477c0f1802b09c2139468b8d1d19e6342c68d8d01070217bc2ec922919f6476490183e519be31cc2c5826122fe))) (q (q (ReplayFast.packedGroup 6 0x1c1e6e48d4300964de47c6459384aa00ac6e48cff1bc234149a3925d1c82148c7b78e4c8a47164c684402b84aa341467f93470ba203d408585e70a46374c699859104be383c68785570b0a14cc7898d1d00560fbc9c890b90e0e347e990841c8e0f19dc3408e2d03661f8c1f5402b8aae161478985331c1e36ec025810d0166013c07a802b03520c140a78d97006a1c1c0384d1d95b237ea687c25519fe34142918dd30b2236ec92e8e231a1e34247124d0fa68e3dba3f1c36706c60b0c33a4523850a159c2e880f50a7a343c3f18ae1006e209c1f7879d0f2a46fc38587b7008e01c420f814f09ce148a3f1c5570b0a15042f3810b0166013c9a38d2b04be34c468387e32722354c85c47e38216155c2c285411a8a04347bd802b060a053c3f18d2d0fee348a687c53d021603d492e8d0f2686346e79b814f060a1b1a68bcdcf04be37e2689cdb304be36e2687d3471a6a34ac69485911a123dbc69b4d0b8a7a1a049a54d09813a0fc48ce91f89a0f2b646974d05850a095472c8e271f8e042c69c80f51a07370402588391ca6055c6ce47078e061c1c3b287490b5219dc1b3836305560b0c18492691bd13406085825499ff4d1c12a8285240d29c6330902494cb006444a4a5d899205ba05bc1150fda02dc43246618cc2299452e833d14e133f64f88c910b0933e601b913700e1095612a8cf919f72a347b38cf699f30a1467c8087219601a42b38ad116e22f545fe8235174d33e612a8cf790620c1444740039c4a000c7114cf3840a1152677c0031bda36fc3a98e4680070fc420e87b50f7e3c8c385800300e1337e6e08def1c6e1d4c7284cd18be2396a555cac715c62b747b48aaa99770fc485a87ad083909562f4825519de33448238cba99a33dfc2bf857d042617a42f38285040a337c0888c611ffe149489c8bc8997733bc12a857f0afa0a1483f90b90bd2179c2e88831060a3f1c65d895720fe1b1c6328a06997738146978e0120aa3dfc546907f042603d41e69119197646cc76e93790a7a209c3ca87970f6e1d2420f84e91c0e3344678cd6704c637e2668c21318ea06fc3dd84690b1616a433b84d319a2464c2254cef84aa0a1483f90b922d649dc0438831060a33b6700831d9ace37f46ff8dfb0f56382a179cb9713ba0ab623f8b9484ab0a142b3934725c209540888209040a148a12ac285268e095412b818b06e24b847bd85e90bce043c94e81991e32059c41090cb1c0a2f240df82f318ea0c741658ca5055a2212674c233085d339e9878d7699cb2b8c9828ac699c702ac4564ce19cc208cc69e4b7f844e0894289918c8d7f1afc5cb82fb16fd337e12a851d0b3606fc12a84e30a4a051c31e4cdb93762b8c57388d3158d148e5d38ad117fa30045b8852313ed2f3611d844a9793155431e4a65865e0d245324bbf979a2efc19e8bee8cc30d1c1a9833b1785094e12a82530a3a19825decbc917c20cf45de4cd98dd61a725e4c349065e2f2266bc48d05de0b3a66ac341069a0d3c53841c9942627a40e489e480f3468403c4cd388d2112a668c20106aa138a667c1df03a605ba666c5ad02d9331e055928a998b0c441518cbf8a4a48ca65dc66d095e11a40df4cb58b3e0b72641c36719060d8a658c20106c532b60558258995710c423844338866134a654c6df0c9d3146194866f18a132962a0848d0c591f9618881bd0fca167a650c48d09aa112a64fc0a32556456a648c55726c131861b881bf03ae3182646c6cd03c211d2643c59f0f752eae5d584e299070b0c19448bb818a22ea63ac59b18e919d633a92a49903137c0684c7d830e066408d832898f700441e04c7586320952639c011077d31c639b822498df08040db4c4d8d263132635ce0d1bca0adc6c94b9f84d6032c0d480c7173d31a63098e0c98cb38046fe83f11bfd070e0de81c298c319bc16e4c5d9ed618ec16e4c579b3e37c47324c5588262f8a628c67305b905560aa8d2702b23562626c697037d0ef62ad83bc987b09ac065837304960c5c2648198987319b4619c1890959306e02180cc981b16640df4c05849a0b725e9cf6b17492f1631e81be976f06fc19482ef0c792eae18b8198973f0dcc2648914971b0d4c4fa40f3814e03ca320cb8d0c823b643218ed08c8319043238ed2836b07fc0da4b93806e14e49404b8d9d1e3a2c31f8e869717024c8e342938be20a4a5bec2030dd62de6459869c96e71584115415582b605546d84b6b9a8e40fc7434afda7223f021fcc0a507d2034428e8f8507f12ba605092ec87f3085c63f83f895c314f4928882694eb076c0e981b894cf2b8453a8a6695c30d241a38a788a1b14342ba4947928e3672567d267068e0d245174ab787e22ace80187b98f7210720a6c14d03312abe0ff8f1886f31e541f88378954f188c1684a779c260fc47084a7586a62f8252cc539239129260b4816709bd285e0b48a1582ce06624f7d2a304520b548a149e18096153c8d149df857a38824dac4df0199268645b8198933f04340828198838f05ec32c81c6930b015496749839af214d46bb49538a621a6a1f6c66d07d925362648f4484a3094401742db85b62bf458082e5172d252e1b392b105991bc61b8835706321bc41ca4949831212aa49ac93522d9251e15e8e5a928b1a1c3428eec92870bbc15245838bce160a1f6c59907d925061648300927b) (ReplayFast.packedGroup 6 0x1dc0c2899e84430fc420e87ad212d002600482851f8d087e6ec825f1c29000e41c8002813b0b54068400980560024865895724ba0f2412a80430afe15f4086809d24ae02947b783e7102a14a460388db1062446408cc3051c09027604e8255005615f42bf800900860f244ab81330ba203d410f82210532092408c42999b8638ec2918e488443097c6898e130a46384208cc255005615f42bf800900860f244ab81331e3e0b042f3809d053217a42f390cb12ae0f24021857d0ba24a3c3139119104204640ea85e90bce15fc2be8c61021a04140cc8393099222cc062836282330414086814f268603d436186cd0c0617e43008bb7033233bc2648dfd1c7237ac72180c50602046429d83630556366433b91891439087e10f8db2813b0954015857d0afe002402183c912ae04cc7298dd9194e179c2f4825f1c2a088412482dd053216640528393251e027214cd0cb0afe15f416e859f0d8622cc3398363018a06a40d986a9101a4462110cca705de135466f41338bd2179c142821322ca028c903915b0a4a318403b899f01c6247204ec99f00ef052c5e4400980120954059804f0266340c01585d101ea0d34865809d1ba636ec715859104be012c707824904420a641f783ab083a1efc3db870b100a01dc76e8941269238cc2d486811c5a06cc81791190062053c03840778a8e053c03b429984aa04cc059804f001203d42e8802b1a060d3404e8e2b1ba6097c70790cb049208841eb859107420a1414c81a905a638b4274841f0f6e20141f68edd07e616a44a08eda87e719dc3408367059238ca1f6cacb145a2bac5788aad0dc607bc83783fe85a7029425083e68493006444c4221a17200ac8658255021a17a42f380690afe15f4110839318c222cc1698363018e06a446d899f0296446204ec02b069a03d42e882551a0604cc00480b3009e14f4570882707de1e543cb87b70e92107c04e83ed0b22097c2d482490cee0a641f981a906c6063c7c343ed81ea0fb204ecd0301ea174429e8009104e1e543db841f15c204cc1f6825f049202741f9cd131c32012c79b81571b29092606587a70032037c2dc91a504e5027607a8255005615f42bf8d03026600242e885e70bd20fb429e88270f2e1d2478f85a90f2a1edc20f87931e463c745708069013a012c68d409d8db619dc6df8dc3013a0fd48bb84e90cb237140d9836306123184124862f0ec50fb629e8db31bb6012c79b81571b1d0e264318de8869b00ac00480690799087e6eb87b91ba9002612a8009021634ca004c2550166013c0998d030056174407a8009021634ac2c8825f1a6233fc8658d3d043e47943ca87b7083a0fbc14c85291edd0a66052857f0afa0fb4383421f8a7a06a48f287950f2e1edc3a4841f0b5213a433b8d3f0942134a004c53d04aa0a5c059804f026600ac2bf857d1e3e042c2f385e91a560b0412f8d310012087c45e8898843f0c240858d2b1a6e027485c837f0416318436185930b3e0c4c16e8d2d0bda135469d811907221e4c78e87650fe2092410f8298801309540858d2b0012032c45e8388801302cc02790b905a604342f381050afe15f41a6839311660d8c06381a903660024223434d8d86164c2cf81a90f76450c1e042d3821a007401380c509be0d8c23688b307250a5e0858d2884431b0c2cf8ca105b9054612a8cff005504ce681821304aa4594051828522b641fc68090b90612481c2cd85250b1608e401585670ba203d435b8c5f219605447158c991b7638941c9862f0b2605dc18b81870636060c7078de907e614242828edb0b4e14ec099822d05a6088420e87b51b2e1d94159829685a7107c3da8765052e0d041a68a6c844338ac27882211b2e3ec4159815713b618a44fa4297852e04645e484691c5108861a38ffb0f121e14412875b0c92313c5264133844204cc5648347145504ce1fa813284432b2c1a38a2c8267012c09984f304421d0c38480730d0e01da110c04b21fa08841699167189d0fce6dd804b20fe389471582130eb208b433d83f31a3e0d241a98a6a8cf718bc64c81330ace1f6c20f87b7100a16a433f867a8fb718bc64c8e2b0266159c278867b0b521f6c0ab8d968cf71a0c33d834906a61fd453788230c911f6e405870900e200d46cb4759959e19dc2d4880b0e121ef40398077083e1a1e0188aef07670ecc017415184aa4594142915b20fe42e4903859b0b1608e405985670ba203d429e8ae1104e1e543cb87b70e92107c2d486db072618bc2c98177062e060c522804b26323cdc11681f702a21a1c1a4835314de11fc3ed4151826609947098c931c321d641fa8151039929166df8db907ea19ec1a483530ec6291262fc28520fe174407a8c5f1c4636ec3dc8e2498bf4d0c142907f0ba203d429e8ae126323cdc0a78c5f045a0c146324c5f9b7a0fc46df46b7850a41fc85c92070b36162c8ad9165047204cc2e880f51a6634a462f8d370a7a0e4c31787b91a6a164c18b81831a620e443ca87970f6e1d2420e841f0b520fcc36d867b06920d4c35b933514891ee68fc83f10f71164e086859286f30de47d04d0384aa03d40858d391a06389a67fc10b07991c1e08683930b27267c008846c80570954926802a858334d469c8d2b1a52342469b402b850a3f1c12a80f5005638c46e4810b1a86012c2c985570b0a14cc38382c10609)) (q (ReplayFast.packedGroup 6 0x63e56c8dfb1b9e37e457088270b2206a463287950f2e0d8c16987b70e92063c703841f124616a2030c0f502d60f3c0268ad91bf638245708b93104e31946e3879300c208a43cf918e82d7395c70080df1c4d027604e825f1a55027608680f5013a010c6958d2f1a7234c4160816b133e06a492b83a7844234da160c7a700322294172888a82d70764638883100e60294264409d879e341a023c1a906260d8a001c10d020a03d410980a3240e456c28e816b000638fc69a8535008e2eac16a8e11159e08c44f78dbc808f4a8c14c8dbd00621a1a001d15b20fe028c109810d020a011c026809d0006010c14c82d51901000e83f80f50006040e0a78304813b456c0518213021a041408183cf00860a6404e4103a40e14748ad823901c227bc9a9404781ea350469b8d3900e615341f88103083a011c78d87b485331324182416ba40e147405182390426089c6e380e1079e010c04a8dfd240e14741138dc720fe03d40398e011bfe164c70440e195a62aa45628ad705322b6a04ac16b106100ae37586c10d72002414285d101ea00ac5469055012a0b042d38e6b125a4dc443e8d791bc2097401982211c3e39346418201074e044435b9281268a038411446b78a6614dc73782c9242e496a2d3ce4120fe03d47358e591a862adc72642c1812a00ac82a8a8d00120a1435c86c10dd61744160892d26e221f48c08c8304020e9c08885a7130635dc2a6887d20aa1b0400482850ba203d467b867f029e4ddc03c45a781ea09842d38c89197608a46eb80e18a3a0382160d0550d8203d41608d6d1c7e34d429a80330d0e19fc6de46878462278233fc305040a31c2160c6c1058119ee271852300661662291ce571976392a271cd37197634e2160d07f20aa03d41828301029e081463882c126b60ffc65d87b91ac10ffe9b18d36858303d416089831ac234846bb855100f10b06155907f151a03d416084e305923bcc1ff8cbb1a6e36fc725853513c102560158009050a1744291809519f518061639216812b03d4705907f1cb239047268e6b1af2350c01982330129148e0158009050a174407a8523125a21f44478ce90b4e260c6bb854d00f2056c44945a784c200cc6ef85998a6a4a02291ca8d01ea41fc2918ad91fe620c22c9c7fd0129138e1888cb109c5148e7008d67069b0d346fe43f5a04a35e412ec25d1bc100ae1fa802b050a1b0428283f5005601041bc84f38dd61ae42799025177a443453345058082041c087846d860a084c03d81670332138c055891c87eb0fd414283f31c820fd4087802b050a1aec36086ef0ba211b4291850507d9148e07a808700fa20c411282728a0b080c02080f51cc6148c52e80ab15b21412291d29d256d11b61fa82850ba20fb4083810f0d8203d45d581d908da021c418850598e209ca236cad91c150fd6083810f0d820a142e883f50a4641fc282846d1ada098c708446d88da2eaa291c5d1050a00ac1fa804123020de4279c107021e1b0427982470332059c04645058ba20a1437583f5020e043c36080f5094214149b38203060a1cf45338d688a0b174414286c10056043c08383f5008211b40cc8bab06f213ce3758a6519ee139603d88a109b3247c1b144a184c20b042368bab26e232ec6eb446d82ce0c121ffc3811cae39146ce8def1cb614d42a6858f013200e42f8811510c60b7c184917d1b810fd61f983dd04aa37f21f9d07f07db095444743dd81ea09547008d67069b32ec6ff42c184c6385465d8e128057002414286eb0ba200ac02842739d663aac3dc8e7280a3136407a91cf1c6239ac6bc8e591982390401d925f0a9a1e743ca87130c2a1edc2b9841d07e2393483f8de104ba025c70f80bd03260d9c1f68e0b05920b0c6d18e6f1bea067402840df84662e4a015c009050a497437586ef00560f3c5b88bd517fa300c5688bf701be16e41608349047209cc10b93768057174400482850dd61bbc07a802b02a3473c4968e371ada388c83f803b24be38d43c9879d0f2a1e5c2c780991e461c4c3db8749270e02f420f85a9091212cc0c984d31c7900ae00485d1050a1bac3778151069a00ac004828520fe041c3758d7723021ccc6b1820d0b220f746b383f305920a4e1498d7a87e70d7c1b3830702ce1392149c381058635741498d6487bb00ac004828520fe35dc2a68733239e17441f68c5b0ae500ae2e88009050a1bac377815104c241fc07a91cf1ba600ec92f802b0f2a1edc1ee841e87db191c44943dd8dd60a141608379810e33da1a6c297063b03d418e8d6b1ade1ff41bc431d81ea0c7465d8e24863b098407a803b00563e843ca87b7083e0b040438831060a0c72160cb7117aa300c14ccc4f1f020dea14bcd771c961eac71741519cae054483f937084ab2b64043883082a314d407a80779ae2389c722803b0732163c04c87930f3a1e5c79187130e920f7405e85a90912064c25b84d31ca901ce07a8d391a6a34dc3dc8296805749447d04009805601dc1e38009050a158c07a90cb12ae38c46a18dc90096398c0399119029e33e2039c02b00ee0f1c0048255050a158c07a89571c6204346a18dc9009601cc9bc9139060901ce6a1803700e501de1428fc7001209546e48e411986396492e802b0afe15f42e880f50f7239340528151008620547b783e704920e4c292807680e744dc039407781a2) (q (ReplayFast.packedGroup 6 0x81410485c1000608e42b1830500a500ae0288009050a000c2e880f51572021c1e290cb19ee473c83f8821060a38240158dff1bf6359c33b858f24162b32028c05104ea002414280030bd61bbc0288a8d0ac6371c7e4883100c346cc70240539b8e2084555405180a20de402880090bd60fb427980810609014600180090bd61bbc37586c1050a174407a907f0032021c1e28255060a00ae8e78e011c0a359c6ff8dfb007600c492f84e90f261e5c38780991c0e3c8c05e93870326231200cc00300b6041c087828520fe42e493583bb0a3a095c0558f192539000e0158e410012006401580030bd60a1497e85bd24ba174407a8f6f1bc239641108e4c8057002400185eb050a006497e810d0da200ac028928d00261cdc6ea825f251e3842028c009003200ac71f8535021634d42e880f51b7a1a1c01a8d9880571744004828524ba000c2f585bd0032042c2ae80f5005614d47b7807300a21a1c01a8d9d156e366a028cdc1156e36fa015d2fd1cae03d46ef82211ede392a00cc02b1c82002400c802b000617ac14285d101ea15741c0934500a639ac028887d009a35e46e48de100664e1434387030a6e152473784411cba045c6d14051a0fe014472c40539cd6350c5c98e308057006400480030bd60a142e880f500a624b4988801d251a38fc6b685351a6a00ac6de405380120a1400185eb0aba17440048285003203d4029907f10fa339c6448ef30b31014e0298d611ae21ee46b740538cf6148c271935b156e0ffa015c0330d0d006600c8e41003235e40048285000617ac5258019005609748128e6b07021b146e48de10416014c04b83ed06020aac0b282c905861adc7378da31bea17c401c81150df60b7c3b3823f222901466e487b91c9900ae0048285000617ac00c907f00a2002414280030bd61b44282802a80a3292c2e880f504aa09ca015c00900320a1400185eb0ba200ac0284031a5e2497a015c165060200c200cc009020e000c2f586d1021e0064015892d050a38dc02085d108da35b483f80f504aa0d32015c009050a000c2f580190ba2432c496907f01ea054401581650601006686580610702002414280030bd6041c08785bd24ba174407a801900ee46041f6830105560b241618ce70a9a02546b18d7b1aca17c48bf881b22e6224a04ad1810702292c3688261094236cc6e68d8f0416014c08a8039262e0f9404987e30de6064c38680bc80ef0104083810f0da241fc23683dc803317440048285000617ac0308a4b239e006404a830100ee41fc8c0937d05920b0c04e820d04c21644149409d9ac636cc6f18d8f1b9a00ec1058053016d01de07a831d00ed0256142803080c3002414280030bd617440b2830107e60f72018c3f30057095467640199cae35dc14b826120fe377a001d25d00120a142e886d50d821bac377802b0216000c72080191a8600c404e8e6b1cb237841e9854d00860e0408680b3012a4d141fc841d1c9a267c1f880610ade302a04ec0b31cd6382c11983d3012b2b1456b8adb03fa0d24820403181ea0f3c018838101ea473c735854d1c6237845c99345083a267c030c0610582387a030c2d901660cac0d4804704d2368c1b383631bea1d5c15582c906121e2c737886306ee08f45b640319cd6382c06f8e308033043408282130146481c8ad851d003200c40218299133e061c017822701c500c68ad8239079e03849a2841d17560b545338e1e8033481c28e80a30472084c113934501c20f3c02180951c15000e004802b02161bbc37586c10d72497414285d10032000c07a8d350062010c6ea8e3f04be14d4708809d1b3200d43438dbd083a4a3c4cf40319a6a0f3c8e78a651baa388c12f88271c221e4c3b280310b4e36644cf81a9008e0d9c1b18deb05560b241848115222a390a018cad91bf900662e88009050a497435c86c10dd61bbc015810b000603d41c080610062164c29483a71e3e063c0b58e4b1b3614d42a68035250200642d3899f0352011c1b383631bda0aac164830910c6393a0c7c0f51cae367429a8035250200642d3899f0352011c1b3836305560b24184818e874f34e41d38d2a8a53010c9478f6f133e14a42d34593801a0b4c352816b043d0b4e695825f1a61063e1c08e570a6a153478f8d9d1cb6218c6f740318ba20024142925d0d721bac377802b02161b040018061031e0f3c07a91cf0b2605ac16986a5014a00c4160804d1c1e040c41c438995fe377a018ca6501ea267c193841d05322ef46dc80310d0e3872169c0f50ba2002414286c10dd61bbc015810b24ba1ae40018061079e063c8e7859302d629941c085a7133e06a402387e306ce0d8c15582c90612061c33f854d0e0e0b4c7b7858b0e12496471983891b2d1c263c9879f22b2114486e47079e3e393c6f688631b3519fe6ef8e2f1c9639b42c882d31a16399a2d3c1d91906031406382988b270e0407a8e571bb2087c713854d172616449a98d9d083a267c0d4804706ce0d8c6f782ab05920c244318e5a883b076433f418f870203d469c8d33239e34ac6a0859104be08842a68d311a6e348c01e8fa10f261e543cb917f0c2a1d242b985a90c1e351416491931edd018604e806082d708841f88ab31bbd02761e98043021a2b645688dc707f231945fb4061800602741e780f5239e05ac030899f031e0b0653381831779) (ReplayFast.packedGroup 6 0x8641ff450596120d0c51f44f3914e2cc2278d2d916c913961998b1e89c728f41a58b5e89b31b8c36e8b688943158c42f446d93ae0d2c4d143f996820d2c51c42d5868a0d0c5214223a1b217aa029c9cf016e271a006c00d0006088c1fc805321962a7c70c8aa3040a11e489c8a9c8447003400189b31546088c16a400d8006119400680531bf10fb6698822d1b710f3e6fc8e1d046634c2099cdf91b7208bc70e400d826600342508053040a000c8658e192272249a099c00d02660b560298e188267000c86583ec801b0a142368fc7001902563718376801b014c2508c95012a11b470c8003060a0f3492e857d0afe179c16c805311ba0c0413a8043001a04cc16a90ef07771b0c64342d580a6003402180b3219615f42bf85e90bce000c46e82851f620c748a191a707760b3c33184430c5230e416a91cd079d0eee17784e105ba2f240eb409588da12840298c950bce17a42bf857d12ae0c14102800311ba328489c831d02da0b745e48143012a0eec0f4885121b911b62508053050a11b225ac04315d112869b3814c830f061c456446d87a6158c32e42e580062a62111c00308fe432c54f407991060d9a029c07905ca014c11180030ace11b40b889b288db000c5518a950dc60bf41bb8789104a000c5518a9505fa432c54f847f0e7e2a4a111c003152e0a14833806900062a8c54a86e32196021c1e38a9f13660bf423f907d1ce2088c74e44658dee2cbc1708b1480a7014c0a644558c662d121f9c53d100e16aa029c28507e601e4001817100a5107676e8d4887e7000c14283f285ff0bfc59782f913a90bfe17d82ff13910ffe57c85d716a90f8e45b84d885cb0ffc8658079050a000c1f182e516fe371c54b42e587a60e842b18dc7153e2a545518a93220a18d43c487cb05ca26cc1028f7d1f922a7409b847908c90b96172847f1c090f8e0018b330082042c865800311ba021c1e282551c0a27441f1862707361c421f1d0cb000623744e8839b07c621b400190cb00e611d423781d90842110421e8c6f201e2cbc5b48a4116c2316431c43ff87f20f540a643f980060a140a683f3810e2a64029caf5164e2d34588805313990fb65b38b3e87770f7c85c43898ee6175a174d31b05d1078e63f81e285d341b4388407980f20c0206fcb49206e2c9a03cc00301be0e2418283bb05b20b241ab8b330ace081486586eb000623741428087116607540b6913907261a6c546862f096202cc03c83cf25062cac5878b2f152a2bcc37082e8879f0f3c81b919880f32cb451f8b6300f22c7a1e7c4f1079e0f7623c8b44879f2cbc5208a3516410eee45380de874f22cc599438981be0d6c18382010006237418e810b114213440db43798a3a149431e81d6869b0814083808109ca285219dc6590a410c7e0d4899e863b3e3c4618a8c85bf2d045928a3925922ce206fc0df029b000c59940df829a4d9c06f830485ab2bdc5a985b905bd037e00188dd050a037c2f385e90afe15f41808275063a010c9478c9f06c60b54641431d840a09d4461816c81bf081400188dd050a02f45f883d31ece077c54680df0b4d0b7e5b28b2d15ee2a7c5ad8b13163e1b7410c90ec85a72f243368392829b0b4c2be857f0bd2179c9b3800311ba0a141e68305040a44e40ea814d02da041406f88c30b4e0d8c16ac6c318c10b4e9b383d4858327345938b45169a07d43e442978a5e248c53c84b518290a4e56d8ad70972289a139c209022109a60c484a884bb0cec5284253865e0d1c530424997fa2f5460192cd14e508fe56d8349158908f618f811f055108861978347149d082e0c4891a831f080c03d80810ed905ae29c91f70ae5054609e888c829b41547bf8f9318f50526123814c816f08642eb40798dc628d203bc0411939018e0a48caa805702c445b818b06c500662e18a4a80133bf435f40038056002400c810d02160a14001856300c6080c03b804301c601e49a28e1f159e031446d407980c600ac0a780090032042c14280030ac6174407a80b71a260b4c1c4853500f1038e37585eb0d8a15da03bc063040600ac0a7800900320434082810b050a000c2b185d101ea473c03b80c5018e132416a915b02a2038a03cc23100f101de00491cf00c600ac0a7801902160a1400185630ba203d403b816b268a2b3c6a78ed700f239d20b5c009239e018c015814f0032042c14280030ac6174407a80b702a3344c16981510eee19720a8c38900f3153c03c40778012473c031802b029e02f400c810b00e60a1400185630ba203d40f4920700ee038e9a28e6b1b92153c03c8d4280ef344c169804b00ed0386085817081bf028c9038bab219a147404a406380560064086810b00c605b203bc8391b2e00d46dd86871c5d018e06f80b70056002400c810b0006018c86c85eb0d721bac03b817081bf00ac00c810d021644e205ec6c10da217aa05bc02b00320434082810b050a000c0519207219a147404ec16d012b018c0a383c080570c1401540778492169a015c0771062002400c810b050a000c2b185d101ea34bc70485351b6e1a1c01a8d92803300ac679802b00320fb40048003010e2ae42f5808109e600661028455050a41fc85c8003010e00641b8825280570c1401580779062382a039c6bb2371014e10c86a680a30474225402b805633ec0158009050a01442de92e10222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x381436788d111d20a1c506923f13da195c64d8a0691d338143678a1080c30bdc03048d984f64c42347cce910f904d67fd8787103a0d2409a84e90d1d235e072828691a3231436789f691932634037847f1315231e7d3846f08e2158495148c585ee3812461c2851bf10a9e08d82a6917b47d457246c18d822c2a428c8b1080d1096212844a867f21445e0833f17e9229e37191e685130dcc143c289050d229655f840a9133300c5ea834b14e512ce5f08bdb09662f62414ce63113235ca411c00310451dbe5bb89768e5b4c7c686876f0e591d1e66585710e8e20a4654474389ce1d0a2aec55d0f0922661318e18912f39646b882631c2922366688dee87eb46041fa488b8a3a3f442e348839852308423e8a06836306c41474863850a2e14529834b17310a2600182888b17162c16e46658236199215ac2b511a121465318a6e90934644205483996364caa413c0030363418c14341ad836206b40cc4823807e175c066480d842a22da2dfc1af0352066208fc02f0237046c08f45658b7e1592403ca97167e15c459e47fd8896113c6a9849923b51fb65cb8ab50ae22e3a3f3ca0f186211f462245958b2a30323bbc777131e265c2098c268fbf10cc22547db92aa283c20b8a0c8f932cdc4e5847d167d1efe2388475087a1aec81347a78f4e41fa3dcc43d08e11ed664682e48f5b3b346c5819b1b5d1eae7c8844a8e871d0c50c47a7a21216c23bbc995184a105461f47738d8a0594641476d9b5a36240cd8eca8ed72d344e6847d16891d9e99d8bfc8ec7147c47647599c021d5e2748e068e8710443ef47419162103239ecae512ce105c571473395a230042b88bfe8e1f2a0c53d841115011c365418beb187e4b346234709950615c454246d18dc61b42383cae7137611f456f46fb98922fb41a58a848def25544cc847d13211b9622582cf024623c421d447b8a6a11ea0afc4dd02bd1b6e1a388d68da30bf447446c984061db2360c9f9160908861108a30850b335414246bf8abe3c5a110c34104411ade0628b9e8d4f00f43f646a584062322337c4c721f518262928608864719bc19146a18bfe4872303c373122908f6303823c83c7085c0f1415d83e6057234dc4b7118d04d61a481348bc316d42f0467f8dbe406a33dc347112d03760fd80dc885711f4215466383fa3442326c1ff253518e611887408c4f189c2098c2908fe281a313c95508fe2662305c98118aa2fa22f9d20915c5176e5a48971164e2d0c209832c8baf00547cf4389800622241c445bd859a45b422545b9a2be2fb22d5c0a70bb5169e4a38e008b330054372459397de12e4534457792221b6c5fa449d89a61274225455d986e440c5e54549895e10f449b41c983922842297cae321322b1a08fc11f033114a61498ad7206e2b12191c29d0645148e3d58ea88a0b289c56d834b158913ce25c8c02866313cc560834b06622b0a279ca2f14462892278d2ef0e21138e36e9080894319b4305449b8a4a166c5e481be88db052c23943898e2232d21a8c1f713d90d16223811d21b90c765e6844e85ff126c22542eda5b627549658b2e85cb31740df42d596321daa142c2d506a22cc2114d2a3040a1cdc48a822884eb13c459641f1815a0f9a0c7c57f05b905363418d5680a70314063802e805b11b44e4400385ca432c001400d83de0df2001c003050a014c016814d001a2cbc58082f515e62c3c180821910fe0894738400d805a000c0a68b2d00a60034195827516620bfc2b38b2f0dc223740c78a3705da07c4424936885ff000c01684f304eb000c0168b2d165e1b840a68053001a0cac46e818f04ea28dc2b381f11eda0bb63f3882505d909d6001802d029a09d459242ed965e119493d8b0e829b000c0168b2d00a608145978479164a44ec595402d801a000c46e802d0bd2053417f831d074e0bb419586a1096247b4268850485ff000c599831d001a0cac016800311ba0bfa18ec14d005a159c006800309b20d14278852103fa0bec1be864d23da1e2434288250be62c5a0a6c02d00a60034195800311ba053481d8927028e32442c2854107120c7466c866b135905360168053040a0034195800311ba05344938147192216140b685430a82041c22582cf086245b48b788ad07f3062c78c414d805a0034195800311ba053417fc8b30c5233620a6c053010e000c46e800d0656063c10284f10a4211e489c84e2805b00b40a6427580a60a1404384a107a500b60168053050a021c1e985631b8e229c180402d801a000c13a834509e20fe400184d9001a148417d81fd06fa1e143ad8789104a47b4258805311ba0a1404383d51f620f4c46c802d07363c9c1d688be85db0bb417d8b9684eb003400182ff09e209d41fc452194820d2c5b4427580a60814006832b00060a1404383d507a6158c9ad8dc709d2297c13a804301a221440518a3b23520ffe19886c885ff014c006832b0006237417f8927028e0e2639e8f8e85ff0bfc029434580a60034195800311ba063e0c788c91f1d063e102810b031d0c765a0834516050bfe043800311ba0c72029c14d2196014c0018b2680a7014c17f402d87fe00b457d8b57016e2c5a016c34b0d0a00b451942ff80060bfc08c405380060bfc14289d118ce014c5b18af713a62c4c5a982190712448a029cffb0f0a1d6c1ff847f00a6270a1ffcaf9162a) (ReplayFast.packedGroup 6 0xa3c82390c1217e039435e81551e0a0a0a0aac17302e2184414786b90aae16042a0828701ca011c10489af1c0a1d8c65c82892466055406381ab1dfe0044332415582e626bc16882ad02aa2dac14286c084e7000c3778f79019d08b65078955082a281a0b9c047106608b40b992e704e60a3a116c833008e0a1c11688c50bf108b60238287106608b42fcc3cf051d08b64188047045a1bbc7bc800310660f467dd8d66845b011c68a883307a215fc02386ef0bce0a1c13580cb0afa3de4116836318c20d9c12682dd0bf20702419c171045a184445e8047050e231414790c1256620cc70548bd808e0a1c45e88ed918a0a3a45ec047050e411c08290bf07aa0f4c35e81b30086034405190e28c23011c3088587062b000c18a4611808e0a1c3088003208e041486090bf0d7a4abc0d983630de20f342ab85810a8207048714611808e0c569438314845b05c411643cf81ca09ca116c22d008e082427e84cd008e08b48608611000620c445e83cf14ce20cc74643cf879e0f4a45ecacf117a3a32308c04720a21842474c11b054918461168047050e039410480030b0e044482386bd0de20f34308855705ee16042a082d08de3010c37880d10d9f028c4764611808e08b40018587208e1bb41e685570b0238142a0800305a2382c3678df919aa1842116c047045a132e7af828e845b08b402384cb062908b61168047051e232614388c58dde418a18ad0c7051d08b64628047045a2b3c144828f0dde179c65284fb0556110c21f80cf0629231606782d110b30bdc468422d819e08b218ac831062908b611686c707e920e641c8508902f051c9b0822a808f05c4023422d845a2342127c24f050519fe5a19289102e19fa3a1d109050d011e3a18047135e381241bd03d164d1d0e02391e28de3150c7f345478b9a151a347c6c71125156e6708e048a8f03c41414047808e4bda0ebd09505b90186225844f08d22eea023c1d700c2151c6e380470d8e1072023c04703ae01844f885471b8e0f540018c1b003a0f4c86c8afc80c3075c030855b0d8e10748d9455b83ae156a20ec68f111d0f46418888e80c3011c0eb83d1083a0184463453388820b42030c061008e000c22082d1059a45b41aa80ce883b010c00180611b8e4d641cd8c1b019e49d404f841d05a20b341aa92870e85107600188890c461c44141828687a3018429988c7008e000c1e8841d05a10f460eb8fa7087e0f4441886cf1c0e380427489fe8a67075c6e383d526b10c669998bfc862b1bc47468e8516d6369c29e900a83af075c88c42ed88160a1a0ebc0470bce075c2a0800305da4d647f6858519fa4d7c2ab81df081a4e0a176c83103ae018431482ed118e10fc21686cf141a071470342ed808e000c17683150d9e216218acd2f26be189c506806f1329075e4188319008e179c2f48289000601840eb85331a5e20dc0df924d05a20b3418a85bc906f27c444487bb0a8627c49ac806111920b44225844f0b7a108421681b306ae27f44d48a0511ca27aa299c1d7008e179c2f4828900062224477806083af0c6402385e900060184292853303ae46c49684533a68e149428a851d0006018436185330712028c60d83cd19a64462299c003014a306c1688003083b4a1c2274319808e3804468888f0bce17a414480030ba2018447488f126b210740df831918ea43e441b8abf081600748df88c4883b27c49ac888f11121eec29985430d8e10746b38d2f1b6e2324025890291e3179c2f4828900062224477c57f0afa0b7417782cc91d3011c7008003268e44641768627132a359c07c8d2e918b359c9af93791a5e37fc6fe80f919751d0e8b68448808f20c402346c784ee33aa2adcdc723650fb60df855b0c7908b69bc83ed04c634841168d608c2f09e40cc4509850e0a3c072828289af35ec4778de28517442414540478a1246cc36780470c2e1d0c36383cf07a2135c70443cf9b8e0f3c705841b04be373a3acc5390a7a3b1230bc7430a8214248d985871fce16042ab83cd0886185a3a1c04705a20182378cd7d1d06098c74c44d7940215c45014047808e1b3c284806109ae1b1c70583d5140216943148a048d8f110c3ac44d7808e1b3c4748047236614246e390c313e2231c21e8758808f018426b8047197248cc37881c0808f135c47880470a824be44764047a36623c42c386c709ae14241448061059a0a1c14788ed0b9a05941e6935f008e1d0c462844a91e3161c3638fa7079923b6143828f020a0a0a363c4d70d9e14248d985430b0e4be47f386c726be4e4435544d78d9e46cc03082ab111e192c9bc8d671a5e364c6db804b11da107429e84d70d3d23b68d981a50d9e14242a18cb90ec6255c7ff935f0e821aaa474c3d5201e280a468ccf11c152316235899e8de3150437885808eaf046c15446c7873a3d5430b461d8146034230bc75726bd14263638a0c85eb1874284861682ab05546d4415b82b605646924061918a0bdc17a86c700c223445068e0111d2104c50382ed247d23a6001895490b3000c2a3894f137e0bb44de84131c010bd63638a1085db000c44490bd0b820eac2068063079a03ac1ce802e855b27144ea82ed201231a44eb406185ea277403088591c0a0bd41568b9685eb018447488ed10b20bd450f48ed91d2381450c86c7143623441438e0119361aaa474c2f700c2)) (q (ReplayFast.packedGroup 6 0xf34202801121b226a205ec305089e03cc26381ff1306064c225842109624b9c0a782ab05b222241ea80bd050e14a40b3807f010a262c2e19063131e21244bd91110daa00bc19581ad0862248413c89970b720ddc3c6878304a24dc40f388a30ca230dc621823b179509465a38b4f163a08ee0be8ff481e70c14225844f25ce222407982c3047615fc1288a89085a13c426988b305120a1c1c98469079a14a44c84251860a113c22580f3047615fc2be92e711120b4c03f808504a21bac14383730b8631346508bc884a31f7c4a7911706c6094416e42d3860a113c22580f3047615fc2be92e7111207541e682d30dd622cc2f383ec85a722243ef82d309a508ee973807307aa02f4143816902ce02142e18c4d08c903ce182844b089e4b9c44489a30afa15fc079842d09a61bac29840f3860a113c22589a325ce222411d816902ce01fc04282cf0fba18248b7898d0dca1194079423b860a112c22781d5079a0b3c52d855f04760e4a4d1d2e717e20f5405e828719b2268a4d6c02f01d20a1a4d4c5e9032d269e5a78a3b164e23945a345cb8b9622fa4d2c98123da26524c8c07f010a26424d1c16902ce0214232c49d222e119245ad099164d097e9a288b504be19724bdd0a903fe25ea236c025086211b229cc53907210a8652d82a089c70d24271494386924212150c2a11285265e715869f1b3d2646017898f804a16ac489498d889613143048a5b08750fb626a83ec929f1f8c26948d982d202cc027898a8f6b004c00f87ac8c0b0b9430287b4918701fc46d48a3932a11e44c847e58972266a3d2c1f9225603ea32ac655132912864b2896b172d10ce269843309411a6e3d283cc807700ec92f4651882611e4610422f845e395a119ce011a7208cc72b463b875a1d022cbc2e50ca10bc6178894e866b0cd458c43b18c760ec216fc4c705bd093e36e8f0281d303a412742818b2e0a0226ec8890006228a189c3130fc900ae00e802a80db137403643bb8d960eea2a4c66d0a91126e2cb849a838f12dc0e342e383de1a6a0a8c2e302a11eb61d7891c869f07640ef88c2868323640df433586820cd41a78bc2834306843d647dd8896296c8b7916d01d61f74017425384a64ce24acc4c508752126424854684bb25644c0422184422e0412e8b0085030a04970498b82ce02144da498389a2113a4bdc07f0d910aee4bd82bb13be365215dc2bb057236924bdcdf91c1a0afc6c94979810a25de03f802e85cb1aec172403b807643524b5ce011cb60aec70a49699ffa0bd24b2cee31d62190c3238eea91fb23f41ea495d83f625724adcec31d7a18fc76045cf8b9e11ba4a7d31d18850ec61d8846e928f40545344937882a30a22e4cb9508f22e421dfcf25081217241df452780b2149a458c0eb11623c92491c471087a2462238c46f08e21aec95a45199b3a00e46b841a18342146244ac1a51129248665e8e330a6e38ba079c8890b5603cc49046058c0a11ba48ec0eb08190a861b882a08abf157c857491b97fa2ffc6008bd515a2195c5fb47bb8f7643ba0d0c19f0342357a48ad2a7187d019e033802e919f233c70e48c7918e18f2467ce190c7e3882159c2b31b391fe60de84468b6f16dc3fc40eb81d6233a481cef717fd23c623c8ade91df046c270434397aa0d0c53948ed8c6a2e8a46ecf890505230e058814a917b35a407c8e149173061425448a7854a050c0b6484b807635c2172c6c30d961b341724833a2123e9c2a347b99c3636540ce8d688de3385472d82bf1b3914a680285059f4e0f2a257c66d095d094e1298bdd14d10556025854f02a90d4e282852884eb0d4c13a46db932a02ec54046c1976a2ecc209897a86a71b045f9835314d91b061a4834715151a7637588268a6314c434e40678992019a283d2950a0d029e053884a83af0a540eb45f98d8217e44d346c1868e2e3211fc23f152d18960fc89788c3f28444ec89ed13561b8c06b86da8c232d945f9832f17a117e61a489b08bc728a405d896689e3000c44484f08b1725944b4895b12d50bae05d89a514aa269c1758a6e8aeb0f84017446b83a606da232c0ed03310fce5a48b43082625c219fcbbf24e50b7e21a924a85830e642f18a58855b096c5e9429d9a2e382a0c6c53d24163e820b9cbed17d211fc4f641559f9615d2072c61f0c4a0b72030c44b08d6018202fc05f03190346531833e808f05cc0688a9702e203940aa855b1b8e011c14e80d102e61f24463843d217d0a7614380e511da011a068c17302aa039402388c9050e0a3c1e983cf218242fc823804308861af47d385091b8e028c54a8aa3154a03440d982d116450a1637781b084131194550415582aa0a14147828702e6011c1049091079e42fc05984bf099a0b7a142c0e507a9055602388c901cb03940b98b3281cb011c07282870a86055414792f9079e41443784155808e03940b988dd07861bbc2f3857d0a06431c7bc81d102aa0a1468a854306ce0d8c1668c61053a1ee431e428582aa011c377817311ba2de40728047218e055416880030dde3de428181d102e605c41e18567135e10f44618471138a2e5c5488b0112da229c5834155808e039422190c681cb05cc46e8047079a05c414383a10aae26bc07283cf051e17442bf850303a225c44e68a9900de35246a582c107e622e42c540e5808e0f342ab828704e6) (ReplayFast.packedGroup 6 0x12fc0d2418b85120c0467981dd0316080c314862b0c4633cc0b38107050e22bc43a84d302ce041c4578205033202ac0018447068a0474114418b840602040b380ab040a0b3c225860914b60aa40c5916f10ee04d478c42299ea208a445641dd99e6059c05583010592113c22581dd09a60d8c1b882b283bb02ac164844f02ca1a5c34981dd0512059c05582050006041c143850900a206645ac8ce2834b10840d2833a86432b9c67288f115c50886001858683c314fc37a41c18c520b3c4c6844e832f182445340e1a05a0d12068cc830ee61a5c2628196815702ac0708205015607040b8808722d6020403d86c901a2239c0b784cd028645a428985170a3625340f0835525a10786102816f03c2077c043807b00060c8a0e0c32102160c8404382210156034416691690a2e144c001916b040a05bc7e8814305520704143850910661af4823876726e225945a642218642041c04391690a36145c8b5808101560344102828914ba009419890911e520d9c35c82bb02de2e5c0ec8641054a0882198c0ab040a0c8403d8081010e45a428d8a5d0a2e144c001916b01a20c8e012816f03b2051c63982a506620efc3d3832315da315a198c331110a169c6d091250c8e403a198ce53224a0c968de8e0486471fb42178b02864302ac02342698a420d241a38a8e815709a40858269010201ec0b380ab06422034198432184d2020410280ab00f6021c0b391690a36228446a843d024a21dc186c289033109a60558269056b08140b686a50d6e0a1a14bc2890b7d0a4e1f2830c84d3226c055402b89924a8c325851d07ca00aa12fc5370a6a39ba128c289190108f689a8abf04b219c4253420b86460b720eac8d70221030e29d80c2815702ac14b804303aa150c12841d58416034410280ab02da0a5c101804311b6028c1348145227208f410282030086236c051816d20d207541cf85130a2e4a8c47482b51606097c55a4269840a080c02188db014605b47d89139059e0514134823d1e7109a60a180030a26145c95182a904d20c9a110c2b5064a0882105c30104160814055816d1f620a4c14b877300063ce428992a30a110a5e0558cf2852708141098cf30086028c46d420b81560e6c1ce820b04a308140b6800318c63f9c97c8a8d0d9e236a105c20502da051489c820b047b000c1e98fa71071082e1ce820520d2084c46d80a3022102ae055808702ce034418082cf22d2145c040807b040a041c14382890c0e08f433240ab810e02ac21e808100f6059c10282511f664b7c35d86c30d9a0ef492191690a2a146c10586d284a30c0404380ab04a21a5c0b2869322d2144c28b8289178909461908fdf069902ae040816701a2081422483010156080c128843110ee22b4167916f07f245b2128c0d108920b3c0c5d16f04a102ae043830101a2112421082d9040a02ac21684311ea24e040c58165112a0a240408877115a081400182291e31062e0d28087052e32dc0c541a5834a21cc448889d11ca22a20c5c08110ee01ec10283e31e3102ae180800301a211240b393810526059414480ab0426084428440ab8316020403d8205020e0a1c08e8199115a10ec055851f0456244a149c08705260dcc63f8cb326ca32dc62c890917f90a4e043816707120d340d282928713021c72f8845010201ec19dc3e30663181c14342b388ba062a128c21503163e42114c0ab0a11062e1028435108222b2068c54501a2133c0b841879bde0acc70a41358316061a068c0d10a8a45a4068820520d2450408840d1888608140438fb102da050c0a280d1270204d4827889f00a504d62219381127a034410280871f620e7422081351e4e44d425482510592080c46d80a5015e08a2128c5450c5908a65388b48826b110c9c0893d01a2000c486830105923e5c13a8ed481a30814043816d028a050c7d882d908861834198893d01a2413c02981a5110e137444881351151034649e82510886110419d913509ce021c7d881d518b208a416480d11c350cee49e825109ce243416c860d17da30ec62486fb067508a60438003200e40241148a5f15cd0cc612884e7010e3ec4221893d06020b2493f8c591cbd09a6362850884a3139c102808702da05147d89139073a0b6422184410c1a000c49e833104a20b2493f820311b624541018479071209a405280af07c20fd45a88b2b0cae2a721c4c47909ce24345f28c3514fa30b41a5833a84a315142208443010e0e7449e833108f2139c7d8820522720754001862d200e14b479388db04a22434804822914be2b7a198c4e71f620b64001833106020b2493f870c8663139c1028fb102da050c350814505b218340018301059249fc10188db1cbe24342c98c9704d207f405283e10c4220a47db833111690946062904e817b02f4180409d813a0f3211dc8b317e103ce2e48b96817b2224182844f089603cc0ff84c7017a15f42bf823b0a5201fc04288d9222245b41288a890b2e13c44d64251860a03cc0ff844f098e02f411d888900fe021445b816704a20a1c169c3730c2d0946182844b01e607fc22784c7017a08ec46c9111010a0f1c294857f0afa4b9c16c828706e6170c4c7885712260f9c21b83890ca60944496889326e216e40f383690dc6228c3288c2f186e30945e5817d00d909465a48b4d168a11e42ed423b83fe112c8348fb103aa))) (q (q (ReplayFast.packedGroup 6 0x25da10dcb87161a0cbc5c142118cee0b5419e834917010526015803f24e9047e13c8286820f101c140840881630a2426a4083808e01de15a807680fb068451d40778676382c015811f00ee02c40a4833b0216043c083807d010605cc6f28d671c0203d46fe821b1b6e38242ec853508f60844702421b9b6e03d47048c8f1c0a373c2658213015e00bc08e87531c0508462a78803101620143cf87bd0c2a3d6c8f5841e823f0cec018c10b1ace0cec0b9811f0061076670485d91c0100c60b9833b1bf61d6407a8e010062139c19d802b0006291c70241998436219208fce010c2e3822058c33b0056042c087810700fa020c0b980f5042a096c03b80b1023e223c0cc8093005e046c636809719b906668e78d6721ae37ea058c25b067601f4041821105da08540158107021e0a2408d802f021605cc034800303320f0409b81d90a3e02c422a82a71c020d0c468832b058e0d4488c872c8423020c10a807d0056041c087833b0512096c03b810b075606641a7821108e60c4446844738512043c08386090ead08460b98e0b0422380222ac24b050d066610a8199123e1d5c8b6851f0c0611cc1e0425b88aa0cec03e808302e638247008107021e047c08580f50995047e10a825b015e047a15dc2bb172d115619d84551c01185e2ec8e0a88ab0cec085888f02e60d0e705821180062d2c2ec8e088293000c325802b0216052419d9291042201f45e7821700d2000c1a18a9916962d348f18ec908aa1d1a108c1490676042c0b9821120a24a440018a3b169e2a645938b4b169a0d2c90c4211821e42420a4d151042200ac087810700fa020c3638fa70c2e414468a904706c60f8c35c852918fa248c0a44617821601f411286c710660cec44783428c0f08ac28f87568997382c6b38dfd1bfe176465d40e985ba21d407442278056132a0f1c6c30d76078c11345c9833e47b22dfc1df136a00fc834459783ce182c17d85f28b2700ac1834581833628ea284d2f90a1115ee15781150fb114fe0cf80048a6f05cc1e38d7e8a5b05cc147408d80b24842045c08b00560232068c0f901a1148e0ab869e8a4329242eb451b820e242a1edc03f252e166408483da8a031cdc8e1446d8d520ece23683b289e31ab41be44dd8d7646d2267c6e30c9113364448017003e46c446a44c58cd64ae2232c875051907c67c381f1036d11760e580f7034d10c680786470c8639b2043c1db0306021a1fcc5170a26483a1dec1bd226a43ca1c4c389077902f600180bc87db3ce48b4864c877f00ac14742f985f20df21dec3ab127e238c206438987561af4365897c86e70b641a643718ace0f4a1a6c069008d0d0640d918284431a6c1ea40e181c206fa0b9c173078e08820b9c33b005604641a0854100060cec085856700d200ac182834d11a2223c0b98351a0a243044a5434d821e00ac1a843418676043c0158341069a0d468f1876b20a213f48608471084212fc4d3434d80063f9c97c810b020e0cec2c38083068214243d3828700560c142c085550ec6318c3a0806911a20d3482890c106c6092c3548c6511050d360018567005605ce1598a47236605cc483933e8683000c7f392f906810d0e0158003169a2d2c4e68a9916924dcc33f4341867600ac8b5810b00060c142848ebf1d5a360474a8e9d0f4e148a19dc02b10610cc687c83408647223c18ec9d11c090ad6015830485670acc5f481f514190ace0fe835084af18a444042538dba1a32114c08f008d082e25f842d0af614043618c1c840b0adc93441c1802e007c04541a58d020bd44048f2a832f0e740224135885a2432097c6bb247503862cd825681a3176434340bfa2e22cc2055c425232102760a1816e810f32b4141408186862e2203dc8a5106501e61318d30809f0b1c628402b809e021c44a802b00f208140b7804f20a2041c03d808116ba021c00184c905660a1a03cc04f02ce00ac10281070512066414381a51141013e01582b519e500ae015810b009d0146783820a809f011c0158105040a02ac027828907aa000c1e685571eea014489c809d050e2c6c20593910ff9013e05582052272013c0018301038220f444c8e1e809f00ac085804700560414015810b005602fc05180a1004a02cc05582052272013c03c82c9089e0c74068844a80f300ac05f80a101560814051819700f102fe01580b30156081489c804f02da3ec40a183010592113c225831d01a21ff407082050006192c05f812f07aa0f342ab809c825f000c2c3883d268a2b42070c357197e4c9c4ac80e0805704d401581df020e3f22015c135040a2d741148087010204d443f802b040608140018289050e29740128253025e2a9c16582a90cca092c35c8f29064504be09a82290056021c599800911a100ae1148107040a04d4097822909fe0d8c0b784ff010208140018287208e4e041358c3d0d7a12fc065883300561422191c5870646201c4938b351dc10c8e217888f11264dc43239124825f08a4043807b025e0814001810705120a1c78c819904d6050c06588ad0567246c129c3bf015e20ca114c135008d077615e9194825f04d40ec812e834b09ac065418b98462f8c4728c2a826b33cc04380030b0e0a24679818b034a0814101808702ce041c0cc813500061ccc1298e1c834b08146799091010201ec0b382d901560d9c164844f0896) (ReplayFast.packedGroup 6 0x10b462942e185f229a206eca6901ba0b8452b40dd950a29a43ae86e30056257c0fc837d0f1a1ecc1b883a10756037453d923715050dc6371802b12be07e41be878d0fd61e24412866b1502051c87788df07b22a0c7d184b1121a0dc4317867d0c910b86015895f111201a40428a2905c2181453d90db07561b2c031891c87b34b9c540817120d23ec416c8a6907f60f6442343fb8056257c0a384130bca29ea1ecd2e71fee051c43d84b121261bec48640dd950a1b8c015895f03f20df43c687b30fd619ac54083a1075629ec30283fb01ba01a41eb84b11f621bf41ec890c8dfb01a40b88ff710f61bee49e86998dd602f41cd89528cd74b9c1df460581b218143b48a848c0b0fbc07a866b0826157e9738a808a3703640dc4231839e24ba03ac54d00e9012e118804a898b047421d44659f660c1221cc1bb05921122207c055081d101e06c82e28627244432743038f022caa172c5250c090a964af87e513290a8e33684ab087222fa10ac0a32201034e2ff82c724e24a7c34c87f901a600ac181851b008d034e16380d305460d72069c5450bfe0854069871110da250437a40d388ca06fc2ff82c7253e1a6415281231e5e009400b83110a8a131419582a3042a34541cf80d300c60b941d5831281a7157c31e851d07d6101c3bb937105b6034c06f44658bfe151410a84648deb45ac02344c5854646ac152c5ff058e0a92151c5ff098a0d6c1ac82a2898b0a3c37584d1098a2ec48b046ed805606ec96280a111fe48447c746e58006222438846e184d6032c43a46d384f64b5a0f0c85303c1012642980488d9f214c39a46cd90a61cea0e6c85303991b2642987008d2b214c3fa41bf8d2a1a440df46bba00a333214dc29b06cd1ade35c86eb24b51ad69c88f488d5b150424682dc8a6f00fc29b420b84161aec35c854a8d4f02144a646a58c0e086a34dcbf11ea51a5e0ff802b09991a4e362849f1e491a36009801d118506e60fc9060830306d40c081b88d0f2fdc5ea8c03130e2ccc06c86dd069241c20e3c1ed038d19fe0a38f448cfb18344f346798402232c167811b005d19ce3718c4b0b25175618885d485d70bac4a842619aba09846c740a7814e43e2117ce01045e370207fc0ff1cd519ae4af8a7b082a2a0a144c289142d181e144860684230a24108452185121482053c289014d16fe14485be8a370a2428d433185120cc22eac2890ba9199614488ee8cc30a244da411b8512046a0d6c2890359102614484088b2b0a242ca434585120d1224dc2890935185e1448cd6863f0a2418f460985123132301c289194117ee1448aae8bc70a2439b45d38512267a008c289002116ee14485fa8b570a242d544e18512138226fc28909bd1236144848c8b6f0a24872439585120e521c9c28907250bbe14482ee823b0a2408e42478512091a0f4c28903d106fe14481be8b1b09fc5254417882e4c122b9c2890dd619a41ca454ba1fe10b44db43ff8512000c4448f5303d2039214acf79147502fe3308a3b07fe02fa0adc15b13f5075e2e182950afe15f460281d68a0327b40378ac689ab1d9c001938289270a242909100884f0a248e192990a0107de0fb81eb150107be0f681ef13da00ac4c041c9839227721edc28903fe26821bfc28907b50dbe02084d4864b22dc7f041e383fe1b22007c19d001d013e0278362820f442483f8106806f00dc30140e18512470413b801d03c60382136c2890ae5094e6bd8e2104c639ba102c4b70cb205ec0f7878d0f0e1cc43c1881d1156069c24a849304a63efc08b85a5084d07861b785b682f310c4192407588a61f148ab400d8dce0032025c04b00ea18fc4008231121d012629d85f1006a07847a0934d0cfa19e43c9879d0f2a1c9c02440db88f24da204dc03d03c1012635387f703d61d94102817911f217c408a820f007a0dfc78080db061e16443f880490bc6152c3f940498092026c37940db8c6a0db409e8115041e00f41bf877d0efe1dec3b88825039a203c90692bf01b6152c2e9858d04da16ea301c23121d517e603d8286834b14ec0d245e38e7220b495f459383de33222b9cf4902161482044c0770111158615a828e8a9f0c140b48f2883c30784929453192ae02f2005c0f900661c2c389807100163d3a26ac05b078a022a265c411251113066ce80351a7101e669080791a8511ee3ff857288e74dcc00183f2815302a407583e8857f045c15f91890df903a60ab852a804f009c07443518a7a3d2a17cc1f505f10086010835086871bb41a1405d80ba3462235c173011d11560fe84e7122e00ac4ae43138ce60c4a160c5350581107e2b088c683af080c0eb4409840222ea1a8c0130f59017e2ab805e869f080c298402d8bf200b21a1c6690981058e2f18a98812300ac182807702e601a40019125005621745eb88310f3607d41be87890e560d0c09e8163182e02449ac434395762ebc5d6865717510cf60ff88d4807700ec37086e317b500ee60c86e917bd003e01c83990f3a1c9c007803a867700e435a819b001f003c09643359e4e22fa197c593051d0b5601f84ba854f006c02340d39476034c5a4428183b611aa12dc1bb1475086e14782870b860a0a108c1ff00562224042807f02ce06b446a41b983fe00ac44481b5216225e47d8417f866a084410d40a183fe00ac44481b903763ec4050817f007e)) (q (ReplayFast.packedGroup 6 0x17bc2298428804b03ac01780251e4902b66518090809f000c1bf8047009e0b2481c9214809f000c9438371089d0096056830c80331354015804f00561ddc26a80191f82091c1f983c518ee147c21d8597236200947028829128202f200cc02b09aa3e441e983cb087a1104090859700561ddc26a80190bd61a6c0428bf111120fcc143827702f209b40a283f482f30b3435b829c824300ac26a83cb0882079c0908178804b00ac3bb84d51f82091c1e2807f18ee088c28f86d503ce1bac21d802509aa021401587771112071c21f84d3017a25320e3c02b07e6113c45186970c1a194401186db04ea30dc0e38c42848f00ac26a83d502e204860278777088210f434d839d17e23e4444485f302420c040a282ce8243217c52f81212232243428f869708750516143830502ce09b403f8169067a0f8c1698c8282430f4c42f8a5f0782446448681451f1d013e3bb88890afe15f4027843d073a110437a916b0d3204843bb88890bce0a1c2f480b108760b74013824703a6126c2e342479112133446d890d2232397a090d2a322d60fcc7c8888902423e3c7d880cf050e09dc1fd83f482430fcc88c842b0d1d013e2cb877707e6013c02381211f2238141668f9118d603ca090c3c7087e091c86e404f8afa15fc7c88889017a10fc2fe90dd0e220b74012801f024246c41f38221060a0a2434b925504f242842cf83f506ba1a440274247886e46c41f9877711120f2c2bf857d0b2e2f2416e888f0b360e4a084c90325824e0a009c01d002604240859297048d012615b8048847b2d2c0018970834319b460341338962067412d410f84a6110c15d81bb021e0684011410f8266094c221839f021e0aec15a81bb088245ac3bb8bf108e642ec1fa85ab047a243470d439fa7020c1215dc26d0265094e09982b50266043c8b5826d057638541f9882904a6079c31f8e1c8577153c377856082670dbc8b5804102660e7c2a282ba826704cc087916b00ee385470c82bb0882110c0dd84631246431c9c0841488c701dc087916b0082080c3bb846f17e201fc85d89490c3904ce087916b008216ec03b8e150576110422186050eee17cc5f880e30266118c90980a10c3b24342cb8e888c0b01dc82893811f4916ee8a082ba88df1ddc88c807308dd076e0ed81d3199e16ea087c10f078a1d0a2f2c1d326f5043e8b485150a8a17943028e150082240c0878b328c0b45a42a280410a860aec182802b1fde1af473d45e5808216ce001845e8343110c0d0431b8f4e0fd215dc2d10575089603f8169044a09f414485090c0d0aee32082ba821f042c1fa810f0056022c94e824704b20c6c167830510b1103e02d840e8abf05c41018f3d007e2532044c0890115142603f8085123d13fe22a84db14d913d642482771065138e01589f681a300cc29a80d088d711ac02344cb82f619ea25dc9ed141e255467a8a06896f081c89c44ab93da284c4758a0a894f27b450988e51415082e25f820a872b0e542c2426184c2368a251c3eb093e128c11e8f32891f14fc342896888f341542554463894e492c43c445f8b8239ea226d27504350c7e18f81af0cc10a665fd8a73096e300a128d1690a2645e2086cacf144104162158105056a0b42082c10d085603140828043052e06cc1aa844922da0b34143826b01960a62086c04308560434128861d0006150c2d685088857010c93a8c1b11fe027c8e1821a882b1f9c44184150ded0f261e480ce87f731441b143c987f6222492683c900860a1c0768297051e15f402392a30532028c10d43fb804a306a1b8c04309750dae1b6836906d62e7217ecdef1c4e396c3948d9c85af1a2c8d74219843220d435982d685c3000c44486230c561c420fbcee70d063ba20fac173008d035626880d505ed037625f90c680472a140fb80230006257c0fa89ab03e6037453e847d145201bc82f872b0f12332453441f580462a140fa80dd14fa000c4af8a6905c22a040fb832d082629ec7fd87890f9647b42588eb50c1a0a1c42b82f98742118c22f42e1a5ce008a0fac02301ba29f454284790abd008e06e8a7d150a2a0c011847d08f226ac54084ff150e29a49c084b1097e07d432c8a7e80472a145148709150607dc06e8a7d0c6632a4416878f14d207dc42a802307f6257a0fbca690eba2a1206eca73150a0b845408a6901ba26ac17e847f091e1e244128a570e7e159c0fb895f05c22a045348a8501ba26ac469841314f60eac24787890e56304403483d285c3345417c41f780060b840fb86bd1d921c3c86082f9950e0dc451d41f794520b8400190470e1e3b243628a85005626ac540847f03ee2a0c36f842b26d212c453482f9133a1882215c02b13562a143f7878f091e29a2170ca8500062a0c36f802b135610ac54092890fde1e3c1708a28885710ac0018a830712430453d8a870b6a48e451d442b805626ac0018a83150a20643c7932314d10fee01589aa83eb07d44d5802b12be07e451d83d98b4a250a0fac1f505fa28ec2d284e286e30dc4541800325ce431c377895f135629a425f887106d21b7453f87890f0a19643a28a8505fa0f6434a85b30bd6159c514806f046d0f66542863514ad0dc61c48a7b14d203744d585a503ea0d24415895f217e12c425f908314fd0be60fa82fd267e1e343f58a8108fe132c27a844d085629cc53d8a7d0756) (ReplayFast.packedGroup 6 0xcac0148ba702a22f52088c5751161005e0e981df14ea005c18f90f0818f45e402340b98b8210b460386c30d720e8c1da866d190a112201cc4e709aa13d414340298152283c0148a13017228344f682b30072008c889907920ba0d2c4aa878b207a204c35589f700ee27342d283d913761abc2ee856707a60ebc1d6822b268900e60148a1313da08d401c8131047227b405c8a0d0052284c0548a0f220a41cc81e878712aa1aac3aa820101ce044405989cd0b4a099a01cc131047227b41b480b9141a02a4507802914261b6425881c500720fbc2da84110b62416c45c904d0ca610b44f48a0906664414982878d0f0a1ecc3bc8695061e11640e583fc807300a450980a9141e00e44f68029142608d405c80a9140e031c3ed89550052284c50689ed141e1b648829249082e1e1c3c586af103a204c34485df0c7e2842063c0b9141a04c411c89ed0402031c07391050f0e1d5408880b304ce2732098c0b9141a00a40ca81310402068425892e50389068609882010342065405c89ed141a02a450785e1140e039c08841a18152283c014803914250446088807713ed06560548a0f0052284c01c80b9056627b40548a0f032a281c68685b5018e41220cac0b301720acc4f68a0d0052284c0548a0f032a27644e6834904e2093c4f48787103a442c50591a90cea0d540d983bc832b17342a381311f4e328a098c0a9051d02e64188a1120a2008c4fb8029142602a4507886913da41743c68783034206545038389017213ec27e86bd039e074c792840d07ae0eb48298a0b066a0e6c0988571137504c60148a1313da41743c6878307ae414c5058a11141218cc339860d084902e64fb9051004606840ca8a07071228244aa8029142627b482e878d0f061cc41a581ef096212fc50584a709564b240bd8495210622ac2118613017242d43d88130834341440118029142627b41a5905d0152283c07a90bf040a12fc505419587de07bc4f68029142602a4507886710d6255411680d90b6a1b641b4905d020240c480c884f03721e343c2856d0ad2168405c87b307fa465c38187050fe20e0c3188694818f00a411a8a12818b4144011402993ee345406389cd0152283c4f68a0d005225543ed81950c3e008c1a380bb082e12ec64d91188053283406389cd0152283c4f686e7018a008c825878d0fd600a488c81a11a1a429c4178a0a805303140118a0d139a27b405483470566031c7ee930509621aac0e482f7005206845044029939a27b40548a0f018a008c1a38a110c6600a44dd41c9939a27b40548a0f018a008c82587890f96284406381651d92328c17c8a08834301dc7648c9b07561b2c91885c50b9e10f41e6419593da02a48118a0d01aa25545078a110dbe13c41dc878522321de48218a0b181e0cac1ad835913ba27a47b289e4818b0314063c629032903164f69023142221a40ca835b02ca0684100807701ce3e4c3da80c7018a22dc33c41a1941a02a45078a070cae26ea0cac2f7060e02a45078e0b051e07d40ec40a9906227b40ca8a0d0dd2076c00189551ff61e343f581c92612281c2e0886d032a28344f68ffb0dd207248f68789104a27dc054860d1422068488d8a08815321a40ed89f7032a28344f681c923da12c47fd878d0fd6000c4aa86e92612281c88981c5015202f470240a9830a3c9c85e839d07362fc461985cb05be0f7c054863a8393065450689ed1ff61e343f589f70dd2076c001895503f2446412d81a109ee0e2c31341a190d212c40e2842d076244d40d081c9073618ac222425b832a28340ed89ed10d2096c42384b105d2076c436425b8dd6000c7c58626846b0d244e641db832a27b450686e91376000c4aa8869142220c432f87890f1a20943f589f70afa15fc0ed8a0708264c244239119096206843758234834307140d09112846b15fc2be85671166254c1ff860d0c5e19220edc9ed1376000c4aa8a0d1422197c3c488251062159c434857d0afe096c11a8fcd23da076c30684b112a508d650689bb0ace27b488c8c9b060a27944ec804700d208d212dca110dd6076c49f911883b728344f68869062647b431984b122260714504818505450656001895513da284437180dd1416273437790c71ef212c42658022807316944e640198032208470040198dea000c14280730072000c00c819502e20c642ad40398072076c0ca8ad083b71bbc9738f291062074470284750e0d065601c80030dea01b600c83d28073000c12d401980820064481845f09a90066645804100321cf42f981db1f890066645804111120adc03982bb00fe43bc169825305ba079c3288c2f184a03642cb8ccf1b2606540e88143176a0db400c8039088601b42298eb70c7e3aea036cea10c7e3a9201ccc2517e2252461b8039004607c40bd8c43121a1b5c32c806d1d3d07c6174886c807307c46fe845307e23a9a00ccbf10ba20104220843d0032447c34d895b1866310c34085b100363b1c6c28e7f0672097c01c819d05ad06560f38c8b008201a4444860b06d21b8c0fc87a506fa1e341ed8023033a06540e6845708b63a7c21e8e9a85bb333c7e242d39042381215dc8890bae1aa488c89e31c090ade3bb8c8b0515096e645804684a7228c4cc4247a0d2086a111c0410111087e10f8e58838f042c067418f8afa063a0bcc4e1059905164258e268243)))) (q (q (q (ReplayFast.packedGroup 6 0x77e37a823283b7367472882bf1ca507661e98f388397396c378915c832b11041674159972e110431f8e5a82a7084c7ff8259032a0c120a8c09721a60912053c0b326e2225c69c8561060a05a40b3811f00060a240538317198e14540a881b122d6020405e839482a3059c375836306be08440d682c905cd050e27d85e509f900760d982ca802b007400a80888107050c04140c1911e0a74009c0130181050e0ed81590bd2179c2468003111215040ec8081008e0f1c4288143031e159c0a881e10936077a0a8c8311c0a000c2eb815323c618bc0a888d082a718347028029000638046c981e70c4e054c0e58be883bf076c04081431062223c0ef4159800622242f485e7091a07640c7859d0b2a076c0408047078e050c5e481591c0a223c8f181e1a18e10fc2384159935e224c13081590051077e3b58e0483b702040238143104507660018143010208a2041c08103b2020c14741d98286020423541438a8207640a185570b0907660a185410056076444493470b0e1eec9738aed1ca5076604085410b06333c206858725ce13520e2c8b3217506d631a81ca828702040b88085078e01fc0a1857d2386179c01588890bd21ab42468541036a07140178063093507160138286836b0204667802b0435050e040852d02e1020618283bf06020b2418280810dda0c1404081b506020b240158541028616142ab8287019e44240e284d5112d06d637789f282870c0418292e7010224f416282c90056222416c860d0ace188c0c78287019e20fc03d81c5017e225c1fa860b03ce166c04a83930f1218bc41284ce81030c14015888902860c0449e808125ce188c269857d0a8219b4170843f0bd20e4c31e841f25be0f1c7d89069095e0ab410d41438102150421f830105920c1401585850aaa155c14380cf22124b9c26a802302861db2040c30506020b2449e8541010223042c28553268e07fc35d822700560a1c424808709aa06d40598686810307fc35d802b027e0604040844c8397133c2d78cc8839307e40fe8972838b11cc03e41bf92ae24620d1c2c9037e0d820d0c2ff093a45ec83b4197841e37ba0cac509051101f60dd807c830b01fc04281e2816b02d4432416d80e611d20b2c2c5037905867b9878c82a30cc4447414980de34f20a1caed1f660c62099cb5d26c904c683f9311081d005e72c8d711bb2395472d82451e2a454a008cc6b002e004208ccfd70bae010402c802e82230d3c0d98952804320c408c401b82a200ac44481ff026604fc19e90ad00361834088813102a1006e0a881310042006c0a8802b111207fc099813f067a42b4088c1df02ce052435282cc803702840a8802b111204fc0ff8133067a0cac45b886f044e064c155814f03ca0b240ef8143028e05244108d931c0a001439087d302c2006c19084e915c5006e015832b01662084444801b029e0594243811109d601a410d8217127216e20b0c1611d81059648880691112094c2dc862b0c4605943d284e901b222c4612416581fa1c5c38c88250f16192486288ec82c3109c10d402180420584015888903fe04cc0a8813f067a02840f2814903be0b1c16481930556053c4108d93000a1c7c3e08e0504363e9c2948ea308823ae490f8e8082c300ac444813f03fe02840f284c9012604cc0a8833d0286006c0a381df0592064c155814f051e006429a8345091220846c980050d3e1c7c63c8e90804305440158889027e07fc099833d00421324098402183fe137c01080a5028e0b3449a844882a307fc0a886bb218505460158889027e07fc099833d11b6028c123413f83fe04cc0158085080a41a409f90ad0c9a010c7ae821b0da62afc7928220827f02140cb81ff010a10140b68133008606cc8348015098e04fc315862304420f341ea88fd0d261afc1c9413f8f560b3a099c02b11121a32098c08500fe07fc01588890cc20cf2094c2630b010446374857681ff178c11540ef9a16143c47940e7816604ca040c02b010103961e2825081a7034c30040d583d607ba010c10b0a41007e00f8020818f147c21940b981fe382a040c1d30b7d01960f6845c80a3080c028405382160dfa01cd3091841005e15882bd1b2100466d28df7055e31aa006c01700564acc00b800309ce12c401c8053002229cc5ea8bff09c619a426a84ed09d200343c487cb00ca05943148ca307421124210842d08c22fe2032c00317fe00343c687310f121cac5c4808102c204a409f81a300d22fe4059842d08f1014e00884f314e5004627384d5002e004465184b100721b14599924b0842301c01584e9174e2fe447d87cf0f1e014c601837b17a9014e06a8ffb17a9004625884e709aa00e400b80e700a613b427489050021014e79286c520b500460018bff0402061400883a109aa0f841ef84010172014c0328bf905be194c5d384a320ea18dc5b887cd03c1014e0298c6e8173039c2048c6e802f00e427384d50962240c00b86690b8243847a983df111203942b981f0802f139c26a8903111200e427684ef09d212c460184b9004602e45fc8017018e0e8416c8bd506fa1e243e59075174d031e3a184d4802f13544448903017206142e080ef1d26031c00b840c81df13544448903030a1704088840d0212005e0e980ef036e005c15341118a26222400c83b7008e19bc03481851e4e044401f81bb209e) (ReplayFast.packedGroup 6 0x15e431f8e52825b4a1c22182d1094104ae0ab815481bf0b640b8815b02a22752061c3d515b101ae143800f80d60e3c000800f22d6000c6b8801905b2058c828936f19b612c4326406b801e01ac37581330afa000c44480830afe254c2588b7d065635c468a84d10186008c36d80bb119a2602035c06b001e17a4973883101be153c70040df8266003c04180a680d7003c041813300d6029e05e804680d7003c2f481330afe15f404185c3000622246b8806901be04ac9b88897014e09dc700883100fe021403582fd05de009a095c133001e020c0ba81451c4e0f1c1cc87970e921e4c78e910904d635c40958e270ba239641a885b11c8904ae72c82451bb1037e57389110266003c57383c7221201a40418175028a389c13580031ae20e643c98f1101be4dc40538e5b04ee38043218e77238a3b7a06fce5b1536258c54a8e530c860402007c8c5025a0b646b8812b00d2029c0a691cf1c4e0c140a7851907321e7439387131b3a003c19d80de825b38041048e57025a2b9c0a8c6471ca504ae02388c50266054413b935b15ce0f540a688971cae056431f8e5b088604aa0acc89706560b64297415182664dc41ea814d871e000454c413382662b64700413395a2000409980830b86000c6b885e916664dc444b80a71cb607b49818d9d25a6053c1cb81151bdd04ce2e188c510da05340998a97112e2b5c6b882d9152e029c034832b158a40f419684b126b219341a94133808e23140a68003011e05440ff81331ca5054600181631ae10536599812d9ae24dc4363822f26a6029a095c28704f6020c164812b10da0cba095c2c906be0d9c0c1904f242904a618882c706bd048e029804682374e449374113801a3f7207ac863030605fa065c61106921392061c8371691025e10f9275112d01f64a281f6802f14d472c40079aaa05346a64001850e09ac0658e27002e0dbc8b580411b3a38dc72b83810a9a001c04b827704fa01646ec80890056394c07a8001018601f472c8def111a396c8bf8340800336741b78e3722d6395c2a6804100b202240a7808b1ca6380432380011ca200ac08d848702261c9440f84411cb6077417a843d003643d472a4113808201647298089029e45ac72b8e010c8e00ac1b78d9d1c6e153400081131ca1046e6ce87d70e4e044e0028193087a033c49840f580b20dbc02080891ca6053c8b58e571c6e15346ce8e1501ea380432381131ca2000622984850fa21f5c3cf872700020ea2089c5330882128207ac05906de01040448817005645ac72b8e370a9a0e040618169051239646f781890a6a164408a830b04de17dc2f684c51ca1025e7138287002e001c8b5836f1c6e08bc6e08e53012e03d46f787531ca206548b58e5706de38dc7298dc11bde1d4c0ac8e5081eb040c729836f000e45ac71b8d9d01ea0dbc71b8e530386395c0e58159172e15142ff8e510ae21b84316845310da2e6a07ace1522d6395c1628e5b0c7e24cc24781e11ca1025e713836f1c6e367407a8def0586025a07ace2722d6395c1b78e371cb214d42a68d9d0ac2174418082c91cb618fc23d9182800f45ac1b78e371b3a0aac07a822f1b82394c00380971bde4b4c3a984411ca1025e04b81bd1ca1025e49980971cb5001e07a8d9d06de1bc40c383051c6e3704155814f02d24ca470a8e5904d6044c091811b1ca209e424b8dd9043e1ea42c887270ea2001c1218337025903d66ce804104d6032c02c8089005603d470a81870572030c70040f584d6032c02080590112022c07a8545005601f4069886081eb169c11292d2818704641128526812f1514069407d860a059c020826b0196163413e80590a4e0a245b983db0a12068a035c6a7053600ba00bce2703be0a1c713830100d6394400b80831b3a13040828097112e10f403e4097858637bc08a8197010604146b882ab1cb2396c29d8d3904d6255c71b8381009a05446ec86c71b8215440f5871f1e02394a035c017010634e472c8d9d098209ac2108385022e255c71b804d00d60c041618105032e37bc6b881511bb21b1c6e087531ca501ae72d8d3903b6385200bcd39098209ac9ad8277002e01ac15580971f4e0fe40ec409782524b4a035cdd9041a39646ce8d71048a025c3a7806b1ca20e1408b86ff009a04aa035c2ab037a11049694017a6b609dc6ec820d04fe34e472c8d9d098209ac06180f5034a35c412280970e9e07bc72881e300d6044c08a8def0d4210f400b406b8e4a01ac37f41e3a6b60e04095cfa71c6d01ae03581e3025507be3928d39070a045c37f806b0001069672b935b1ca606940ea81298a8a04a20eace151a7236740ab8e591cb6076c31f848f03c10696943828f019e0dc472a905717e221b482d91cc81eb09f413f8277043e4dc49438043051e4a5c5f8886d19060a5c95183050602144c00d83ec81874d6c13b80c3043e4dc4021928f0ba64a8c7d3851303b1030e001935b04ee376472c8e570a6a09ac5a58571018603d4094cfa703b103d6015820d1a7239646b881d5048a025c100874d0e9628ec09488111262385421e8e51070a045c30c86f91cb601ac16489c4818703d472c82d90a2615149518e5b034a35c41e780c307362af20d2c5d3096a39540d28e4524ae3e9c30d41ed858617520f5c1150be22e2c37941e58466020c72d41e3887a24c20f0c43d1ca9)) (q (ReplayFast.packedGroup 6 0x5bc2d682870d8e09f44458fa70cfe053c13582ab0326364c04b803f24de0234049801b250e007400282d1053a181c38f832506123c748e782410d3e39e204bce050086000c44488e7111e249c0428fc5098e0a4a043c6c70086484c04383f5135e478c7024087810e0d540018889023216f2043c083007a000c44481190a0901f6418832280d732bc024405389a6111a027cad9009e000c01f803d0b32014c2af80c8809f013c702405d9f8a0122027c03d199e08c4021804f0bf62bb2027c00307a1012626a8006808700b497388310dde209c04185e7050e000c28181d31ebe033c06e8d1500322224301844b031e108444589a71296234201ec003011d005e23a8016805b000c973808e802f381444787c880274b9c269400f8342134a003c0171cae01ac00380030026087c0518c1b0026003c26080830de217447138e591cb638546ce86830136143c0c6400f80d609b4007401380d6003c136801300d6000c1e48e268027003c041801305860c02009c32b1cb2396c69c8d9d009237ba007c007001e010c009855900ba00b49b8800325460a5c0674013805a003c02380130006333c10d402d801e000c444804700d600fc00980a3099223dc0b7400f801e20c4700400f800e225c10f80a300062224023803f129a0852003c0030086020c007806b016600f4003896b05a225b2003c06b016600f400384b1005a000c16c884712dd00f600384b1007a00b40fd908d0fd21c64007804f216603f4034807d05b2001c258802d108e139c00b8287157a2ca464d8303165d01f670a81e50d06396201ec00f0086001c258803d005a020c598884705b20b4416d400f800e000c1439287001d001e02180830006222400383a71ea5001e003806900fa013c000838f0086020c0538b40800f01f40218083010e0b6404b86a3008601ac059800312ea03f438c878b050e2cc40fc8ffb000e0dd204bc08705b201ac059807d00060cac04b8975166203f40fc8386812f010c0358083000622247a988b300a634e2043c04300d601f40418003010e169c0678b4f06b62c12043c04300fa020c351896b05a22c3203ec0430106395472c86811cb5004e009806a809f01f402790c7153d013e0278e270006010c4b18083050e2a5400786e901660dc4082840b05b6146c54d407d809e389c0218083096200b41438a95001e211c08282da809f010c143800f0006258c54a80b315ce1b8c027838f03f20df43c6871b01fa0d3404180bd152d013e0218a9515ce1b8c143800f0166000c4b1808305b20b6c1b980fd0e321e2c862832b05a1010e00b8e56807b1a7414380430106000c444803d1ea63abc4598ad8807b003c041803d0366303a021c677005a174416c8847152a00043ba85071cb100b6001802d0dd60a1c0d8800f0106010c81180ce808702cc375800311122cb454f897303922cec2be857f16fa2d8c088832b05f64cb40b08a3a805b0a1c016804f00862a7c17d8b62809f00b45968043a5ce26ba016c00f005a09cc596403d8006033a016c00f0166170c0018889005a00f454f897316ca072436e83750372010c3c680d900d201bc7b98b53157a274c51d939103fe236c09f9038807b09cc007402d805a2a7c7af810c805b013c016800789b20cac041800f0166000c03e8f5f16ca00f40038537221101f651d82690b260d2c3c692d512e900b602785e9000600b44b9897506960a52016c04f0bd201bc03e8f791fde00b203ec32b009e17a4041800f000622245b2827501962af403e81ab03ad013e00780b3002e000c5f88ee520c6231436a8b63165a2a7c4b981c905f60df43c6871b01fa4a1c9a98ecf019e09dc88680ca80872cb44b9904506ed00f6596897302022d4a01bc003111207c200bc06b1b3a000c01b803d0086389c00b826d019e4a1c0c98e531a7203a42918e510de205940c34043a50e110c13686f103aa394a01ec0370ace000c01e812d1c4d00f60218037007a00fc72c80030ba20b5494392751e3e025c82c40439c02010c0278e26808700dc0018043250e025c06f404f9c020e3c2b380c2806f04a47138037009e394400b8e011062053c77e900a806f013c7288e550252389c01e801707321e5c3a480ef000600dc69c84930326040c29540379cb2005c2e880371b820a1c13b8dd9235e250410f404f809e170c143404f9caa03bc0948e2701a6013c700862b0011013e2b381291c4e00f472a801707321e5c3a480ef01a61454043893b10da17f45f8800305920d9c027836504da46c421d8d3907aa1014981404f835206bc28a851300e6000c44480a5009e0f541e5803f02a60a1c07f83b311b9021e2b38e59002e000c2e885a90582163c2c88e451bb20a1c08f80a50ec24d6c117910102a6023c043828881a717f42b38e55007a005c1cc87970e921e643f0879d0e4e39642e886e510da18b472982ab01a6385449d853f033e16a425e850b08fe05aa069c0d3059237bc2bd8e008253395407784411caa396400183711c8a163c1c7800101de005c2e88e51026616a433b893b02521fec8cf86b11c6e3e9c6e0412989163c8c3e0917723a237640948dee8267200c40287c10c2a14344e040ef9cb2005c00185d11cb603bc713837102663912077ce5b007a342c077859105561bc49698cc51bb104ce340858f1a1616a400088050c2a) (ReplayFast.packedGroup 6 0xc1404f8157050e09b405081b320720d5400d815980f601220abc315013d00ae01586c0811b00ac046415591c211b2033c8e100cd046601588e102310426015810882a723840c741518056094a036c02b00d900964708024829b00ac27f414b80560dc20a2c02b0829050e4708508826700ac145413191c20b92096c8e10d3104ae01582ea825300ac0b1412791c20f6a091c02b0b2d04860158776823700ac4d241178056086a08ac8e10669044601581c0821b238411d40c791c2031a085c02b0549041601586548207238461941018056097207fc02b120503f6470891c81d7238407540ef80563eea074c02b0b15039e01586da81c700ac3b740df8056079a06ec02b0be5036e01585da81a723841dd40d180563f5a067c8e10a9103360158626819700ac2cc40c98056182a061c8e107c5030647088da817300ac26d40b391c20622056c02b1afd02a647086a8814f00ac4c440a591c21322050c02b019d027e015828e813300ac146402f91c200ba048c02b12cd023e0158994811300ac4cc40778056258203ac02b12fd01c6015898080b700ac4cd40578056264a026cc3702fa2f2a025c42f0c7e135a01fc2c9232500d616292168067448425640018002023a001c03300064a12019c0331fa600fc35140338006033c019835b060100ce01a803302461a8a01fc08310d900d6001888904763d4c019c083006d00c63758f8b010633641ab85f8805700ac0008017860a011a000c2b500ee2b64018825502160e3c0348033002e0002019c02b218201dc8f4817300d2000c01a883d0171005e1b7801722120242000c0010065005e01580410112015c1b7801500ee024405681310d96005a01ac10b005601dc0198035007e015c02d89b915ce0a1c56286d122122b543df8090807f00ac111403580ee0cac99e884d047d00ce69c807715a1002e01a8033007e053c0258d311c36385470c84e90016383c70f853d07221e643ea848108a2387c70c8e151df6431c3f3852d205500ce01f8e19029e00cc1828df8807f012c69880771c36385470c84e9040600a49c0899515c600fc70e852d010607140268c42807f002c7078e1b09d214e43cc87950faa1edc24386450ae2106406c8be9007e3a5a026ce1b1c421a0470f404b801601a401a83d5007b020c22740359c36385470c84e917fa34549c0905709fa30040148299039e074423e909317f100ce323864301323872005ce1f0016110c70d80330016020c70e85351b2a15140268e171c32043c6988e150bb213a447a8e11006a158c79c8277007a35a201ac10f1a6200d470e8e191b721974095400b8066012c70e8071249a255c0054071809a1122025c04d1c2e159c71085ef1c32043c6988d950096045c03a8e10809b365404f80330882388421e8e1b009a01c46b4404d809a012a04fc441013e10f470d80331c42233c3518681183d027e01980831c4236540268d6900e2002c70d407189621a040ce86a3037629e2026d24d0067043c01983d3006638740268d69021e34c470a80d11b72176445e823d08364dd2026c033021e0f4c0268443009501360198e1d1c2a176470c810f1a62386c02684e900e2000c85f8c3e80e3043c2208d9502ae00a49c080a11f6230fc43c80230952038c178404d9c3600cc71088cf0d461a04624404b9c42387470c810f1a6236540258fa71b7100ce70c810f1a620f0c7088e15009a027c70d8443087a36547108e17006a055c47a85ef022e114c21487c70f861c2c3d0807108260e92005ce151c2238640878d311ad222f4019843d0636385c6ca81170106055c710800b0f8e0482019c0331c22384c53b8cbb0f463cec2e88db90c964dd204fce191c2a13a425883c3010638843518681188606fc86390bf2702050c20a40998106388201fc0b303761ee4011403d87ea039a00ec01d0012006401e8d930086000c04c803f019a46c416a80a3013e19fc0498caf01360a746fd92870f221e4c86e8f231c1637fc2449386813711cc0034099808602645a48b271ff61e343f58b3300862d24001897103f600f40ff888900fe021433f88d5168a12c406d8b4c813300f40ff8287003a000c444804f11a2223c03f808504f2235461e84d106bd00f604d8e05007a007402180030bae0a1c9378007003200a48f191b322320bcc6fd888f012e16c413b86271c1636dc6b38d931bfe24945da853d024e02640cc409b803a0bda046cc4318564c244cd401d80860074003808d007a11cc04d80970639026e6f980a8812f326c143408d83fe001c00e8043000611cc2e0811b222217e2043c1fb216e3dda00ec04f003a000c444867f010e15fc1e38831050e3f5c2f480830bce0304172818f049a05e2043c0031112007433f85d71fae20c404380890296016c0b640879b260aac0c9803f0082473c6fd888f11a20d547b88259022a14941548de4803b0b4c046804f010e00740018889199e1a9c00d84d1098e010c0018007104e0a1c10d86d509ea092c11c81e70c16165c19f88a306ee19442ae408d809e021c0a782ab0326010c00180690ace0f1c667800700363f1425884d1098e079c30585970be624447028d9304a6194400281f9125224945da8c43186e1c8c49c81b50692420c10e853b0c1e1442043c04322324bda02cc0030b2e001a00ec821010e07fc001888900b2))) (q (q (ReplayFast.packedGroup 6 0x15626183430fc50146025804f90660a1a025c041010216c43d380090aae199c0554041808e00d60038017000200242d8803522d6020c44984d7007e223c021864301bd00fe05e8000806b005c00080090b620fd4003842f006a0c140b4828702ce4b9c41385890dd6037c1f4803d807e012a01ac0010012001c00b888f0086048a016c5c900790006027806f00aa01040658111000200b402485c100f201c4201828900c20204436803507d648d402e40358a3a14541ef859d007e464c01a8051032101863fe80610896354c23481e880e3032c02a804100f201c4000806f005a01242e082d910da01cc12490ef15d901e6016807785da0122038d3470102354a02ec4a5088d01560458055015a00b402e406f8002000c00e401780de005c00e81c680df09b400b4053a2d602f200bc053002d01b60758cae80a7011c81c800b014100ce26980bd016600ca025c4d70c7e224a01ec11326090086021809a802b37ec0238e01007a0064010806d002a0dbc0209381040e026488485b1013a12fc076888b07c900561b78e050082046400a80d1009602648848052809745ac02540219c0a45ac037802100e2012e0218073009501c611189850242088c4c2836f1c0a110c48c8144804301bc010801900db0dbc8b5806d01fd01be702916b086100f60238041007a01bc00485b280df010c06f404b86de010400a80a9223100f6025803c80a716c498b89130131012e1b78132807b00646228937011100862219380803f00f45f58021003e4b9c014403d8ba2027a00fc01f17ca01c45638021007a2fb49798f5f17d500f60a78831004601c401e8be301b22b1c037804b10862c9a025c071003e2f94563806f03e61c5c395929317d900f6038801f17ca2b1c5ea800917d64bcc5f6401f8042082c03b801f0e2a1cbc8288bef17ce014c038401f8042031401e8029158e20c40388ba1027a0084105801f03e62f9c03d8b6f009601e203dc36d01ae4144011817b0d9a1b3c3af8771043101e603880fb01b213d45f140779a2a0082029c023128e05ec8108b26807b2b1c0108bed096e01a45ea8021044e008c06a807125ce0e245f5871d17c500860388bd517d200f4010404b81762c9a01ecc550012040201dc8e705020094326402f81ce2d22012c21103090086003809e803f1404038401b8a2e04c2005c3bf0016006c00f81b310b6002c00d801f06aa0cac0048f8f026e101400682d9044e064c861809b0042037419040218962217c0a885b9004240dc32880de804301342fa815f1849007e005813f03fe0304834800d0302028c8618116801b027c2f485e70016003420283010102008430b815306f241a400f4021850e002c18080070bce002400684050ace0b6411381ff0656006c35d906909620a0c11c84730042037c064802b0c4a046a010c0dd01be032404a87890f0e1d143aa8265007a08da006c00b010245ac05e809e8017027c001c003044e012414384c709e9000e00681bb0006089c005400d844e0c041ad81570019007e0ff8665059d0036003800d037607fc0db818306be00ec997801f17aa06ec195817705b20ddc601878d0f063fd42108438803f17e4053400d837607fc0db818300760dac195932f05020b64259837718061e14003800d0ef2306459d8b75178e304c5d685c300f6196c835863518121a5411c83f705063e9c49640118096224a005c00b03fe42b40ac82868017002c19580f524fd002e0ff800b06be060c0ab81b6801f02e422a80770299002600780970011003e00785c1003e000c43686eb021a0e4c143808313ce137442b840b078e255c0128fb116e60114424854707c212640f680a5024a00ba004c00f001200840b880530012008400792e707aa0f4c8348caf0296001c143801103fe40e4888807a80230b647d3801080a70024010800f004a020483485311f8900960b8800e80430b4c00780850b82007c010828701e20a240a180c3017e3862010c167071a049a004c021001e00946678fc5078e0a1c2e085eb21be32bc118801d00f21ad404292e7003e014c306800923f602bc41940098b720d9c00480f311a22d345a486631689014e8bd844e804b008403c85c1001e0214973801f02d2059c012838d0b6e049c08e805280f303943a14021801e05c4010816107a90086007906921be32bc7e281711f62170400f8957073a0e6c2f58bf1004202bc6418327017e3874007817120d23f144ab8bf10b82007c65780211f62437c1ce839b0bd602bc6418327017e4b9c0a586d500fa01e46b440af815e2afc8c88ba5005e029414f843508ee04ba03cc95717e201cc0a58007007a03a443e807923222e948dd8901018e0452074cb49147613a40cd8d31169a0d8c64189010c7e0c445d280c71ab501f616c800702a2357407b80f90b72008c8968b4907ba2d3201ec0f902a100860a5906910b646447d381168023217c6b9801101d1003e182800f0b8200841ea801d007a381403e89af1c0a00740958d7280fb4e44930403d801e4e2c1c59118806301944214021860a003c1c5938b0b82005c020801d078a03f48d3810700f9004607c8d3c801f056c00786f50079003e37a85c1008e034400a8043078e00742f4808325821ff4007849f00620084150801105e5058604180bc82b7020c143853110ad01de0fc807682af) (ReplayFast.packedGroup 5 0x18cc3278eb500064b9c6cf814f002e453430780130046001442d818100761c7c19584b123da24944948c370fe2420c2d18b4880271e143ad878d0e361e243b8804100064b9c0048015003e0b6400885d1259a309406c8027176a09ac01091290c72210a001cd9f002a010400f82d90006008c016801317f9009e0478ae316f62ed427c8c2500122ff2010c40b01b5007600a804105b2000c113800901b5006e413800d801a004e01e8014801b001c01a800901ba00842be801d0bd2179c00a80810036004c058843d02a604b400691190052397c01381490209009e3388bc90725003601a8013002a15f404080210a8610f409684210036002400e800705b200447d8800d0192033c48680230316397c06f81510ca230bc61b84071885004e00d80350012001c06f8021078615f42a1801d0bce0054040856705b2004422484b1004e3ec400680c9019e003c009836919922df4304878d065618bc950873101be0544011865100ca30bc61b817b039a069c22d845701f23542013c4b1006a002400380df01ba159c00a82d9223200a4064811b0dc647b48f38c2e803700d401083c300c6179c2f4801b073a15f42a1801d0022010483490ef01a60384143802700cd01061828014806b004403b4021803a001c2f380150102004400b804500420424024805f151201b2010c1610029007600a808100a6000200cc05b211201d200ac0350012001c00f8369008e01a4021801d0046003c0108019005220c400a875901be1b8c6648041184a023c49280d902ba1e9409d8139016901060668e04803300840238043003a003c00c8023003e00d40048007010a01fc09180df002a33243ac87890f1a1f2c3b8878307960e8470283910f261e6479187c10faa01040a8932b0ca221b46128c2f00562ee462180d9028243a41718ab108cd01060a78073003e002400384511f66055497184830842024c27480410826015c472869d00b50106611817b0921008601a8009008e010c02c801f000e037c00e800f19921e242b380dd00d21eba008c0210012004459940218022001c2398021007b4b9c1824021808e004401040358002011a008c017006a010400885b1157e1d840048ad11b8e20ec9a282630cba0c041aa80ee8023013c0208035000e005c008841d11920372008c041002e0fd441386eb007a1f8c008885b242900460038017050e231400880de807b010400b83f5050e10bc00388c501be209c375803d07c9010600b80410102012c1fa805100ba012402a934707c901760288017009601041fa82870bce17a401a857f0afa0c141808815001a0e4c8348fb10506320c5b9825720c9)) (q (ReplayFast.packedGroup 4 0x7e48fd8c250282332406c87890f0a1b243b8875b02ee43a410c8289019e0a44071827906520132007c041002a007400b800f03020b2401f400f80d2004c00a804125ce0024003802b01be00345f8807f010a05a400f800505b2004400b800f004633243c687850e621c6c3ad87790066111c0818421121a062c05b80e308e60d1c49580311c3608e413c8c3d003100165688005008100761808014800b024400a801f05b2005c00492e701ba2b74571936f01b21ba404384b1037201a432681288007005402082d9002e000c9738005023612c401d801500820b649738005023612c4006803702150016020801505b2007c001800925ce00840148ae3000a051c0fc8cc90f1a1fac371800d002e01cc5f884650842009c046802d007606040d6811f11260072016c023177623942a58c36804f005416c8041003e000c00492e7004200a400681f919921e143ad86eb20c6009a014c01505b2010400f800300124b9c010800d002e0cb48f680dd096201cc0028465007600dc09a40219882037c1964005802a010400f81f900064b9c00482d90dc633243c687eb000a00e46174005802a010400f81f905b233243c687eb0f122094371800325ce0024319864f0ad615bc002808d00271bac00d4005802a010400f81f905b233243c488250dc6) (q (ReplayFast.packedGroup 2 0x14004800d002a007400c883b00824b9c005802e8033002400690c2801f002400683d48013002429480150082007c004914f002e09f401280230512050c97a807f010a043c00980c280130054020801f06d24b9c0048005003a000c00682d90022003c1b7800700e62fc406f802b21de15940a88651185e) (ReplayFast.packedGroup 1 0x27c00d80410006000483480110dde01aa001c00f001201049738005002a0074001800d0022002c7d88019002e001c2748bf100263ee452f4017802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29446 : (runProg 6 (evenMask 217) (s29446,get4 s29446 0) p29446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h91 h96 h102 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z5018 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R (R (R (R Z5759 u36 36) u38 38) u102 102) u124 124),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z178,Z4174,Z178,Z178⟩,⟨Z1171,(R (R Z5161 u38 38) u102 102),Z1171,Z1171⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6172 u18 18) u82 82),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3194,(R Z7576 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4546 u96 96) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R (R (R Z1442 u84 84) u91 91) u96 96) u124 124),(R (R Z5329 u86 86) u96 96),(R (R (R (R Z1442 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R Z2504 u104 104),(R (R Z6636 u104 104) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3327⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6977 u108 108),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5057 u84 84) u86 86),Z940,Z940⟩,⟨Z2083,(R (R Z5790 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2998,(R (R Z7247 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z225 65),(R Z4240 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u91 91),(R (R Z5205 u84 84) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2330,(R (R Z6200 u18 18) u82 82),Z2330,Z2330⟩,⟨(R Z3227 u118 118),Z7657,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4600 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,(R (R Z5361 u86 86) u124 124),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3413⟩,⟨⟨Z691,Z4891,Z691,Z691⟩,⟨Z1765,(R (R (R (R Z5599 u38 38) u91 91) u96 96) u102 102),Z1765,Z1765⟩,⟨Z2755,(R (R (R Z7050 u18 18) u74 74) u82 82),Z2755,Z2755⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5086 u86 86) u124 124),Z1044,Z1044⟩,⟨(R u106 Z2170 106),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3086,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z272 u38 38),(R Z4294 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1310 u18 18),(R (R Z5247 u84 84) u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2377,(R (R (R Z6225 u18 18) u82 82) u118 118),Z2377,Z2377⟩,⟨(R u127 Z3252 127),Z7682,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4680,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1511,(R (R Z5381 u36 36) u86 86),Z1511,Z1511⟩,⟨(R u113 Z2569 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨(R u15 Z727 15),(R (R Z4935 u84 84) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R (R Z5661 u96 96) u124 124),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,(R (R Z5129 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2211,(R (R Z5964 u18 18) u82 82),Z2211,Z2211⟩,⟨(R u63 Z3139 63),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4434 u38 38) u91 91) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1399,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6348,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7824 u104 104) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z589,Z4764,Z589,Z589⟩,⟨(R Z1549 u96 96),(R (R Z5410 u86 86) u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2635 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3542⟩,⟨⟨(R u79 Z752 79),Z4978,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,(R (R Z5716 u36 36) u96 96),Z1912,Z1912⟩,⟨(R Z2883 u24 24),(R (R (R Z7200 u18 18) u82 82) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R (R Z5023 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),(R Z5764 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4200 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5168,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2295,(R (R Z6182 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3199,Z7639,Z3199,Z3199⟩⟩,⟨⟨Z390,(R Z4560 u36 36),Z390,Z390⟩,⟨Z1447,(R Z5336 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z6655 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3357⟩,⟨⟨(R u79 Z657 79),(R Z4863 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5542 u36 36) u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z7017 u104 104) u108 108),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2107 u42 42),(R (R (R Z5794 u38 38) u102 102) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),(R (R Z7251 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4250 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1287 u91 91),(R (R Z5212 u36 36) u84 84),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2343,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z7662 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z471,(R (R Z4607 u38 38) u102 102),Z471,Z471⟩,⟨Z1499,(R (R Z5365 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3432⟩,⟨⟨Z705,(R Z4911 u36 36),Z705,Z705⟩,⟨(R Z1789 u36 36),(R (R Z5609 u36 36) u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2774 u38 38),(R (R Z7116 u74 74) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3978,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1049,(R (R Z5093 u38 38) u102 102),Z1049,Z1049⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R (R Z5816 u38 38) u102 102) u124 124),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3093,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z294 u86 86),(R Z4310 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1327,(R (R Z5260 u84 84) u96 96),Z1327,Z1327⟩,⟨Z2384,(R (R Z6230 u18 18) u82 82),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z7687 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4716 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1515,Z1515⟩,⟨Z2594,Z6819,Z2594,Z2594⟩,Z3517⟩,⟨⟨(R u15 Z731 15),(R (R Z4941 u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,(R Z5671 u36 36),Z1860,Z1860⟩,⟨(R u127 Z2849 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩⟩,⟨⟨⟨Z141,(R (R Z4086 u38 38) u102 102),Z141,Z141⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5139 u38 38) u96 96) u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2229,(R (R Z6036 u18 18) u82 82),Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4454 u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1403,Z1403⟩,⟨Z2465,(R Z6444 u118 118),Z2465,Z2465⟩,⟨(R u63 Z3274 63),(R Z7829 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z608,(R Z4780 u84 84),Z608,Z608⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5417 u86 86) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R (R Z6906 u18 18) u82 82),Z2652,Z2652⟩,Z3560⟩,⟨⟨(R u79 Z757 79),(R (R Z4993 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2903 88),(R (R Z7217 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5027 u38 38) u102 102) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,(R (R Z5777 u36 36) u124 124),Z2038,Z2038⟩,⟨Z2976,(R (R Z7239 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4210 u84 84) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1235,(R (R Z5194 u84 84) u86 86),Z1235,Z1235⟩,⟨Z2317,(R (R Z6188 u18 18) u82 82),Z2317,Z2317⟩,⟨Z3210,Z7644,Z3210,Z3210⟩⟩,⟨⟨(R Z401 u104 104),(R Z4576 u36 36),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1478,(R (R (R (R Z5343 u38 38) u86 86) u91 91) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6670,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3376⟩,⟨⟨Z669,(R (R Z4870 u38 38) u102 102),Z669,Z669⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5553 u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z980,(R Z5074 u86 86),Z980,Z980⟩,⟨(R u106 Z2113 106),(R (R Z5804 u38 38) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3019 63),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z244,(R (R Z4270 u86 86) u96 96),Z244,Z244⟩,⟨Z1292,(R Z5223 u84 84),Z1292,Z1292⟩,⟨Z2348,(R (R Z6212 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z7670 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4614 u38 38) u102 102) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1503,(R (R Z5372 u86 86) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3456⟩,⟨⟨Z713,Z4920,Z713,Z713⟩,⟨Z1799,(R (R (R Z5615 u36 36) u91 91) u124 124),Z1799,Z1799⟩,⟨(R Z2779 u38 38),(R (R (R Z7165 u74 74) u108 108) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4014 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1069,(R Z5104 u96 96),Z1069,Z1069⟩,⟨Z2189,(R Z5826 u124 124),Z2189,Z2189⟩,⟨Z3097,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4370 u91 91),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u106 Z2393 106),Z6244,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3261 127),(R Z7724 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z574,(R Z4738 u91 91),Z574,Z574⟩,⟨Z1519,(R Z5391 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2610 49),Z6850,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3525⟩,⟨⟨(R u79 Z743 79),(R Z4946 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1868 u108 108),Z5704,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2859,(R (R Z7191 u18 18) u82 82),Z2859,Z2859⟩,Z3725⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4116 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1153 u24 24),(R Z5147 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2237 u108 108),Z6080,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7338 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4470 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,(R (R Z5308 u84 84) u124 124),Z1407,Z1407⟩,⟨Z2471,Z6580,Z2471,Z2471⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4790 u38 38) u86 86) u102 102),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5464 u36 36) u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2665,Z2665⟩,Z3575⟩,⟨⟨(R u15 Z762 15),(R Z5008 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,(R Z5747 u96 96),Z1978,Z1978⟩,⟨(R u49 Z2921 49),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5044,Z922,Z922⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5784 u36 36) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2989 u42 42),(R (R (R Z7243 u18 18) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4218 u38 38) u84 84) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1261,(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),Z1261,Z1261⟩,⟨Z2326,(R (R Z6193 u18 18) u82 82),Z2326,Z2326⟩,⟨Z3222,(R Z7650 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u1 Z426 1),(R Z4588 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,(R (R Z5352 u86 86) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2528 113),(R Z6679 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3395⟩,⟨⟨Z682,(R (R (R Z4874 u38 38) u102 102) u124 124),Z682,Z682⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5558 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R (R (R Z7044 u18 18) u74 74) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5078 u36 36) u86 86),Z1023,Z1023⟩,⟨Z2121,(R (R Z5808 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R (R Z7259 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z258,(R (R (R Z4280 u38 38) u86 86) u102 102),Z258,Z258⟩,⟨Z1300,(R (R (R Z5236 u84 84) u91 91) u96 96),Z1300,Z1300⟩,⟨Z2364,(R (R Z6219 u18 18) u82 82),Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R Z7676 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4628,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1507,(R (R Z5377 u36 36) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3463⟩,⟨⟨(R Z720 u74 74),(R (R Z4927 u36 36) u84 84),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1812,(R Z5639 u91 91),Z1812,Z1812⟩,⟨(R u63 Z2826 63),(R (R Z7177 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),(R Z5123 u91 91),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2197,(R Z5860 u124 124),Z2197,Z2197⟩,⟨(R u63 Z3127 63),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4408,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6283,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z7731,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z581,(R Z4749 u124 124),Z581,Z581⟩,⟨Z1536,(R Z5403 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2624 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3533⟩,⟨⟨(R u79 Z747 79),(R (R Z4957 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R (R Z5712 u36 36) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2871,(R (R (R Z7195 u18 18) u82 82) u104 104),Z2871,Z2871⟩,Z3735⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4146 u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1158 88),(R Z5156 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2248,(R (R (R Z6103 u18 18) u74 74) u82 82),Z2248,Z2248⟩,⟨Z3182,Z7424,Z3182,Z3182⟩⟩,⟨⟨Z366,Z4510,Z366,Z366⟩,⟨Z1411,(R (R Z5325 u86 86) u124 124),Z1411,Z1411⟩,⟨Z2479,Z6608,Z2479,Z2479⟩,Z3321⟩,⟨⟨(R u15 Z621 15),(R (R Z4827 u91 91) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R (R Z5476 u38 38) u102 102),Z1629,Z1629⟩,⟨(R Z2672 u36 36),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3589⟩,⟨⟨(R u15 Z766 15),(R Z5013 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,(R (R (R Z5755 u36 36) u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R (R Z5019 u36 36) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,(R (R (R Z5760 u36 36) u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z180,Z4176,Z180,Z180⟩,⟨Z1181,(R (R Z5162 u38 38) u102 102),Z1181,Z1181⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z6174 u18 18) u82 82),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3195,Z7633,Z3195,Z3195⟩⟩,⟨⟨(R Z379 u24 24),(R Z4550 u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5330 u36 36) u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6647 u104 104) u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3351⟩,⟨⟨(R u79 Z647 79),(R Z4855 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5531,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u84 84),Z6979,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R Z5061 u84 84),Z941,Z941⟩,⟨Z2096,(R (R Z5791 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u106 Z3001 106),(R (R Z7248 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4242 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u91 91),(R (R (R Z5206 u84 84) u86 86) u124 124),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨Z2338,(R (R Z6203 u18 18) u82 82),Z2338,Z2338⟩,⟨(R Z3228 u118 118),(R Z7658 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4604 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R Z5362 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3417⟩,⟨⟨Z692,(R Z4905 u86 86),Z692,Z692⟩,⟨(R Z1786 u36 36),(R (R Z5602 u91 91) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2762,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),Z2762,Z2762⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1045,(R Z5087 u86 86),Z1045,Z1045⟩,⟨(R u106 Z2179 106),(R (R Z5813 u38 38) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3087,(R (R Z7264 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R Z273 u38 38),(R Z4298 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1315,(R Z5257 u84 84),Z1315,Z1315⟩,⟨Z2378,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2378,Z2378⟩,⟨(R u127 Z3253 127),Z7684,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4694,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1512,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2570 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3505⟩,⟨⟨(R u15 Z728 15),(R Z4937 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1847,(R Z5662 u96 96),Z1847,Z1847⟩,⟨(R u127 Z2841 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4070 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,(R Z5136 u124 124),Z1096,Z1096⟩,⟨Z2212,Z6019,Z2212,Z2212⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4436 u38 38) u91 91) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6416,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7826 u104 104) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z590,(R (R Z4768 u84 84) u86 86),Z590,Z590⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5413 u86 86) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3543⟩,⟨⟨(R u79 Z753 79),(R (R Z4980 u91 91) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1917,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1917,Z1917⟩,⟨(R Z2884 u24 24),(R (R Z7201 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5024 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z5766 u36 36) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R (R (R Z7236 u18 18) u82 82) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4202 u84 84) u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5189,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2300,(R (R Z6183 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3200,Z7640,Z3200,Z3200⟩⟩,⟨⟨(R u88 Z391 88),(R Z4566 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1452,(R Z5337 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6656 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3359⟩,⟨⟨(R u79 Z658 79),(R Z4864 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5545 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z7018 u104 104),Z2700,Z2700⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5065 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2108 u42 42),(R (R Z5795 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3011 106),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4256 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1288,Z1288⟩,⟨Z2344,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R Z7665 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z480,(R (R Z4608 u38 38) u102 102),Z480,Z480⟩,⟨Z1500,(R (R Z5367 u86 86) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3434⟩,⟨⟨Z706,(R (R Z4912 u38 38) u102 102),Z706,Z706⟩,⟨Z1796,(R (R Z5611 u36 36) u91 91),Z1796,Z1796⟩,⟨(R Z2776 u38 38),(R (R Z7121 u74 74) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,Z5098,Z1063,Z1063⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5823,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3094,(R (R Z7269 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4334 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z5264 u84 84) u96 96),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u106 Z2386 106),(R (R Z6231 u18 18) u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3257 127),(R (R Z7713 u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4718,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2595 49),(R Z6827 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3521⟩,⟨⟨(R u15 Z732 15),(R (R Z4942 u36 36) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5676 u38 38) u102 102),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R (R Z7187 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩,⟨⟨⟨Z149,(R (R Z4087 u38 38) u102 102),Z149,Z149⟩,⟨Z1129,(R Z5140 u96 96),Z1129,Z1129⟩,⟨Z2230,Z6052,Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4456 u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,(R Z5288 u84 84),Z1404,Z1404⟩,⟨Z2467,(R Z6551 u108 108),Z2467,Z2467⟩,⟨(R u127 Z3292 127),(R Z7831 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4783 u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5419,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,(R (R Z6907 u18 18) u82 82),Z2656,Z2656⟩,Z3561⟩,⟨⟨(R u15 Z759 15),(R (R Z5002 u36 36) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7218 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5028 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,(R Z5779 u36 36),Z2039,Z2039⟩,⟨Z2978,(R (R Z7240 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z194,(R (R Z4211 u84 84) u96 96),Z194,Z194⟩,⟨Z1236,(R (R (R Z5195 u84 84) u86 86) u91 91),Z1236,Z1236⟩,⟨Z2318,(R (R Z6189 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3213,(R Z7645 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z406,(R Z4580 u36 36),Z406,Z406⟩,⟨Z1479,(R (R Z5348 u86 86) u91 91),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6672,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨Z671,(R (R Z4871 u38 38) u102 102),Z671,Z671⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5554 u38 38) u102 102),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R (R Z5075 u86 86) u91 91),Z990,Z990⟩,⟨(R u106 Z2115 106),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3024 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,(R (R Z4274 u36 36) u86 86),Z247,Z247⟩,⟨Z1294,(R (R Z5224 u84 84) u96 96),Z1294,Z1294⟩,⟨Z2351,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1504,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z1504,Z1504⟩,⟨Z2541,(R (R Z6754 u18 18) u82 82),Z2541,Z2541⟩,Z3458⟩,⟨⟨Z717,(R (R Z4921 u84 84) u86 86),Z717,Z717⟩,⟨Z1800,(R (R (R Z5617 u38 38) u91 91) u102 102),Z1800,Z1800⟩,⟨Z2806,(R (R Z7173 u18 18) u82 82),Z2806,Z2806⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4016 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),(R (R Z5106 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2191,Z5828,Z2191,Z2191⟩,⟨Z3124,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4378 u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1355,(R (R Z5269 u36 36) u84 84),Z1355,Z1355⟩,⟨(R Z2398 u102 102),Z6264,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),(R Z7726 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z578,(R Z4740 u96 96),Z578,Z578⟩,⟨Z1520,(R Z5393 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2621 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3527⟩,⟨⟨(R u79 Z744 79),(R Z4948 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5707 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2860,(R (R Z7192 u18 18) u82 82),Z2860,Z2860⟩,Z3726⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4122 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R (R (R Z5148 u36 36) u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2238 u108 108),(R Z6084 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7341 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z349,(R (R Z4478 u38 38) u102 102),Z349,Z349⟩,⟨Z1408,(R (R Z5316 u86 86) u96 96),Z1408,Z1408⟩,⟨Z2472,(R Z6584 u108 108),Z2472,Z2472⟩,Z3317⟩,⟨⟨(R Z616 u108 108),(R Z4795 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5467 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3577⟩,⟨⟨(R u15 Z763 15),(R (R Z5010 u96 96) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1980,(R Z5749 u96 96),Z1980,Z1980⟩,⟨(R u49 Z2929 49),(R (R Z7224 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z5051,Z925,Z925⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5785 u36 36),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2990 u42 42),(R (R Z7244 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4232 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1267,(R (R Z5200 u84 84) u86 86),Z1267,Z1267⟩,⟨Z2327,(R (R Z6194 u18 18) u82 82),Z2327,Z2327⟩,⟨(R Z3224 u118 118),Z7654,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4590 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R (R Z5353 u36 36) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3397⟩,⟨⟨Z688,(R (R Z4875 u38 38) u102 102),Z688,Z688⟩,⟨(R u106 Z1752 106),Z5574,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2744 113),(R (R (R Z7045 u18 18) u74 74) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1025,Z1025⟩,⟨Z2135,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z261,(R Z4282 u86 86),Z261,Z261⟩,⟨Z1301,(R (R (R Z5237 u36 36) u84 84) u91 91),Z1301,Z1301⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6220 u18 18) u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),Z7677,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4634,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1508,(R (R Z5378 u36 36) u86 86),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R (R Z6758 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3464⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4928 u38 38) u84 84) u102 102),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1813,(R (R Z5648 u91 91) u124 124),Z1813,Z1813⟩,⟨Z2829,(R (R Z7178 u18 18) u82 82),Z2829,Z2829⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4058 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,(R (R Z5125 u91 91) u124 124),Z1075,Z1075⟩,⟨Z2198,(R Z5869 u124 124),Z2198,Z2198⟩,⟨(R u63 Z3128 63),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4422 u91 91),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1395,(R (R Z5276 u36 36) u84 84),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6292,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7752 u104 104) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z585,(R Z4751 u84 84),Z585,Z585⟩,⟨Z1545,(R Z5404 u86 86),Z1545,Z1545⟩,⟨(R u113 Z2632 113),Z6880,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨(R u79 Z748 79),(R Z4968 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R (R Z5713 u36 36) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2873,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2873,Z2873⟩,Z3737⟩⟩,⟨⟨⟨Z172,(R (R Z4154 u38 38) u102 102),Z172,Z172⟩,⟨(R u88 Z1159 88),(R (R Z5157 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2249,(R (R (R Z6104 u18 18) u74 74) u82 82),Z2249,Z2249⟩,⟨Z3186,(R Z7427 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4518 u38 38) u96 96) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1412,(R Z5326 u86 86),Z1412,Z1412⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6612 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3323⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4829 u38 38) u91 91) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R (R Z5477 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2673 u36 36),(R (R Z6916 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3591⟩,⟨⟨(R u15 Z767 15),(R Z5015 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1999,(R (R (R Z5756 u36 36) u38 38) u102 102),Z1999,Z1999⟩,⟨(R u113 Z2943 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R Z5020 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2019,(R Z5762 u36 36),Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z182,Z4186,Z182,Z182⟩,⟨(R u88 Z1218 88),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6175 u18 18) u82 82),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3196,Z7637,Z3196,Z3196⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4554 u36 36) u38 38) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),(R (R (R Z5331 u38 38) u86 86) u102 102),(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u49 Z2509 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u79 Z648 79),(R (R Z4857 u96 96) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6981,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5062 u84 84) u96 96),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2104 u42 42),(R (R Z5792 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3008 106),(R (R Z7249 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4246 u84 84) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u91 91),(R (R Z5207 u84 84) u86 86),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z2339,(R (R Z6204 u18 18) u82 82),Z2339,Z2339⟩,⟨(R Z3229 u118 118),Z7659,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4605 u38 38) u102 102),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1496,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R Z6741 u74 74) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨Z694,(R Z4908 u91 91),Z694,Z694⟩,⟨(R Z1787 u36 36),(R (R (R Z5606 u91 91) u96 96) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,(R (R (R Z7052 u18 18) u74 74) u82 82),Z2768,Z2768⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3885,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1046,(R Z5091 u96 96),Z1046,Z1046⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R (R Z5814 u38 38) u102 102) u124 124),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3088,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z275,(R Z4300 u86 86),Z275,Z275⟩,⟨Z1318,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1318,Z1318⟩,⟨(R u106 Z2380 106),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3254 127),(R Z7685 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4696,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1513,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2575 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3510⟩,⟨⟨(R u15 Z729 15),(R Z4938 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1848,(R Z5667 u36 36),Z1848,Z1848⟩,⟨(R u127 Z2846 127),(R (R Z7184 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5137,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2214,(R (R Z6034 u18 18) u82 82),Z2214,Z2214⟩,⟨(R u127 Z3151 127),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4438 u91 91),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6420,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7827 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z591,(R (R Z4773 u84 84) u96 96),Z591,Z591⟩,⟨(R Z1551 u86 86),(R Z5414 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2645,(R (R Z6904 u18 18) u82 82),Z2645,Z2645⟩,Z3553⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4982 u38 38) u91 91) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2885 u24 24),(R (R Z7215 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5025 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5775 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R (R Z7237 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z191 u84 84),(R Z4206 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5190 u124 124),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2301,(R (R Z6184 u18 18) u82 82),Z2301,Z2301⟩,⟨Z3201,(R Z7641 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u88 Z393 88),(R Z4568 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1470,(R Z5339 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6663,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3372⟩,⟨⟨(R u79 Z659 79),(R (R Z4866 u36 36) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5547 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),(R (R (R Z7037 u18 18) u74 74) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,(R Z5069 u84 84),Z978,Z978⟩,⟨(R u106 Z2110 106),(R (R Z5802 u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3013 u124 124),(R (R Z7253 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4258 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,(R Z5218 u84 84),Z1289,Z1289⟩,⟨Z2345,(R (R Z6210 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4610 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1501,(R (R Z5369 u86 86) u96 96),Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3437⟩,⟨⟨Z707,Z4917,Z707,Z707⟩,⟨Z1797,(R (R Z5613 u36 36) u91 91),Z1797,Z1797⟩,⟨(R Z2777 u38 38),(R (R (R Z7153 u74 74) u104 104) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3988 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R Z5100 u124 124),Z1064,Z1064⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5824,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3095,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4336 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R (R Z5266 u84 84) u96 96) u124 124),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u106 Z2387 106),(R (R Z6232 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3259 127),(R Z7714 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4724 u124 124),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1517,(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),Z1517,Z1517⟩,⟨(R u49 Z2597 49),(R Z6832 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3522⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5679 u38 38) u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2852 127),(R (R Z7189 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3722⟩⟩,⟨⟨⟨Z155,(R (R Z4088 u38 38) u102 102),Z155,Z155⟩,⟨Z1148,(R Z5144 u96 96),Z1148,Z1148⟩,⟨Z2235,Z6054,Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4462 u91 91) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1405,(R Z5299 u84 84),Z1405,Z1405⟩,⟨Z2468,Z6572,Z2468,Z2468⟩,⟨(R u127 Z3293 127),(R (R Z7832 u104 104) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4785 u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5454 u36 36) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,(R (R Z6908 u18 18) u82 82),Z2658,Z2658⟩,Z3563⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z1923,Z1923⟩,⟨Z2912,(R (R Z7219 u18 18) u82 82),Z2912,Z2912⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5030,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,(R Z5782 u36 36),Z2040,Z2040⟩,⟨(R Z2986 u42 42),(R (R (R Z7241 u18 18) u82 82) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4214 u36 36) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1259,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1259,Z1259⟩,⟨Z2319,(R (R Z6190 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3216,(R Z7647 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4582 u36 36) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,(R (R (R Z5350 u86 86) u91 91) u124 124),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R Z6675 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3393⟩,⟨⟨Z676,(R (R Z4872 u38 38) u102 102),Z676,Z676⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5555 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z7042 u18 18) u74 74) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z995 u24 24),(R Z5076 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z5806 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3025 63),(R (R Z7257 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z249,(R (R Z4276 u36 36) u86 86),Z249,Z249⟩,⟨Z1295,(R (R Z5225 u36 36) u84 84),Z1295,Z1295⟩,⟨Z2352,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z7672 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4618 u38 38) u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1505,(R (R Z5374 u36 36) u86 86),Z1505,Z1505⟩,⟨(R u49 Z2542 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3460⟩,⟨⟨(R Z718 u74 74),(R (R Z4924 u84 84) u91 91),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1808,(R (R (R Z5621 u38 38) u91 91) u102 102),Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R (R Z7175 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1071 u86 86),(R (R Z5116 u91 91) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2192,Z5853,Z2192,Z2192⟩,⟨(R u63 Z3125 63),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z300,Z4390,Z300,Z300⟩,⟨Z1364,(R (R Z5271 u36 36) u84 84),Z1364,Z1364⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3264,(R Z7728 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z579,(R (R Z4742 u38 38) u102 102),Z579,Z579⟩,⟨Z1532,(R (R Z5395 u86 86) u124 124),Z1532,Z1532⟩,⟨(R u113 Z2622 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3528⟩,⟨⟨(R u79 Z745 79),(R (R Z4950 u86 86) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2862,(R (R Z7193 u18 18) u82 82),Z2862,Z2862⟩,Z3729⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4126 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1155,(R Z5152 u36 36),Z1155,Z1155⟩,⟨(R Z2240 u108 108),Z6100,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7351 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨Z1409,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1409,Z1409⟩,⟨Z2477,Z6591,Z2477,Z2477⟩,Z3318⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4798 u86 86),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1627 u24 24),(R Z5469 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2670 u36 36),(R (R Z6913 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3578⟩,⟨⟨(R u15 Z764 15),(R Z5011 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1981,(R (R Z5752 u96 96) u124 124),Z1981,Z1981⟩,⟨(R u49 Z2930 49),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z5052 u124 124),Z926,Z926⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5786 u36 36) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2991 u42 42),(R (R Z7245 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4234 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1268,(R (R Z5202 u84 84) u86 86),Z1268,Z1268⟩,⟨Z2328,(R (R Z6195 u18 18) u82 82),Z2328,Z2328⟩,⟨(R Z3225 u118 118),(R Z7655 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4592 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6688 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3399⟩,⟨⟨Z689,Z4877,Z689,Z689⟩,⟨(R u106 Z1753 106),(R (R Z5587 u91 91) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2745 113),(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,(R Z5082 u86 86),Z1027,Z1027⟩,⟨(R u106 Z2167 106),(R (R Z5810 u38 38) u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3068 u91 91) u124 124),(R (R Z7261 u18 18) u82 82),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4284 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1304,(R (R (R (R Z5238 u38 38) u84 84) u91 91) u102 102),Z1304,Z1304⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6223 u18 18) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R Z7678 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4636,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1509,(R (R Z5379 u36 36) u86 86),Z1509,Z1509⟩,⟨(R u49 Z2547 49),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨(R Z723 u74 74),(R Z4929 u84 84),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1814,(R (R Z5653 u36 36) u96 96),Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R (R Z7179 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1084,(R Z5127 u96 96),Z1084,Z1084⟩,⟨Z2199,Z5918,Z2199,Z2199⟩,⟨(R u63 Z3137 63),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4426 u91 91) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1396,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6302,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7753 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z586,(R Z4757 u96 96),Z586,Z586⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5406 u86 86) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),(R (R (R Z6884 u18 18) u74 74) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3538⟩,⟨⟨(R u79 Z750 79),(R (R Z4970 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R (R Z5714 u36 36) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z7198 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3739⟩⟩,⟨⟨⟨Z174,(R (R Z4156 u38 38) u102 102),Z174,Z174⟩,⟨(R u88 Z1161 88),(R (R Z5159 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2252,(R Z6159 u74 74),Z2252,Z2252⟩,⟨Z3188,Z7431,Z3188,Z3188⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1413,(R (R Z5327 u86 86) u91 91),Z1413,Z1413⟩,⟨(R (R Z2502 u104 104) u108 108),Z6628,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3324⟩,⟨⟨(R u15 Z634 15),(R (R Z4836 u91 91) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z5509 u91 91),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2679,Z6972,Z2679,Z2679⟩,Z3593⟩,⟨⟨(R u15 Z768 15),(R Z5016 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2002,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z791 79),(R (R Z5021 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2024 u104 104),(R Z5763 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z185,(R (R Z4190 u84 84) u86 86),Z185,Z185⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5164 u38 38) u102 102),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z6176 u18 18) u82 82),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3197,(R Z7638 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4556 u36 36) u38 38) u102 102),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z5334 u86 86),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2510 49),(R Z6652 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3353⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4859 u36 36) u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5541 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6985 u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z965 u84 84) u91 91),(R (R Z5063 u36 36) u84 84),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R Z2105 u42 42),(R (R Z5793 u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3009,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4248 u84 84) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R (R Z5211 u84 84) u96 96),Z1286,Z1286⟩,⟨Z2342,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3232 63),Z7661,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z462,(R (R Z4606 u38 38) u102 102),Z462,Z462⟩,⟨Z1497,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3420⟩,⟨⟨Z695,(R Z4910 u96 96),Z695,Z695⟩,⟨(R Z1788 u36 36),(R (R (R (R Z5608 u36 36) u38 38) u91 91) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2771,(R Z7107 u74 74),Z2771,Z2771⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1048,(R Z5092 u36 36),Z1048,Z1048⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z5815 u38 38) u102 102),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3091,(R (R Z7266 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z284,(R Z4304 u86 86),Z284,Z284⟩,⟨Z1321,(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),Z1321,Z1321⟩,⟨(R u106 Z2381 106),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3255 127),Z7686,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4712,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1514,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1514,Z1514⟩,⟨(R (R Z2593 u82 82) u118 118),Z6818,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3512⟩,⟨⟨(R u15 Z730 15),(R (R Z4939 u86 86) u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1854,(R Z5668 u36 36),Z1854,Z1854⟩,⟨(R u127 Z2847 127),(R (R Z7185 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3706⟩⟩,⟨⟨⟨Z139,(R (R Z4085 u38 38) u102 102),Z139,Z139⟩,⟨(R Z1100 u24 24),(R (R Z5138 u36 36) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2215,(R (R Z6035 u18 18) u82 82),Z2215,Z2215⟩,⟨(R u127 Z3152 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4450 u91 91),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1402,(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124),Z1402,Z1402⟩,⟨Z2454,(R Z6424 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R (R Z7828 u104 104) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z599,(R (R (R Z4775 u38 38) u84 84) u102 102),Z599,Z599⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5415 u86 86) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2647,(R (R Z6905 u18 18) u82 82),Z2647,Z2647⟩,Z3559⟩,⟨⟨(R u79 Z755 79),(R (R Z4989 u91 91) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2892 88),(R (R Z7216 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3820,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5026 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z5776 u36 36),Z2029,Z2029⟩,⟨Z2966,(R (R Z7238 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4209 u84 84) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5192 u124 124),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2314,(R (R Z6186 u18 18) u82 82),Z2314,Z2314⟩,⟨Z3203,Z7642,Z3203,Z3203⟩⟩,⟨⟨(R u88 Z396 88),(R Z4574 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1471,(R (R (R Z5341 u86 86) u91 91) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R Z6668 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3375⟩,⟨⟨(R u79 Z660 79),(R (R Z4868 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z5548 u36 36),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R (R (R Z7038 u18 18) u74 74) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R Z5072 u84 84),Z979,Z979⟩,⟨(R u106 Z2112 106),(R (R Z5803 u38 38) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R (R Z7254 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4262 u86 86) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,(R (R Z5222 u84 84) u91 91),Z1291,Z1291⟩,⟨Z2347,(R (R Z6211 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z7669 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4612 u38 38) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1502,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1502,Z1502⟩,⟨(R u113 Z2539 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3452⟩,⟨⟨Z711,(R Z4919 u124 124),Z711,Z711⟩,⟨Z1798,(R (R Z5614 u36 36) u91 91),Z1798,Z1798⟩,⟨(R Z2778 u38 38),(R (R Z7154 u74 74) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4012 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,Z5103,Z1065,Z1065⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5825,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3096,(R (R Z7271 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4356,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5267 u84 84) u96 96),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2390,Z6236,Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z7715 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z565,(R Z4734 u84 84),Z565,Z565⟩,⟨Z1518,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2598 49),(R Z6837 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨(R u79 Z742 79),(R Z4944 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1867 u104 104),(R Z5700 u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2855,(R (R Z7190 u18 18) u82 82),Z2855,Z2855⟩,Z3724⟩⟩,⟨⟨⟨Z158,Z4108,Z158,Z158⟩,⟨(R Z1151 u24 24),(R (R Z5146 u96 96) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2236 u108 108),(R Z6076 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4466 u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1406,(R (R Z5301 u84 84) u124 124),Z1406,Z1406⟩,⟨Z2469,(R Z6576 u104 104),Z2469,Z2469⟩,⟨(R u127 Z3298 127),(R Z7852 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4788 u86 86) u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2662,(R (R Z6909 u18 18) u82 82),Z2662,Z2662⟩,Z3572⟩,⟨⟨(R u15 Z761 15),(R Z5006 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5034 u124 124),Z917,Z917⟩,⟨Z2050,(R Z5783 u36 36),Z2050,Z2050⟩,⟨(R Z2988 u42 42),(R (R Z7242 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4216 u36 36) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1260,Z1260⟩,⟨Z2321,(R (R Z6191 u18 18) u82 82),Z2321,Z2321⟩,⟨Z3219,Z7649,Z3219,Z3219⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4584 u36 36) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,(R (R Z5351 u86 86) u91 91),Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R Z6676 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3394⟩,⟨⟨Z678,(R (R Z4873 u38 38) u102 102),Z678,Z678⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5557 u38 38) u102 102) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5077 u86 86) u96 96),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u106 Z2119 106),(R (R Z5807 u38 38) u102 102),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z255,(R (R (R Z4278 u38 38) u86 86) u102 102),Z255,Z255⟩,⟨Z1298,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1298,Z1298⟩,⟨Z2358,(R (R Z6218 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z7675,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z512,(R (R Z4620 u38 38) u102 102),Z512,Z512⟩,⟨Z1506,(R (R Z5376 u36 36) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2543 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3462⟩,⟨⟨(R Z719 u74 74),(R (R Z4926 u84 84) u96 96),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1810,(R (R (R (R Z5623 u38 38) u91 91) u102 102) u124 124),Z1810,Z1810⟩,⟨(R u63 Z2815 63),(R (R Z7176 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5118 u38 38) u91 91) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2193,Z5857,Z2193,Z2193⟩,⟨(R u63 Z3126 63),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4406,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R (R Z5273 u36 36) u84 84),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6276 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7730 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z580,Z4747,Z580,Z580⟩,⟨Z1533,(R Z5396 u86 86),Z1533,Z1533⟩,⟨(R u113 Z2623 113),(R Z6868 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3531⟩,⟨⟨(R u79 Z746 79),(R Z4951 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R (R Z5709 u36 36) u96 96),Z1871,Z1871⟩,⟨Z2865,(R (R Z7194 u18 18) u82 82),Z2865,Z2865⟩,Z3732⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4138 u91 91),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u88 Z1156 88),(R Z5153 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2241,(R (R (R Z6102 u18 18) u74 74) u82 82),Z2241,Z2241⟩,⟨Z3177,(R (R Z7378 u104 104) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z357,Z4500,Z357,Z357⟩,⟨Z1410,(R Z5323 u86 86),Z1410,Z1410⟩,⟨Z2478,Z6600,Z2478,Z2478⟩,Z3320⟩,⟨⟨Z618,(R (R Z4804 u38 38) u102 102),Z618,Z618⟩,⟨(R Z1628 u24 24),(R (R Z5473 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u36 36),(R (R Z6914 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3579⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5012 u36 36) u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1983,(R (R (R Z5753 u36 36) u38 38) u102 102),Z1983,Z1983⟩,⟨(R u49 Z2932 49),(R (R Z7226 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z5054 u124 124),Z935,Z935⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5788 u36 36) u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u106 Z2997 106),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4238 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1280,(R (R Z5204 u84 84) u86 86),Z1280,Z1280⟩,⟨Z2329,(R (R Z6196 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3226,Z7656,Z3226,Z3226⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4598 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R Z5359 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R Z6712 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3412⟩,⟨⟨Z690,Z4890,Z690,Z690⟩,⟨(R Z1761 u102 102),(R (R (R Z5598 u36 36) u91 91) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2750 u118 118),(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5084 u86 86),Z1032,Z1032⟩,⟨(R u106 Z2168 106),(R (R Z5811 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3085,(R (R Z7262 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z270 u38 38),(R Z4290 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1307,(R (R (R Z5245 u84 84) u91 91) u124 124),Z1307,Z1307⟩,⟨(R u106 Z2375 106),(R (R Z6224 u18 18) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3251 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4678,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R (R (R Z5380 u36 36) u86 86) u124 124),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3467⟩,⟨⟨(R u15 Z726 15),(R Z4933 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R (R Z7180 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4066,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1085,(R Z5128 u36 36),Z1085,Z1085⟩,⟨Z2210,(R (R Z5961 u18 18) u82 82),Z2210,Z2210⟩,⟨(R u63 Z3138 63),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4430 u36 36) u91 91),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1398,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6332 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7777 u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z588,(R (R Z4759 u38 38) u102 102),Z588,Z588⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5407 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),(R (R Z6894 u74 74) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨(R u79 Z751 79),Z4976,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1911,Z1911⟩,⟨(R Z2882 u24 24),(R (R Z7199 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3741⟩⟩,⟨⟨⟨Z176,Z4170,Z176,Z176⟩,⟨(R u88 Z1162 88),(R (R Z5160 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2261,(R (R Z6170 u18 18) u82 82),Z2261,Z2261⟩,⟨Z3192,Z7433,Z3192,Z3192⟩⟩,⟨⟨(R Z377 u24 24),(R Z4538 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1414,(R Z5328 u86 86),Z1414,Z1414⟩,⟨(R Z2503 u108 108),(R Z6632 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3325⟩,⟨⟨(R u79 Z645 79),(R (R Z4840 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5510 u91 91) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2685,(R Z6975 u104 104),Z2685,Z2685⟩,Z3595⟩,⟨⟨(R u79 Z785 79),(R Z5017 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2003,(R (R (R Z5758 u36 36) u38 38) u102 102),Z2003,Z2003⟩,⟨(R u113 Z2947 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29446 ok29446)
