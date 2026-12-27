import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s37005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 1099000916571226162) (lf 57349)) (node (lf 1400995) (lf 1135012670153392192) (lf 6789167521225479897124) (lf 1400995)) (node (lf 8634058124478226456770) (lf 1080949679992438812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1675407239156768868) (lf 864791190456238134) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 22541666230281) (lf 107212047712272) (lf 1004418179181199434) (lf 22541666230281)) (node (lf 33538124898341) (lf 7600761199080276983824) (lf 1044926379994873894) (lf 33538124898341)) (node (lf 121510733439179) (lf 13690568744) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 119860458618970) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 82814444134824463330082835) (lf 981874339434151964) (lf 7305658325498614562824) (lf 82814444134824463330082835)) (node (lf 828761849185206420) (lf 927820693847523344) (lf 8560280139982768406578) (lf 828761849185206420)) (node (lf 1990851) (lf 119854821228584) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 909801897895477256) (lf 3440913) (lf 3440913))) (node (node (lf 51129237069845) (lf 112163273687086) (lf 6789149498030877360148) (lf 51129237069845)) (node (lf 35738221912093) (lf 864791188308672536) (lf 9003056064037875679324) (lf 35738221912093)) (node (lf 68726792478765) (lf 131948912312364) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359035) (lf 1004411579561197604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335429) (lf 3244397) (lf 1099000916973879352) (lf 1335429)) (node (lf 30239724216359) (lf 113260637192270) (lf 7453313358275015016484) (lf 30239724216359)) (node (lf 100949364644899552838074382) (lf 1135006072613863452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781943) (lf 918839889582620730) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 1080953530431176720) (lf 1098993770618060882) (lf 1269899)) (node (lf 11142328850567594819598) (lf 1134986279256391696) (lf 9002812842170206535722) (lf 11142328850567594819598)) (node (lf 1567320846489067610) (lf 13691682856) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105591) (lf 1135020364117311566) (lf 2105591) (lf 2105591))) (node (node (lf 1243008891726479364) (lf 105564055535656) (lf 801715505026449416) (lf 1243008891726479364)) (node (lf 135802102669463) (lf 85764591550488) (lf 891813888537444408) (lf 135802102669463)) (node (lf 16443547813) (lf 12080300076) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 738671709124853780) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 119859855130714) (lf 801722102096216084) (lf 270363)) (node (lf 11806492703664705601592) (lf 105559559241752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110620845065368920025317422) (lf 1135019267961356334) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195205) (lf 1099000915631702052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 7248535612) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 131948912312355) (lf 90167201792036) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 864776898415689756) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332443) (lf 1135009369001230394) (lf 8255332443) (lf 8255332443))) (node (node (lf 918820095555354756) (lf 107214597963800) (lf 134148204101727) (lf 918820095555354756)) (node (lf 131954281660560) (lf 864790094165835792) (lf 945849385739649066) (lf 131954281660560)) (node (lf 778331) (lf 981886979388424232) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 131949449314400) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 13087703084) (lf 1044909887320457224) (lf 12282159239)) (node (lf 35737953443865) (lf 102258474024984) (lf 108858899480636) (lf 35737953443865)) (node (lf 16040911015) (lf 927843783054671916) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 122605479165972) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 1080963977066709046) (lf 990873288056471572) (lf 1319055)) (node (lf 178125514752004) (lf 119853210615832) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584194665) (lf 112163072409664) (lf 7584194665) (lf 7584194665)) (node (lf 3178833) (lf 91266713640998) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 7248314431) (lf 9597689991)) (node (lf 25841543503883) (lf 837748699420622864) (lf 801731997163995174) (lf 25841543503883)) (node (lf 2007189) (lf 1080949679992782876) (lf 2007189) (lf 2007189)) (node (lf 68727732084797) (lf 1080969471739166784) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11745222791) (lf 89620667007004) (lf 6272631650169745866760) (lf 11745222791)) (node (lf 102816619585683) (lf 7600896307069098344464) (lf 97861098766386) (lf 102816619585683)) (node (lf 942187) (lf 13690994728) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 860277697908342792) (lf 3219847) (lf 3219847))) (node (node (lf 3959644179) (lf 131952334995500) (lf 1044909887589253128) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 119852807585816) (lf 111057922768964) (lf 94905178124558541550600218)) (node (lf 16175145189) (lf 131955086458924) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 860278799299035172) (lf 3359023) (lf 3359023))) (node (node (lf 2214797329) (lf 102265521111098) (lf 9002956945263654748180) (lf 2214797329)) (node (lf 15637995657) (lf 927827290380107804) (lf 15637995657) (lf 15637995657)) (node (lf 16577896691) (lf 113261778239566) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 93465736896554) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3342691) (lf 122607895085112) (lf 548869)) (node (lf 55528357437477) (lf 13691805782) (lf 7453250307880231714852) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 7084333436405832597532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549861) (lf 112162400632886) (lf 16980549861) (lf 16980549861))) (node (node (lf 9740061028098481635332) (lf 878297594512916496) (lf 111057922941002) (lf 9740061028098481635332)) (node (lf 1351112876580225060) (lf 8855139796094808195088) (lf 1044926379994939430) (lf 1351112876580225060)) (node (lf 120410684874907) (lf 6442811432) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 138552156323936) (lf 1056891) (lf 1056891))) (node (node (lf 14161191059) (lf 1080953531236483100) (lf 747672312182259720) (lf 14161191059)) (node (lf 1098979476296204436) (lf 9298086833846011674640) (lf 9003056040948131495986) (lf 1098979476296204436)) (node (lf 7315726437) (lf 138546787385384) (lf 7315726437) (lf 7315726437)) (node (lf 3490067) (lf 1004418174752014344) (lf 3490067) (lf 3490067))) (node (node (lf 10478020867438799962132) (lf 107214061436974) (lf 747678909252026388) (lf 10478020867438799962132)) (node (lf 11658900736126696767532) (lf 100062001020952) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 110016824881924623630630956) (lf 1135039055815114796) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506491) (lf 945846088077295652) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3211631) (lf 122608834625596) (lf 1335431)) (node (lf 56628540203047) (lf 113260637388878) (lf 9002839860469435924516) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 7084387479601361141788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077753) (lf 864793391090106426) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 1134996725959720976) (lf 1044957723861254236) (lf 13624270987)) (node (lf 11745419407) (lf 112159850070032) (lf 7453313361573549899818) (lf 11745419407)) (node (lf 16980353243) (lf 12080578600) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 119853210615894) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 5771911208) (lf 828737102790721544) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 837755296490422296) (lf 990893080339775544) (lf 7010591510958326464662)) (node (lf 7986815079) (lf 12080578604) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 860280997248581652) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 12080930936) (lf 9002812830075578630164) (lf 221207)) (node (lf 12953526433) (lf 113263388508184) (lf 12953526433) (lf 12953526433)) (node (lf 16175194287) (lf 95665565466670) (lf 16175194287) (lf 16175194287)) (node (lf 3342661) (lf 1004403883113906214) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 122608834625604) (lf 11074084997)) (node (lf 31338833174537) (lf 13087211616) (lf 909817291930681380) (lf 31338833174537)) (node (lf 12470512453668770955282) (lf 981896879422521372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599019) (lf 112163071721536) (lf 16980599019) (lf 16980599019))) (node (node (lf 112160656195716) (lf 13691543576) (lf 6272559592575707807752) (lf 112160656195716)) (node (lf 32439284424723) (lf 981883684477681680) (lf 1098971775351947306) (lf 32439284424723)) (node (lf 1827023) (lf 1135009369000722472) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 105012488036360) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143619751945) (lf 105564055535660) (lf 990866690986770440) (lf 18143619751945)) (node (lf 106115288719541) (lf 5771690008) (lf 111057922768956) (lf 106115288719541)) (node (lf 9076870068535266164902) (lf 1135009369000722476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 945860935041040404) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 878307492936286266) (lf 990873288056537108) (lf 1269903)) (node (lf 1630279) (lf 8053850136) (lf 1630279) (lf 1630279)) (node (lf 17248952553) (lf 1135012671294242880) (lf 17248952553) (lf 17248952553)) (node (lf 3293521) (lf 1004403883382341674) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 134153237332036) (lf 11208351879)) (node (lf 58827831894059) (lf 981863889643962384) (lf 828753594928267302) (lf 58827831894059)) (node (lf 12618104422856248672326) (lf 9298140883638609985564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366109) (lf 981897982155374670) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 98966986522652) (lf 738665110243147784) (lf 1187857)) (node (lf 8929061900174174208146) (lf 9297996761853464100880) (lf 97863783120946) (lf 8929061900174174208146)) (node (lf 1892581) (lf 113255469662248) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 860280996443275272) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 138546786959395) (lf 6272631656766815633428) (lf 10537361555)) (node (lf 138001260044443) (lf 138546786959384) (lf 1098993765584617540) (lf 138001260044443)) (node (lf 7315742795) (lf 981897974504865836) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 1004396186398179364) (lf 3506479) (lf 3506479))) (node (node (lf 6509830161) (lf 112163072270400) (lf 9003056024455457079316) (lf 6509830161)) (node (lf 50033081278475) (lf 1080949679992406044) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 138550545711190) (lf 16577880243) (lf 16577880243)) (node (lf 3539291) (lf 1004403883919212594) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 945860937456959544) (lf 155659)) (node (lf 10773348923200854310916) (lf 13690994755) (lf 801730897652367396) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 864790094971142172) (lf 5302214727) (lf 5302214727)) (node (lf 1135041812513980596) (lf 9298086854736732602422) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1138699) (lf 864780748316999696) (lf 1004423677276291154) (lf 1138699)) (node (lf 1433647) (lf 98965710503952) (lf 909818391442309158) (lf 1433647)) (node (lf 9224371956933029675162) (lf 112161863352360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 981897974504931406) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 765686707470549000) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 981863890047156240) (lf 990893079265771576) (lf 93696104730989123407855654)) (node (lf 7852630117) (lf 837765192095219756) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 1044957718224109576) (lf 3293461) (lf 3293461))) (node (node (lf 10478164998020038606868) (lf 1135002774548742190) (lf 765693304540315668) (lf 10478164998020038606868)) (node (lf 516151) (lf 112162668757016) (lf 516151) (lf 516151)) (node (lf 13429788193594314358828) (lf 98967724146734) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375425) (lf 1004423674189283364) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3441009) (lf 122609640030268) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 10939531350) (lf 945846087204700196) (lf 88859811120685952352403462)) (node (lf 7583948817) (lf 8855274910680699322396) (lf 7583948817) (lf 7583948817)) (node (lf 13872496543863466164280) (lf 8855364999165921312826) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537279627) (lf 10939072536) (lf 1099000919389798492) (lf 10537279627)) (node (lf 8781505959233624260750) (lf 79171280011280) (lf 828755797172748330) (lf 8781505959233624260750)) (node (lf 139103053766813) (lf 112162400288808) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 138546787385430) (lf 2023663) (lf 2023663))) (node (node (lf 12147925125) (lf 13087014952) (lf 8560117987306438590472) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 981870486713761816) (lf 1098979471933669432) (lf 9076653868811560468630)) (node (lf 7986798663) (lf 927841584031383596) (lf 7986798663) (lf 7986798663)) (node (lf 3473695) (lf 860288693830090772) (lf 3473695) (lf 3473695))) (node (node (lf 188431) (lf 837769597188259894) (lf 8117396136133673811988) (lf 188431)) (node (lf 565315) (lf 131955086458904) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 837769598329110582) (lf 16040911023) (lf 16040911023)) (node (lf 3260743) (lf 122606687125542) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3506553) (lf 115461539381316) (lf 1105927)) (node (lf 57728185999397) (lf 1135039058432458864) (lf 990882085223497764) (lf 57728185999397)) (node (lf 1810643) (lf 1135019266753396764) (lf 1810643) (lf 1810643)) (node (lf 16846315707) (lf 927847082797678656) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723147) (lf 10939531288) (lf 666607516205088776) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 1135006071808557072) (lf 8560280135584721895466) (lf 11289920813158002606098)) (node (lf 843877) (lf 981890277923356712) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 122607895044152) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428900450345598996) (lf 113260637044780) (lf 891787500258377736) (lf 10330428900450345598996)) (node (lf 12886417590) (lf 8053391384) (lf 1098993765584617532) (lf 12886417590)) (node (lf 66527500738601) (lf 105559559241772) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506473) (lf 1044940126843371540) (lf 3506473) (lf 3506473))) (node (node (lf 1826967) (lf 927848738104918074) (lf 8117459186528457113620) (lf 1826967)) (node (lf 12027664488512300269574) (lf 138546787581976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255348851) (lf 13691682912) (lf 8255348851) (lf 8255348851)) (node (lf 3277139) (lf 122606955561002) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 945864779774967878) (lf 13356032135)) (node (lf 102816082649227) (lf 1134986279256260624) (lf 8117396146029278461990) (lf 102816082649227)) (node (lf 1794139) (lf 1080949680529866780) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 1135020369486250062) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1187977) (lf 837759151358033948) (lf 8117306057544056471560) (lf 1187977)) (node (lf 134702591025331) (lf 9298023783451228373008) (lf 990889780730953778) (lf 134702591025331)) (node (lf 1876131) (lf 113257751363624) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 1004403881100640264) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 98967724777518) (lf 738671707312914452) (lf 12550627475)) (node (lf 1126004372998013082) (lf 105565196386328) (lf 127550597431364) (lf 1126004372998013082)) (node (lf 7181262891) (lf 1135020364117164076) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 1004403882979688484) (lf 3277107) (lf 3277107))) (node (node (lf 12953329809) (lf 107215269314624) (lf 747687702123823140) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 98966515843100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 1135026964945403994) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3318163) (lf 1004411580500721714) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 1044957721445335096) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 138552156323875) (lf 9002812838871671652388) (lf 125355399856260)) (node (lf 5302181903) (lf 981883685282988060) (lf 5302181903) (lf 5302181903)) (node (lf 7986896983) (lf 100063611977782) (lf 7986896983) (lf 7986896983))) (node (node (lf 5033385995) (lf 89619862044688) (lf 115461539594322) (lf 5033385995)) (node (lf 61026049777679) (lf 981863889644093456) (lf 1098969576329019430) (lf 61026049777679)) (node (lf 68725987057755) (lf 95665565057064) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 8855419053356566134862) (lf 974943) (lf 974943))) (node (node (lf 15944596496403) (lf 107214061027368) (lf 8560054936911655288840) (lf 15944596496403)) (node (lf 101717107957911) (lf 1134986279256850448) (lf 990893079265837112) (lf 101717107957911)) (node (lf 7852564517) (lf 1135002771930857516) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 1098983321566609416) (lf 3424537) (lf 3424537))) (node (node (lf 10805813397) (lf 13691682979) (lf 8560054943508725055508) (lf 10805813397)) (node (lf 1564855) (lf 1135009369000722456) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 9298023799943902789678) (lf 7584211023) (lf 7584211023)) (node (lf 3506497) (lf 90167202013220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 127556167467068) (lf 1409359877)) (node (lf 819750800901554310) (lf 119859854442586) (lf 1098968476816998436) (lf 819750800901554310)) (node (lf 184725470298128) (lf 7600923335263932383260) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389615731) (lf 9298140900131284402234) (lf 8389615731) (lf 8389615731))) (node (node (lf 13758505093) (lf 95668450738200) (lf 1099005865245966440) (lf 13758505093)) (node (lf 16174817425) (lf 810743600102359056) (lf 990885382684377130) (lf 16174817425)) (node (lf 139103053652125) (lf 100063611633704) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958079) (lf 119854821277786) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 138549404860456) (lf 891787497708158984) (lf 5838675991)) (node (lf 66524816023607) (lf 1134992876326060056) (lf 127550328700988) (lf 66524816023607)) (node (lf 16577798375) (lf 100063611633708) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 105013293056020) (lf 3195173) (lf 3195173))) (node (node (lf 778255) (lf 107214598225974) (lf 81368424349716) (lf 778255)) (node (lf 1630403) (lf 1080977167783411736) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 112162669756474) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195211) (lf 1004423674323501094) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 122610311200836) (lf 2617368583)) (node (lf 10920940896786378440740) (lf 79167521751056) (lf 6789167522324991524902) (lf 10920940896786378440740)) (node (lf 14832787605) (lf 8855364982673246896156) (lf 14832787605) (lf 14832787605)) (node (lf 9298289549712696230074) (lf 9298140903429819285568) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 138549404860440) (lf 8559955857719852957704) (lf 11745239183)) (node (lf 100617462112403) (lf 819734305072136208) (lf 1098971775352274986) (lf 100617462112403)) (node (lf 876647) (lf 1135012667535654952) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 127558314950719) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269787) (lf 119857706909740) (lf 9002956938666584981512) (lf 1269787)) (node (lf 33539064422427) (lf 102258474057752) (lf 1099005860212703292) (lf 33539064422427)) (node (lf 13282196222757368004648) (lf 113263388508204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309867) (lf 122605479493652) (lf 3309867) (lf 3309867))) (node (node (lf 2214830105) (lf 981891933633462330) (lf 909808495837659156) (lf 2214830105)) (node (lf 13893165191) (lf 819740897712603164) (lf 13893165191) (lf 13893165191)) (node (lf 7986896947) (lf 113261777961038) (lf 7986896947) (lf 7986896947)) (node (lf 3424599) (lf 990896932791222314) (lf 3424599) (lf 3424599)))) (node (node (node (lf 22541666164743) (lf 107212047581200) (lf 1044957722384859206) (lf 22541666164743)) (node (lf 1053944579064422562) (lf 810733704497561616) (lf 91264028999718) (lf 1053944579064422562)) (node (lf 67626072694811) (lf 12079956008) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792886373586534460) (lf 13691191382) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1812111379) (lf 112163273539612) (lf 6272640657369000624136) (lf 1812111379)) (node (lf 101716973625493) (lf 112159850496016) (lf 9002902918560800620594) (lf 101716973625493)) (node (lf 1892515) (lf 131948912230440) (lf 1892515) (lf 1892515)) (node (lf 3440907) (lf 122604673794056) (lf 3440907) (lf 3440907))) (node (node (lf 14698373275) (lf 878304193596047406) (lf 738671709997269012) (lf 14698373275)) (node (lf 68723839311931) (lf 12080381976) (lf 9003056054142271029322) (lf 68723839311931)) (node (lf 16846250155) (lf 119853210615852) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 105014366863396) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 107215269396544) (lf 8117315080136474017828) (lf 352291)) (node (lf 129207314784459) (lf 927827290380140572) (lf 129207314784459) (lf 129207314784459)) (node (lf 13724936103172250681444) (lf 131953475911792) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3473761) (lf 1044957721042681906) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 105015708975160) (lf 90117)) (node (lf 1466531) (lf 1135014321366990912) (lf 765702100633337892) (lf 1466531)) (node (lf 8043708269824413548682) (lf 85769960390684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980549875) (lf 864791192066850870) (lf 16980549875) (lf 16980549875))) (node (node (lf 79790579942186610048679940) (lf 89619861700624) (lf 1004423676739420234) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 702640712478588944) (lf 91266713354278) (lf 59926403964965)) (node (lf 138003542139083) (lf 113254932512808) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946140) (lf 1135026966556016730) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 7453232278088559411208) (lf 10134659219)) (node (lf 1098979476296319140) (lf 927820694518611984) (lf 990889781804892210) (lf 1098979476296319140)) (node (lf 1990819) (lf 1135026961187029032) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 1004413776705437704) (lf 3457297) (lf 3457297))) (node (node (lf 33537319477269) (lf 981880387217866798) (lf 747678906030800916) (lf 33537319477269)) (node (lf 68723839311917) (lf 112162400288792) (lf 1098999263142969436) (lf 68723839311917)) (node (lf 62129722662957) (lf 8053850156) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391803) (lf 909817291058266148) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597573) (lf 3260781) (lf 12818350140) (lf 1597573)) (node (lf 30239321546759) (lf 113262784675918) (lf 8117396144929766834212) (lf 30239321546759)) (node (lf 1071978770998051014) (lf 7084369465202851627036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 135805928259766) (lf 7600923351756606799930) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1400971) (lf 1080971122617221136) (lf 1098993765584724050) (lf 1400971)) (node (lf 11745452199) (lf 98965710536720) (lf 828755793951522858) (lf 11745452199)) (node (lf 1567305453124927516) (lf 113261777895464) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105583) (lf 1080977168320561230) (lf 2105583) (lf 2105583))) (node (node (lf 1243008891927830532) (lf 107215269134376) (lf 801715507710803976) (lf 1243008891927830532)) (node (lf 100617327796375) (lf 85764859985944) (lf 8560235107285029503032) (lf 100617327796375)) (node (lf 134155989721252) (lf 119858847760428) (lf 134155989721252) (lf 134155989721252)) (node (lf 3440925) (lf 1004392886789505044) (lf 3440925) (lf 3440925))) (node (node (lf 270359) (lf 12080930912) (lf 8117369114535909539860) (lf 270359)) (node (lf 96718788228421268288241696) (lf 1080969471201902616) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194347) (lf 927837188803641390) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 1004396186532397094) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 14966161468) (lf 4630814725)) (node (lf 31338833174565) (lf 131952334995552) (lf 1098968476817063972) (lf 31338833174565)) (node (lf 12470512453668972421186) (lf 9298023790048298139676) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255266875) (lf 927853686309896256) (lf 8255266875) (lf 8255266875))) (node (node (lf 112159850840196) (lf 102265520603160) (lf 134155384815724) (lf 112159850840196)) (node (lf 131954281660560) (lf 112162266808336) (lf 990885382684442666) (lf 131954281660560)) (node (lf 778327) (lf 102261024309288) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 1135039055815114848) (lf 8658067569) (lf 8658067569))) (node (node (lf 100065692762246) (lf 100066497314860) (lf 74774038937608) (lf 100065692762246)) (node (lf 66524816023593) (lf 105557411561496) (lf 1098987168514752572) (lf 66524816023593)) (node (lf 16577781959) (lf 102261024309292) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 891794096455729172) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 1135007172595253302) (lf 1044916484390223892) (lf 1564833)) (node (lf 1459221259480481796) (lf 1080983764853276696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8657969261) (lf 927847088434823232) (lf 8657969261) (lf 8657969261)) (node (lf 3211601) (lf 122606687453222) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 12818677828) (lf 10134560903)) (node (lf 32438613270539) (lf 864770297587499024) (lf 801731997700866086) (lf 32438613270539)) (node (lf 134155184259220) (lf 1134992876326535196) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727732019261) (lf 9298239982621621616704) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13892706439) (lf 107212853051420) (lf 6567779555349635563528) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 8043618164838932889616) (lf 945853783786094642) (lf 6863008549520194945170)) (node (lf 876611) (lf 131955086458920) (lf 876611) (lf 876611)) (node (lf 3252619) (lf 738665112055087112) (lf 3252619) (lf 3252619))) (node (node (lf 3959644171) (lf 131954482479148) (lf 9003056017858387312648) (lf 3959644171)) (node (lf 102816351084699) (lf 6442811416) (lf 1098989367538040900) (lf 102816351084699)) (node (lf 131957033582820) (lf 13691191340) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408175) (lf 1004393987374891044) (lf 3408175) (lf 3408175))) (node (node (lf 4362346521) (lf 107214866939962) (lf 8560280123490093989908) (lf 4362346521)) (node (lf 1908873) (lf 85767678656540) (lf 1908873) (lf 1908873)) (node (lf 16846332147) (lf 1135020367875637326) (lf 16846332147) (lf 16846332147)) (node (lf 3391835) (lf 122606955888682) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 90119) (lf 3424615) (lf 1004411580903374904) (lf 90119)) (node (lf 10773348923201055662114) (lf 119860459233370) (lf 8117333094534983532580) (lf 10773348923201055662114)) (node (lf 14832738507) (lf 7600842270470639566876) (lf 14832738507) (lf 14832738507)) (node (lf 139104664461493) (lf 112162400829494) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9740061028098951421958) (lf 98966986424336) (lf 122609103372362) (lf 9740061028098951421958)) (node (lf 11068532865973856059428) (lf 702640714760290320) (lf 91266713419814) (lf 11068532865973856059428)) (node (lf 138003407790235) (lf 131948911886376) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 131955086524528) (lf 1056887) (lf 1056887))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 9002758780282980319240) (lf 12013723795)) (node (lf 1499191) (lf 79171280355344) (lf 1098976173398786098) (lf 1499191)) (node (lf 7852597349) (lf 131949449314344) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 990866691188293640) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875818004) (lf 1080959579020197934) (lf 9002758786880050085908) (lf 10478164982626875818004)) (node (lf 1564735) (lf 100063611633688) (lf 1564735) (lf 1564735)) (node (lf 13429734148749317144620) (lf 138546787581996) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522875) (lf 1004418176631062564) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3285391) (lf 122609103093820) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1135020366734786638) (lf 90164517371940) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 918836589034422300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515496) (lf 9298023806540972556346) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11476885643) (lf 1135014318145765392) (lf 120953527566399) (lf 11476885643)) (node (lf 16040452263) (lf 927820693310373904) (lf 7748461266753439596586) (lf 16040452263)) (node (lf 14832853149) (lf 138550545711144) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 1080983764853276758) (lf 2056431) (lf 2056431))) (node (node (lf 99516339626117) (lf 119857706909736) (lf 7305739390291907379208) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 864776894657298456) (lf 9003002001051137835064) (lf 9076653869361651925158)) (node (lf 7047274567) (lf 138550545711148) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 1004396185324437524) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 13087703160) (lf 828743699323617300) (lf 221199)) (node (lf 17248559289) (lf 13690912792) (lf 17248559289) (lf 17248559289)) (node (lf 16040943823) (lf 1135002771931267118) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 105014501015590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 3424633) (lf 111055641018431) (lf 1220741)) (node (lf 57728185999399) (lf 138549404860512) (lf 9002920925262728740900) (lf 57728185999399)) (node (lf 16309248211) (lf 112160655802396) (lf 16309248211) (lf 16309248211)) (node (lf 16980599003) (lf 1080976073640771648) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 13691805720) (lf 6567707497755597504520) (lf 1171471)) (node (lf 63225878470707) (lf 98965710962704) (lf 891806191956049962) (lf 63225878470707)) (node (lf 8657838173) (lf 112163071459368) (lf 8657838173) (lf 8657838173)) (node (lf 8658034785) (lf 122606552866852) (lf 8658034785) (lf 8658034785))) (node (node (lf 31338296188949) (lf 107215269134380) (lf 1044909887320522760) (lf 31338296188949)) (node (lf 105565532897460) (lf 119852807553048) (lf 1098989367538040892) (lf 105565532897460)) (node (lf 1908841) (lf 112163071459372) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 1004418175557320724) (lf 3375401) (lf 3375401))) (node (node (lf 1564827) (lf 112162669617210) (lf 1044916484390289428) (lf 1564827)) (node (lf 56630687948871) (lf 138546787385368) (lf 56630687948871) (lf 56630687948871)) (node (lf 140753663541480) (lf 113263389343822) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342673) (lf 105014769451050) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 134148203995204) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 79171279847440) (lf 828753595465138214) (lf 90068884478223274941366282)) (node (lf 12617996332616565440534) (lf 1080949679992864796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329366077) (lf 113263388655694) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140973577) (lf 107214464581660) (lf 7305649318299359805448) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 918839886764048400) (lf 1098976173398392882) (lf 8929061901273685835922)) (node (lf 1925349) (lf 981897974504865832) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1004396184519131144) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 138549404860460) (lf 6567779561946705330196) (lf 10537361547)) (node (lf 855786745484361882) (lf 112161863352344) (lf 1044956066809086020) (lf 855786745484361882)) (node (lf 7315742763) (lf 113256140750892) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 860285396368900132) (lf 3522863) (lf 3522863))) (node (node (lf 6510092321) (lf 112163273834560) (lf 1098959680724369428) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 85769960357916) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 119858847809626) (lf 16846315731) (lf 16846315731)) (node (lf 3244381) (lf 122607492366386) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 548875) (lf 3211625) (lf 1004418177973239864) (lf 548875)) (node (lf 125906229436549) (lf 13691805792) (lf 7748434241857140441124) (lf 125906229436549)) (node (lf 7449731147) (lf 112162266906652) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 100062001283126) (lf 2023543) (lf 2023543))) (node (node (lf 2885804043) (lf 878307490117713936) (lf 1044950575089516626) (lf 2885804043)) (node (lf 25841409253391) (lf 864770297587630096) (lf 8560280133385698639910) (lf 25841409253391)) (node (lf 9224371956933029609626) (lf 927837185984806952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 113256140816462) (lf 1007727) (lf 1007727))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 765686708007419912) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 9298140877041540218896) (lf 1044936275599523896) (lf 93696104730989123407855638)) (node (lf 7315693637) (lf 864786790262095916) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 105012488142856) (lf 3326229) (lf 3326229))) (node (node (lf 10478164998020239958036) (lf 1135014320159031342) (lf 765693305077186580) (lf 10478164998020239958036)) (node (lf 516143) (lf 102261024309272) (lf 516143) (lf 516143)) (node (lf 1957999) (lf 98967724425262) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 1044940127917113380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3457393) (lf 120952655151164) (lf 1597587)) (node (lf 100617059360903) (lf 13087014998) (lf 990882084149493796) (lf 100617059360903)) (node (lf 7584096273) (lf 837755300651417628) (lf 7584096273) (lf 7584096273)) (node (lf 13872528070710259417144) (lf 927843785873408058) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13758505099) (lf 13086556184) (lf 127556167499880) (lf 13758505099)) (node (lf 12953444497) (lf 1080943082922672144) (lf 93463052255274) (lf 12953444497)) (node (lf 16980353229) (lf 100061329932328) (lf 16980353229) (lf 16980353229)) (node (lf 2023647) (lf 131949449314390) (lf 2023647) (lf 2023647))) (node (node (lf 810733704834072708) (lf 131952334995496) (lf 828737105475076104) (lf 810733704834072708)) (node (lf 1515577) (lf 85768349646872) (lf 108856349327420) (lf 1515577)) (node (lf 6912794663) (lf 100061329932332) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 828743701672427540) (lf 3490079) (lf 3490079))) (node (node (lf 516119) (lf 864791194952532022) (lf 8560117993903508357140) (lf 516119)) (node (lf 581699) (lf 13691191320) (lf 581699) (lf 581699)) (node (lf 16040714415) (lf 864791196093382710) (lf 16040714415) (lf 16040714415)) (node (lf 3293511) (lf 1004411579695415334) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 115455096930372) (lf 1006706695)) (node (lf 57727112224777) (lf 1135039060579942512) (lf 1044925280752042020) (lf 57727112224777)) (node (lf 2007251) (lf 927827290917290012) (lf 2007251) (lf 2007251)) (node (lf 16846250203) (lf 927847084408291392) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723143) (lf 13087014936) (lf 7453151213295266594824) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 7084369458605781860368) (lf 990885383758381098) (lf 11289920815357025861650)) (node (lf 876645) (lf 105559559241768) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 14965833791) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428896601853558792) (lf 113262784528428) (lf 909801898767892488) (lf 10330428896601853558792)) (node (lf 12886417588) (lf 138546786926616) (lf 1044956066809086012) (lf 12886417588)) (node (lf 66528037642281) (lf 1080969471201902636) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522857) (lf 1044957719029415956) (lf 3522857) (lf 3522857))) (node (node (lf 1826959) (lf 102265520832570) (lf 891794097328144404) (lf 1826959)) (node (lf 12027736546106338197510) (lf 85764860084252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679251) (lf 131955087016048) (lf 7852679251) (lf 7852679251)) (node (lf 3293523) (lf 1004411579963850794) (lf 3293523) (lf 3293523)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 1004418178912763974) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 702640709391581200) (lf 8560118003799113007142) (lf 129205167055019)) (node (lf 51133398278219) (lf 9298239962830412316700) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 119860458373206) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 878304192388087836) (lf 8560027915313891016712) (lf 1319057)) (node (lf 99517816152213) (lf 927853683088670736) (lf 1044932977064706098) (lf 99517816152213)) (node (lf 1925351) (lf 1135020364117164072) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 74771019038728) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 819750800632234030) (lf 7453223277486374420500) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 13691682840) (lf 1099005860212703300) (lf 9224227823600260169882)) (node (lf 16040943819) (lf 6443155500) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 90164181827620) (lf 3309875) (lf 3309875))) (node (node (lf 105563922071696) (lf 981890282822516800) (lf 747687702660694052) (lf 105563922071696)) (node (lf 120410416455883) (lf 837755296490553372) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 131953475846240) (lf 2007157) (lf 2007157)) (node (lf 3375457) (lf 1004418177570586674) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 105015709368376) (lf 1106053)) (node (lf 1026919682161262724) (lf 138552156905596) (lf 828752495416639524) (lf 1026919682161262724)) (node (lf 61028197556295) (lf 98966516269084) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798679) (lf 1135007169977778230) (lf 7986798679) (lf 7986798679))) (node (node (lf 5033517067) (lf 79171279937552) (lf 115455969452114) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 79171279978512) (lf 6789203553321033809962) (lf 11142112669538808283150)) (node (lf 53332555816989) (lf 100067638165544) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 981897976518230094) (lf 909407) (lf 909407))) (node (node (lf 15944596496389) (lf 12080930856) (lf 765686710691774472) (lf 15944596496389)) (node (lf 135802102669491) (lf 1080943083460100112) (lf 1044936275599589432) (lf 135802102669491)) (node (lf 6778560549) (lf 105565196386348) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 1098953083654496264) (lf 3473689) (lf 3473689))) (node (node (lf 14832378013) (lf 13691805876) (lf 765693307761541140) (lf 14832378013)) (node (lf 1564847) (lf 112163071459352) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 927853685101936686) (lf 7584210991) (lf 7584210991)) (node (lf 3522881) (lf 122606553235492) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 127558314950716) (lf 2483101701)) (node (lf 1035927981531652258) (lf 1080983768276009050) (lf 891802890871013412) (lf 1035927981531652258)) (node (lf 184725470445584) (lf 8043645193033766928412) (lf 184725470445584) (lf 184725470445584)) (node (lf 8389615723) (lf 102262635233338) (lf 8389615723) (lf 8389615723))) (node (node (lf 13758603409) (lf 107214061027352) (lf 1099005860212703327) (lf 13758603409)) (node (lf 12886327440) (lf 918829991159250960) (lf 1044928579018129450) (lf 12886327440)) (node (lf 1135028616763637916) (lf 1135007169977434152) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1827007) (lf 1080983765390327898) (lf 1827007) (lf 1827007))) (node (node (lf 5838659591) (lf 95668450738220) (lf 909801896486076424) (lf 5838659591)) (node (lf 31339772715033) (lf 2953117720) (lf 7248314428) (lf 31339772715033)) (node (lf 15638257863) (lf 1135007169977434156) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 81370236289044) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 981884785264377910) (lf 891794094777925652) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 113257751363608) (lf 1663171) (lf 1663171)) (node (lf 7584211053) (lf 102266661765178) (lf 7584211053) (lf 7584211053)) (node (lf 3244363) (lf 1044926379995160614) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 127556167467076) (lf 4764852231)) (node (lf 10920940896786378440712) (lf 79167790186512) (lf 765703200144965670) (lf 10920940896786378440712)) (node (lf 16443400341) (lf 9298086840443081441308) (lf 16443400341) (lf 16443400341)) (node (lf 2072701) (lf 1080969471202164800) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 138551552344088) (lf 666607518889443336) (lf 13892722831)) (node (lf 133602945179827) (lf 9297978747454954586128) (lf 828760191998033970) (lf 133602945179827)) (node (lf 942183) (lf 113263388508200) (lf 942183) (lf 942183)) (node (lf 141304157569216) (lf 860268901815189512) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1946378251) (lf 119859854393388) (lf 8560280116893024223240) (lf 1946378251)) (node (lf 67624059232299) (lf 105557411594264) (lf 134148204101692) (lf 67624059232299)) (node (lf 13282196226605860044840) (lf 13690912812) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375405) (lf 1098983322371915796) (lf 3375405) (lf 3375405))) (node (node (lf 2214830097) (lf 102265520914490) (lf 9002920916466635718676) (lf 2214830097)) (node (lf 1035941177349128326) (lf 837755296490520604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255332435) (lf 981897980544761934) (lf 8255332435) (lf 8255332435)) (node (lf 3473751) (lf 1004423674591936554) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13745036271621) (lf 734172510832263184) (lf 122608834936902) (lf 13745036271621)) (node (lf 1053937981793255562) (lf 6862891436130552741904) (lf 891803990382575654) (lf 1053937981793255562)) (node (lf 104576584825608357357961290) (lf 100059182366760) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719069) (lf 138552156323926) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 6789149491433807593480) (lf 3422724115)) (node (lf 134702591025317) (lf 1080976070419546128) (lf 9002920932959310135346) (lf 134702591025317)) (node (lf 1990891) (lf 138546787303464) (lf 1990891) (lf 1990891)) (node (lf 3457291) (lf 105012487815176) (lf 3457291) (lf 3457291))) (node (node (lf 8043618171440365453450) (lf 864786796906020910) (lf 9002749779680795328532) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 131953475846168) (lf 1098989367538319434) (lf 33539064438813)) (node (lf 15772246187) (lf 1080983764853276716) (lf 15772246187) (lf 15772246187)) (node (lf 3473719) (lf 90166329376804) (lf 3473719) (lf 3473719))) (node (node (lf 417827) (lf 1080969474624847936) (lf 8560036937906308562980) (lf 417827)) (node (lf 120410282221707) (lf 85767678689308) (lf 120410282221707) (lf 120410282221707)) (node (lf 1675407239156768882) (lf 138550545711224) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3490145) (lf 97863783407666) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 122607895019576) (lf 155653)) (node (lf 1351717) (lf 113263389204558) (lf 765702101170208804) (lf 1351717)) (node (lf 8634004080183119200394) (lf 1134992876326191132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664576181) (lf 9298023804341949300790) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9739988966106397196292) (lf 107212047745040) (lf 1044946171204460618) (lf 9739988966106397196292)) (node (lf 59927477723179) (lf 8043483056850111528976) (lf 1098969576328626214) (lf 59927477723179)) (node (lf 121510733373595) (lf 5771722792) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000128732) (lf 131955086458976) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10403094675) (lf 89620667432988) (lf 8117315064743311228936) (lf 10403094675)) (node (lf 1098979476296319124) (lf 8855364976076177129488) (lf 9003001997752602951730) (lf 1098979476296319124)) (node (lf 8929278100447367282850) (lf 131948912312360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 945860934235734024) (lf 3490065) (lf 3490065))) (node (node (lf 51129505521685) (lf 981891932828155950) (lf 747678906567671828) (lf 51129505521685)) (node (lf 68723839311901) (lf 927841584031383576) (lf 1099005860212736104) (lf 68723839311901)) (node (lf 68727060930605) (lf 138546787385388) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440955) (lf 1004413778584485924) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3309933) (lf 6375899196) (lf 1138823)) (node (lf 56628540153895) (lf 1080977167783411747) (lf 8560118002699601379364) (lf 56628540153895)) (node (lf 999912930287337614) (lf 819740899860201500) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440393833) (lf 864793389479493690) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1663115) (lf 89619862323216) (lf 1099000918718709842) (lf 1663115)) (node (lf 11745452175) (lf 837748699420786704) (lf 828755794488393770) (lf 11745452175)) (node (lf 1567320846287716380) (lf 12080381992) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105567) (lf 9298239990318203011150) (lf 2105567) (lf 2105567))) (node (node (lf 99516339626131) (lf 13691543592) (lf 9002812823478508863496) (lf 99516339626131)) (node (lf 135801968418983) (lf 98966515712024) (lf 945857084065988664) (lf 135801968418983)) (node (lf 1892455) (lf 12080381996) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 747678908379611156) (lf 3473693) (lf 3473693))) (node (node (lf 270351) (lf 13087703136) (lf 8560090972305744085012) (lf 270351)) (node (lf 11806492703664705601568) (lf 105561169854488) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194343) (lf 9298086850338686091310) (lf 16175194343) (lf 16175194343)) (node (lf 3260741) (lf 1004400584578973734) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122437) (lf 3342709) (lf 134153237332028) (lf 1122437)) (node (lf 22542605918217) (lf 131954482479200) (lf 891802893421166628) (lf 22542605918217)) (node (lf 12470404365078690807826) (lf 927853683893977116) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255135803) (lf 112163071639616) (lf 8255135803) (lf 8255135803))) (node (node (lf 112160656195722) (lf 107214866432024) (lf 6051198663690790535176) (lf 112160656195722)) (node (lf 16107700368) (lf 927840488949137424) (lf 1044928579018194986) (lf 16107700368)) (node (lf 778319) (lf 1080966172666970152) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 138546787582048) (lf 8658067553) (lf 8658067553))) (node (node (lf 13745439023113) (lf 102265520603180) (lf 1098953083654209544) (lf 13745439023113)) (node (lf 66524816023577) (lf 13690535960) (lf 990902974870536252) (lf 66524816023577)) (node (lf 16577781927) (lf 1080966172666970156) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 1004411578487455764) (lf 3260711) (lf 3260711))) (node (node (lf 1826977) (lf 1135014320695902262) (lf 81371108704276) (lf 1826977)) (node (lf 1459221259480481796) (lf 1135026961187029016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242088) (lf 105565196648512) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244369) (lf 1098969576328912934) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 7248535620) (lf 11208302727)) (node (lf 58827831877675) (lf 112159849906192) (lf 801732000385220646) (lf 58827831877675)) (node (lf 65426781003847) (lf 8855419025868775440412) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558125) (lf 1135012667536113728) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892968591) (lf 783715955829489692) (lf 6789140484234552836104) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 837748701971038224) (lf 990889780730888242) (lf 8929061901273753084066)) (node (lf 876579) (lf 13691191336) (lf 876579) (lf 876579)) (node (lf 3260675) (lf 1004392885984198664) (lf 3260675) (lf 3260675))) (node (node (lf 6107127819) (lf 10939727916) (lf 1098953083654602760) (lf 6107127819)) (node (lf 138001260109995) (lf 131948911886360) (lf 1044950569250865220) (lf 138001260109995)) (node (lf 1925227) (lf 138552156323884) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 765702100834664484) (lf 3440943) (lf 3440943))) (node (node (lf 6509830169) (lf 1135009371618508858) (lf 990873289130475540) (lf 6509830169)) (node (lf 15570878600) (lf 981870486713860124) (lf 15570878600) (lf 15570878600)) (node (lf 16443662515) (lf 12080382038) (lf 16443662515) (lf 16443662515)) (node (lf 3440987) (lf 1099000916034355242) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3506535) (lf 1004413779926663224) (lf 155655)) (node (lf 88255274378863047984037892) (lf 13690994723) (lf 8560054952304818077732) (lf 88255274378863047984037892)) (node (lf 14765629642) (lf 783712103512260636) (lf 14765629642) (lf 14765629642)) (node (lf 16980549813) (lf 927841584568451126) (lf 16980549813) (lf 16980549813))) (node (node (lf 9740061028098951421956) (lf 819744752043212816) (lf 1098989367538212938) (lf 9740061028098951421956)) (node (lf 1351139265865949226) (lf 9297861653864642740240) (lf 1098969576328691750) (lf 1351139265865949226)) (node (lf 9224371956933029675210) (lf 8053424168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 1135039061183922288) (lf 1056879) (lf 1056879))) (node (node (lf 14161207443) (lf 89620667629596) (lf 6567806576947399835656) (lf 14161207443)) (node (lf 31339772796967) (lf 1080943082923016208) (lf 101159633649720) (lf 31339772796967)) (node (lf 7047258181) (lf 1135039055815114792) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 1004423672310235144) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 95668451344430) (lf 6567806583544469602324) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1135007169977434136) (lf 532543) (lf 532543)) (node (lf 13429788193594314407980) (lf 837768498414829614) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277117) (lf 990896932388569124) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1204363) (lf 3375473) (lf 115461539381308) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1135020368882270286) (lf 891802890870947876) (lf 88859811084653856798556166)) (node (lf 7584096335) (lf 7600896313666168111132) (lf 7584096335) (lf 7584096335)) (node (lf 113643749955258445950943288) (lf 1080976073238118458) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624369291) (lf 89620666875928) (lf 120953527591004) (lf 13624369291)) (node (lf 131403384971431) (lf 79170608922640) (lf 8117396148228301717546) (lf 131403384971431)) (node (lf 139103053766861) (lf 837769590141796392) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 131948912312406) (lf 2056415) (lf 2056415))) (node (node (lf 10537312389) (lf 119859854393384) (lf 7453313342881852227592) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 112160655245336) (lf 1044936275868319800) (lf 9076653869361651925142)) (node (lf 7047274535) (lf 837769590141796396) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 801722103908155412) (lf 3408159) (lf 3408159))) (node (node (lf 516123) (lf 138550546030716) (lf 828743699860488212) (lf 516123)) (node (lf 1153027620231119008) (lf 119860458373144) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 1080959576134516782) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 122606687060006) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3449251) (lf 111057050353732) (lf 1351813)) (node (lf 57727112241161) (lf 138551552344160) (lf 945846088949710884) (lf 57727112241161)) (node (lf 14698569875) (lf 1080976071224852508) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 112163071918144) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 113260637044760) (lf 6789068426640514777096) (lf 3154255887)) (node (lf 11289668611578869858322) (lf 1080962876280012816) (lf 909820590465564714) (lf 11289668611578869858322)) (node (lf 6510321697) (lf 927847081589604392) (lf 6510321697) (lf 6510321697)) (node (lf 8658034753) (lf 105014367084580) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 13691543596) (lf 74774039003144) (lf 31337759285257)) (node (lf 105565532897460) (lf 6442778648) (lf 990907372917112892) (lf 105565532897460)) (node (lf 66528037642343) (lf 927847081589604396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424553) (lf 990873288056496148) (lf 3424553) (lf 3424553))) (node (node (lf 1826971) (lf 112163273785402) (lf 81371108769812) (lf 1826971)) (node (lf 56630687883271) (lf 131949449314328) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990771) (lf 13691682902) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 122606955495466) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 134155384815684) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 1080943082922508304) (lf 7453313359374526644262) (lf 90068884532266470469812234)) (node (lf 12618104422856248672278) (lf 85769960816668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329235005) (lf 1080977173957705806) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1224996691971784712) (lf 819744752848519196) (lf 7453223270889304653832) (lf 1224996691971784712)) (node (lf 101716973740197) (lf 864770299735310352) (lf 909824986230325298) (lf 101716973740197)) (node (lf 1990885) (lf 113256140750888) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1004400582565707784) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 138546787147820) (lf 6789140490831622602772) (lf 12550643867)) (node (lf 1126004372998078634) (lf 95663954444312) (lf 120953527566404) (lf 1126004372998078634)) (node (lf 7449960523) (lf 1080977167783411756) (lf 7449960523) (lf 7449960523)) (node (lf 3162419) (lf 1004400584444756004) (lf 3162419) (lf 3162419))) (node (node (lf 10805813393) (lf 927847087293972544) (lf 6272640672762163413028) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 1134992876326158364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 1080983769416859738) (lf 16846315699) (lf 16846315699)) (node (lf 3277149) (lf 105015306387506) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3228009) (lf 1004423675531460664) (lf 286739)) (node (lf 98967120789636) (lf 131955086876784) (lf 8560090981101837107236) (lf 98967120789636)) (node (lf 5302214671) (lf 927840489754443804) (lf 5302214671) (lf 5302214671)) (node (lf 8121147479) (lf 1080963973643943990) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033287691) (lf 927831143100301328) (lf 1044950569250971730) (lf 5033287691)) (node (lf 61026049810471) (lf 112159850037264) (lf 1044926380263669798) (lf 61026049810471)) (node (lf 9224371956382669815962) (lf 95663954444328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 1135020364117229646) (lf 1007711) (lf 1007711))) (node (node (lf 7748434236364146507923) (lf 10939105320) (lf 7305676339897124077576) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1080943082923098128) (lf 101162318004280) (lf 93696104730989123407757334)) (node (lf 7315693605) (lf 112161863352364) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 74774039224328) (lf 3375385) (lf 3375385))) (node (node (lf 10537361557) (lf 102266662314042) (lf 7453250299084138692628) (lf 10537361557)) (node (lf 1581247) (lf 1080966172666970136) (lf 1581247) (lf 1581247)) (node (lf 7584211051) (lf 9297978763947629002798) (lf 7584211051) (lf 7584211051)) (node (lf 3440961) (lf 1044957720103157796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 122610311200828) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 138551552344150) (lf 1044925280483246116) (lf 127005875364007)) (node (lf 184725470445646) (lf 9297996768450533867548) (lf 184725470445646) (lf 184725470445646)) (node (lf 13872528070710125199416) (lf 9298086856935755857978) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13758603403) (lf 10939105304) (lf 127550597431391) (lf 13758603403)) (node (lf 16174817455) (lf 79172890624016) (lf 891806189405831210) (lf 16174817455)) (node (lf 14832738461) (lf 100062001020968) (lf 14832738461) (lf 14832738461)) (node (lf 2023615) (lf 1135039055815114838) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 10939727912) (lf 9002839845076273135624) (lf 1237015)) (node (lf 35737953558569) (lf 1080949679992307736) (lf 111055641018428) (lf 35737953558569)) (node (lf 108203214782563847118569510) (lf 100062001020972) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522847) (lf 1004403881905946644) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 927841589735833654) (lf 828743702544842772) (lf 778263)) (node (lf 614467) (lf 138552156323864) (lf 614467) (lf 614467)) (node (lf 8855513644349823500462) (lf 100067638509622) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342663) (lf 1004413778718703654) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 122609640030276) (lf 2617319431)) (node (lf 57728185999369) (lf 138551552344184) (lf 9003056033251550101540) (lf 57728185999369)) (node (lf 1728661) (lf 8043708243428550230044) (lf 1728661) (lf 1728661)) (node (lf 16846250171) (lf 9298086860234290741312) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 131954482479128) (lf 7748299118475156291592) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 819734302790434832) (lf 9003001993354556440618) (lf 92487031319406406267060242)) (node (lf 942181) (lf 1080969471201902632) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 12818571332) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330428900450345598984) (lf 10939449388) (lf 9002920909869565952008) (lf 10330428900450345598984)) (node (lf 1531963) (lf 12079955992) (lf 120953527566396) (lf 1531963)) (node (lf 13282196226605860044900) (lf 105561169854508) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 105013293449236) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 107214866661434) (lf 8117477200926966628372) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 783712100156768284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679219) (lf 13691682936) (lf 7852679219) (lf 7852679219)) (node (lf 3359063) (lf 909820589593149482) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 95668450910254) (lf 990900776048754758) (lf 1122313)) (node (lf 129205167022219) (lf 702640709660016656) (lf 828753598149492774) (lf 129205167022219)) (node (lf 67626206978131) (lf 1134992876326813724) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658288700) (lf 13690994774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 864780749122306076) (lf 738665112927502344) (lf 1204243)) (node (lf 134702322573477) (lf 112159850414096) (lf 97863783186482) (lf 134702322573477)) (node (lf 1990887) (lf 119852807929896) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 105012487749640) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 878301994572759086) (lf 8117306064141126238228) (lf 12550627467)) (node (lf 35738222026797) (lf 113261777895448) (lf 134148204101700) (lf 35738222026797)) (node (lf 16040943787) (lf 131948912230444) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 105014366797860) (lf 3326259) (lf 3326259))) (node (node (lf 303139) (lf 981891934036115520) (lf 7305658340891777351716) (lf 303139)) (node (lf 129206509478091) (lf 864776894657429532) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867123) (lf 12080578656) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408225) (lf 1004423675128807474) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 122607895412792) (lf 1138821)) (node (lf 1026919682161262724) (lf 113260637110350) (lf 828752495953510436) (lf 1026919682161262724)) (node (lf 43435743043599) (lf 1080962877085319196) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 1080963974181027894) (lf 7986667575) (lf 7986667575))) (node (node (lf 9814001136677396004875) (lf 89619862126608) (lf 122609640243282) (lf 9814001136677396004875)) (node (lf 11142328850567594852390) (lf 1080943082922639376) (lf 801734196187250730) (lf 11142328850567594852390)) (node (lf 68725718605853) (lf 102266661453864) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 9298140911126400680014) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1243008891927830546) (lf 100066497314856) (lf 9002776794681489833992) (lf 1243008891927830546)) (node (lf 101717107859607) (lf 9298239956233342550032) (lf 101162318069816) (lf 101717107859607)) (node (lf 16443580645) (lf 13691682860) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 1099000913752653832) (lf 3490073) (lf 3490073))) (node (node (lf 14832345237) (lf 12080930902) (lf 9002776801278559600660) (lf 14832345237)) (node (lf 1581121) (lf 927847081589604376) (lf 1581121) (lf 1581121)) (node (lf 7449960527) (lf 112161863680046) (lf 7449960527) (lf 7449960527)) (node (lf 3547567) (lf 1098983323445657636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 7248273468) (lf 4630585349)) (node (lf 1035923583015338118) (lf 119859854639194) (lf 909817289648930852) (lf 1035923583015338118)) (node (lf 1728595) (lf 864776896805077020) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 1135009369001033786) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758603397) (lf 12080930840) (lf 1099005867393450088) (lf 13758603397)) (node (lf 16107700398) (lf 9297942718657935556624) (lf 93465736609834) (lf 16107700398)) (node (lf 1826911) (lf 112162668757032) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 9298239996915272777818) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 107214061027372) (lf 945830694041911304) (lf 5838921751)) (node (lf 66524279136297) (lf 12079923224) (lf 134148203774012) (lf 66524279136297)) (node (lf 15638257831) (lf 864793387331960876) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 122605479100436) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 981891933365026870) (lf 909808493555843092) (lf 1319067)) (node (lf 1728707) (lf 1135020364117164056) (lf 1728707) (lf 1728707)) (node (lf 7584211049) (lf 102266661961786) (lf 7584211049) (lf 7584211049)) (node (lf 3293515) (lf 1044957720237375526) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 127550328922180) (lf 4764917767)) (node (lf 1400875) (lf 98965710372880) (lf 8560054953404329705510) (lf 1400875)) (node (lf 2007261) (lf 981870486714236956) (lf 2007261) (lf 2007261)) (node (lf 68727732084845) (lf 105561170116672) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745222795) (lf 89620666974236) (lf 9002677715489687502856) (lf 11745222795)) (node (lf 102816485367955) (lf 7084387473004291375120) (lf 828760195219259442) (lf 102816485367955)) (node (lf 843843) (lf 13690912808) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 1004384089891045384) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 10939531308) (lf 990866692060708872) (lf 3959660571)) (node (lf 67623924949035) (lf 13690568728) (lf 108858899480644) (lf 67623924949035)) (node (lf 13282196226605860028456) (lf 119860458373164) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391789) (lf 1098959680724262932) (lf 3391789) (lf 3391789))) (node (node (lf 4362346525) (lf 107214866743354) (lf 8117513229723985657876) (lf 4362346525)) (node (lf 1908935) (lf 864776894657396764) (lf 1908935) (lf 1908935)) (node (lf 8255332403) (lf 113261778042958) (lf 8255332403) (lf 8255332403)) (node (lf 3490135) (lf 1044940128319766570) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541129293829) (lf 878287698908119056) (lf 1098987168514957382) (lf 22541129293829)) (node (lf 1053944578863022218) (lf 7084252365015470014480) (lf 909818389160493094) (lf 1053944578863022218)) (node (lf 104576584825608357357961242) (lf 102258474057768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 119860458422362) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 747672308961034248) (lf 5570207763)) (node (lf 134702591025301) (lf 112159850692624) (lf 8560235103986494619698) (lf 134702591025301)) (node (lf 1925315) (lf 119853210615848) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 122604673859592) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 878307492130979886) (lf 6272640663966070390804) (lf 1286173)) (node (lf 68723570860077) (lf 12080578584) (lf 9003056058540317540434) (lf 68723570860077)) (node (lf 1126030764498567338) (lf 119854821228588) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506487) (lf 122606552907812) (lf 3506487) (lf 3506487))) (node (node (lf 1351843) (lf 1080971125838446656) (lf 747687705345048612) (lf 1351843)) (node (lf 129206375243915) (lf 981870486713892892) (lf 129206375243915) (lf 129206375243915)) (node (lf 1675405039932162148) (lf 918839889314185270) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3514795) (lf 122607492759602) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 105015709040696) (lf 286725)) (node (lf 24741763391493) (lf 113263389466702) (lf 7305676355290286866468) (lf 24741763391493)) (node (lf 8634058123378647646346) (lf 6862972507520915324956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662517) (lf 112162400550966) (lf 16443662517) (lf 16443662517))) (node (node (lf 9740061023700435124228) (lf 783715955024183312) (lf 1044957722653294666) (lf 9740061023700435124228)) (node (lf 59927477723173) (lf 702640713149677584) (lf 909818389160558630) (lf 59927477723173)) (node (lf 138003542139035) (lf 119852807585832) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468896988) (lf 13691191392) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12013707411) (lf 107212853477404) (lf 8560036922513145774088) (lf 12013707411)) (node (lf 1098977826827436180) (lf 927820696129224720) (lf 1044932977333436466) (lf 1098977826827436180)) (node (lf 1876069) (lf 8053850152) (lf 1876069) (lf 1876069)) (node (lf 3424531) (lf 945830694914506760) (lf 3424531) (lf 3424531))) (node (node (lf 51131384569877) (lf 95668451147822) (lf 8117315071340380995604) (lf 51131384569877)) (node (lf 68723570745373) (lf 100061329932312) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788193594314408036) (lf 131949449314348) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473723) (lf 945860936114782244) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3342701) (lf 14965833788) (lf 1204359)) (node (lf 30239724199943) (lf 1080977171206242382) (lf 828752498637864996) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 819740902141902876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926621122665) (lf 8855301948771138011194) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476787339) (lf 107212048367632) (lf 1044956066809110620) (lf 11476787339)) (node (lf 16040452267) (lf 864770297587662864) (lf 7305739408983605051434) (lf 16040452267)) (node (lf 14832853197) (lf 131953475846184) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 1135020364117508174) (lf 2105535) (lf 2105535))) (node (node (lf 10537312403) (lf 113260637044776) (lf 828737102253850632) (lf 10537312403)) (node (lf 135801968418967) (lf 819740897712504856) (lf 9002956965054864048184) (lf 135801968418967)) (node (lf 7449944167) (lf 131953475846188) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 1004393986301149204) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 131953476264048) (lf 801722104780570644) (lf 778273)) (node (lf 11806492703664705568800) (lf 1135012667535654936) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194319) (lf 9298140893534214635566) (lf 16175194319) (lf 16175194319)) (node (lf 3293509) (lf 828753595129593894) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 134155384815676) (lf 10000343173)) (node (lf 57727112241189) (lf 10939727968) (lf 9002902910864219226148) (lf 57727112241189)) (node (lf 12470512451469747699730) (lf 112160655720476) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599027) (lf 981896881838440512) (lf 16980599027) (lf 16980599027))) (node (node (lf 112160656146564) (lf 107215269134360) (lf 6124985639985762959368) (lf 112160656146564)) (node (lf 1466419) (lf 98965710880784) (lf 93465736675370) (lf 1466419)) (node (lf 1827035) (lf 102262634922024) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 1135039055815180400) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301653) (lf 107214866432044) (lf 909801896486141960) (lf 31337759301653)) (node (lf 66524279021593) (lf 113254932480024) (lf 1044946171204288572) (lf 66524279021593)) (node (lf 15503777959) (lf 102262634922028) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1004413777510744084) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 864793393975787578) (lf 1098959680723976212) (lf 1269911)) (node (lf 1459221259480481796) (lf 131948912312344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194345) (lf 105565196845120) (lf 16175194345) (lf 16175194345)) (node (lf 3260753) (lf 1099000915765919782) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 14966161476) (lf 13355786375)) (node (lf 32438747488267) (lf 927820693310210064) (lf 9002812839971183280166) (lf 32438747488267)) (node (lf 47834326425623) (lf 981870488727535644) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889492573) (lf 113263388573774) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7600842263877932630150) (lf 878297595318222876) (lf 738665109706276872) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 8855274904083629555728) (lf 1044932977064640562) (lf 8929043885775664726162)) (node (lf 106994141370981130044981282) (lf 138552156323880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1004393985495842824) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 13087211564) (lf 6125057704176870785044) (lf 6107389979)) (node (lf 138001260109979) (lf 8053424152) (lf 115455969345604) (lf 138001260109979)) (node (lf 7449976939) (lf 113255469662252) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 860280998322323492) (lf 3457327) (lf 3457327))) (node (node (lf 4362346513) (lf 1135014320964337722) (lf 1044916484659019796) (lf 4362346513)) (node (lf 1663051) (lf 85768349745180) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 131953475846230) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 860288695843356722) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286727) (lf 3539303) (lf 945857082321002552) (lf 286727)) (node (lf 10773348921001831055364) (lf 13691543648) (lf 765702103854563364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 8855220867485170778140) (lf 1695823) (lf 1695823)) (node (lf 16443547829) (lf 927841586850152502) (lf 16443547829) (lf 16443547829))) (node (node (lf 79174032212100) (lf 837759150552727568) (lf 1099000918181838922) (lf 79174032212100)) (node (lf 1351139265865949220) (lf 79167790317584) (lf 891803992932794406) (lf 1351139265865949220)) (node (lf 8191345281055680184474) (lf 138546786959400) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 138552156323960) (lf 1056863) (lf 1056863))) (node (node (lf 12013756563) (lf 107212853674012) (lf 6789167505832317108232) (lf 12013756563)) (node (lf 65424633258023) (lf 1134986279256768528) (lf 909828284765143096) (lf 65424633258023)) (node (lf 7047258149) (lf 138546787581992) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 1044909887320743944) (lf 3277077) (lf 3277077))) (node (node (lf 10478164998020239958042) (lf 107214061633582) (lf 6789167512429386874900) (lf 10478164998020239958042)) (node (lf 516155) (lf 864793387331960856) (lf 516155) (lf 516155)) (node (lf 13429788191944845590572) (lf 112162267054126) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3350935) (lf 990882084351082532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3408241) (lf 115455096930364) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 119859854393430) (lf 909817289648865316) (lf 88859811120682653817520134)) (node (lf 6510206993) (lf 837755299040804892) (lf 6510206993) (lf 6510206993)) (node (lf 13872528070710259515448) (lf 1135019268766662714) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624500363) (lf 107212852920344) (lf 122610311331932) (lf 13624500363)) (node (lf 131403384971407) (lf 981863889644126224) (lf 8560118005998136262698) (lf 131403384971407)) (node (lf 121510733389981) (lf 864791188308672552) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 8053850198) (lf 2056383) (lf 2056383))) (node (node (lf 12147990677) (lf 10939531304) (lf 8117396129536604045320) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 927827290380009496) (lf 9003056044246666379320) (lf 9076653869361651826838)) (node (lf 7449927751) (lf 864791188308672556) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 1004400583371014164) (lf 3440927) (lf 3440927))) (node (node (lf 778267) (lf 138551552802940) (lf 7453313349478921994260) (lf 778267)) (node (lf 1597507) (lf 13690994712) (lf 1597507) (lf 1597507)) (node (lf 16040911055) (lf 9298239972726016966702) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 105014501081126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 122609103093828) (lf 11074183301)) (node (lf 31338833158153) (lf 131954482544752) (lf 8560280132286187012132) (lf 31338833158153)) (node (lf 1089990970752647314) (lf 112160655999004) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 1135019269169315904) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 119859854393368) (lf 666607515668217864) (lf 5301739535)) (node (lf 11289920815357227327522) (lf 98965711159312) (lf 9002956957358282653738) (lf 11289920815357227327522)) (node (lf 12987084341976450695200) (lf 105558888153128) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 122606687084582) (lf 8657969249) (lf 8657969249))) (node (node (lf 84626873552489231146975240) (lf 13691805740) (lf 1098953083654275080) (lf 84626873552489231146975240)) (node (lf 12416630964) (lf 131948911853592) (lf 1044950569250865212) (lf 12416630964)) (node (lf 66527500754985) (lf 105558888153132) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457321) (lf 1004423673115541524) (lf 3457321) (lf 3457321))) (node (node (lf 1237135) (lf 927843788759089210) (lf 1098959680724041748) (lf 1237135)) (node (lf 12027736550504854511682) (lf 1135039055815114776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986913395) (lf 119860459110490) (lf 7986913395) (lf 7986913395)) (node (lf 3227987) (lf 105014769516586) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 1004413780866187334) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 79172890460176) (lf 7748461264554416341030) (lf 90068884532267569981440010)) (node (lf 12618104422856248573974) (lf 1134992876326617116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 113263388852302) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1187983) (lf 878301993364799516) (lf 7748371176069194350600) (lf 1187983)) (node (lf 101716973740181) (lf 864770301345923088) (lf 945853783786160178) (lf 101716973740181)) (node (lf 1876163) (lf 1080977167783411752) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 860288693024784392) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 138551552344108) (lf 738671706776043540) (lf 14698127515)) (node (lf 1126004372998078618) (lf 100067638165528) (lf 1098999263142838340) (lf 1126004372998078618)) (node (lf 7449960491) (lf 113257751363628) (lf 7449960491) (lf 7449960491)) (node (lf 3227955) (lf 860288694903832612) (lf 3227955) (lf 3227955))) (node (node (lf 12953329821) (lf 927848738507571264) (lf 6789149506826970382372) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 783712100156801052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 119858848006234) (lf 16309182643) (lf 16309182643)) (node (lf 3293533) (lf 122607492431922) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 548883) (lf 3260777) (lf 1044936275599548472) (lf 548883)) (node (lf 125356406513826) (lf 13691805816) (lf 801730900873592868) (lf 125356406513826)) (node (lf 7449731143) (lf 98966516187164) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 9298140897932261146678) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885902347) (lf 927848735286345744) (lf 1044957723190165586) (lf 2885902347)) (node (lf 61026049810447) (lf 927820693310341136) (lf 9003056034351061729318) (lf 61026049810447)) (node (lf 1810525) (lf 1080959575597105192) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 981897974907617358) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 95668450738216) (lf 7748398197666958622728) (lf 1220629)) (node (lf 101717107957927) (lf 79172891050000) (lf 1098979471933276216) (lf 101717107957927)) (node (lf 7852564549) (lf 95663954444332) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 122604674187272) (lf 3408153) (lf 3408153))) (node (node (lf 14832345243) (lf 107214867431482) (lf 8117333085738890510356) (lf 14832345243)) (node (lf 1564859) (lf 102262634922008) (lf 1564859) (lf 1564859)) (node (lf 7584211047) (lf 918836590242381870) (lf 7584211047) (lf 7584211047)) (node (lf 3473729) (lf 105014367191076) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3506545) (lf 127550328660028) (lf 1089541)) (node (lf 127005338427527) (lf 119857706958938) (lf 90167201726500) (lf 127005338427527)) (node (lf 184724396556304) (lf 918839887569354780) (lf 184724396556304) (lf 184724396556304)) (node (lf 2056315) (lf 8855419042361449857082) (lf 2056315) (lf 2056315))) (node (node (lf 10537279621) (lf 13086588952) (lf 127558314983528) (lf 10537279621)) (node (lf 16174669969) (lf 1134986279256424464) (lf 909820588183748650) (lf 16174669969)) (node (lf 16980353181) (lf 1080963973643681832) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 1080983764853325914) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 13087211560) (lf 74771354583048) (lf 3691192343)) (node (lf 35737953558553) (lf 85769960259608) (lf 120952453627964) (lf 35737953558553)) (node (lf 16040927463) (lf 1080963973643681836) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 81368088805396) (lf 3178789) (lf 3178789))) (node (node (lf 516111) (lf 927848737836482614) (lf 9002839851673342902292) (lf 516111)) (node (lf 680003) (lf 113256140750872) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 100067638706230) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 1004418176765280294) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 120952655151172) (lf 4764803079)) (node (lf 10920724715757726105608) (lf 702640708586242064) (lf 1098968476817391652) (lf 10920724715757726105608)) (node (lf 16443482323) (lf 927827291588378652) (lf 16443482323) (lf 16443482323)) (node (lf 16846119099) (lf 981890279936835648) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 13087211544) (lf 8117233999950018412552) (lf 9731956871)) (node (lf 102816619602099) (lf 8855256889685120040976) (lf 1044928579286925354) (lf 102816619602099)) (node (lf 827459) (lf 105561169854504) (lf 827459) (lf 827459)) (node (lf 17249050817) (lf 122608834625599) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345582600) (lf 13086933036) (lf 945830695786921992) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 100059182366744) (lf 127550597431356) (lf 33539064487979)) (node (lf 13282160193960349040680) (lf 1135012667535654956) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 81371108990996) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 981886984287633466) (lf 8560199058696801173524) (lf 1318945)) (node (lf 15503843527) (lf 98966515810332) (lf 15503843527) (lf 15503843527)) (node (lf 7986896979) (lf 138552156782716) (lf 7986896979) (lf 7986896979)) (node (lf 3408215) (lf 945860936517435434) (lf 3408215) (lf 3408215)))) (node (node (node (lf 22541129293831) (lf 13691805731) (lf 1004423676470984774) (lf 22541129293831)) (node (lf 837765199679471754) (lf 6420169578360718196752) (lf 9002839861568947552294) (lf 837765199679471754)) (node (lf 51133398278171) (lf 95660598984744) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 131955086458966) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1543675923) (lf 878307490923020316) (lf 9002749773083725561864) (lf 1543675923)) (node (lf 134702322573461) (lf 981896878617214992) (lf 1098976173398458418) (lf 134702322573461)) (node (lf 1892547) (lf 6443155496) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 74773166522376) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 837765199141748782) (lf 8560027921910960783380) (lf 14698111115)) (node (lf 35738222026781) (lf 119858847760408) (lf 9003002010946742485066) (lf 35738222026781)) (node (lf 16846250187) (lf 138546787303468) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 122606552842276) (lf 3359031) (lf 3359031))) (node (node (lf 319523) (lf 105564055797824) (lf 7453232293481722200100) (lf 319523)) (node (lf 113813212455051) (lf 112160655376412) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867109) (lf 138550545711200) (lf 68727597867109) (lf 68727597867109)) (node (lf 3440993) (lf 1044932977064665138) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1098983324787834936) (lf 1204357)) (node (lf 1368103) (lf 981897979403911246) (lf 7305739405685070168100) (lf 1368103)) (node (lf 61028197556239) (lf 98966516465692) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880247) (lf 1135007169977974838) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171595) (lf 107212048171024) (lf 1098993765584617535) (lf 1171595)) (node (lf 11142328850567594852366) (lf 79172890591248) (lf 801734196724121642) (lf 11142328850567594852366)) (node (lf 68725987057693) (lf 105565196386344) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 113257751511118) (lf 2105595) (lf 2105595))) (node (node (lf 1243006692703223812) (lf 102265520603176) (lf 801715504489578504) (lf 1243006692703223812)) (node (lf 135802102669479) (lf 1134986279257047056) (lf 1098979471933341752) (lf 135802102669479)) (node (lf 15638241445) (lf 113261777895468) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 860277698713649172) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084564) (lf 119858848358490) (lf 801722101559345172) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 981890277923356696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449731119) (lf 112161863761966) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 1098968476817285156) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3228021) (lf 12818677820) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1135026965952036954) (lf 1044925280483311652) (lf 1035927981061849222)) (node (lf 63228026216531) (lf 8855301932278463594524) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615675) (lf 9298239979323086733370) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771571773572) (lf 100066497314840) (lf 134153237332076) (lf 85771571773572)) (node (lf 16107552912) (lf 837768496401563664) (lf 909820588183814186) (lf 16107552912)) (node (lf 794719) (lf 927843783054671912) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 1135026961187274842) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 12080930860) (lf 990866690986704904) (lf 12282159251)) (node (lf 66524279136281) (lf 100059182333976) (lf 1044943972181000252) (lf 66524279136281)) (node (lf 16040911047) (lf 112162668757036) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 105013293121556) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 100066497658934) (lf 945837291111677972) (lf 1319063)) (node (lf 178127595151426) (lf 8053768216) (lf 178127595151426) (lf 178127595151426)) (node (lf 70926084186217) (lf 1135009372759359546) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490127) (lf 105014501408806) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 127558314950724) (lf 4765048839)) (node (lf 32438747504683) (lf 819734300642705424) (lf 765703203366191142) (lf 32438747504683)) (node (lf 1810581) (lf 85768350122012) (lf 1810581) (lf 1810581)) (node (lf 68727732084829) (lf 1135012667535917120) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13892706443) (lf 107212853018652) (lf 6125057697579801018376) (lf 13892706443)) (node (lf 133603213615283) (lf 918836588229115920) (lf 9002839868166017318962) (lf 133603213615283)) (node (lf 843811) (lf 119860458373160) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 738665109907603464) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 131948911886371) (lf 9003001974662858768392) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 113254932512792) (lf 1044946171204288580) (lf 94905178124558541550665754)) (node (lf 16175145191) (lf 13690994732) (lf 16175145191) (lf 16175145191)) (node (lf 3457325) (lf 1099000914557960212) (lf 3457325) (lf 3457325))) (node (node (lf 6509830173) (lf 1080966176089964602) (lf 945837292856688660) (lf 6509830173)) (node (lf 1630345) (lf 112160655343644) (lf 1630345) (lf 1630345)) (node (lf 7718199347) (lf 1080977172347093070) (lf 7718199347) (lf 7718199347)) (node (lf 3539287) (lf 1044957720505810986) (lf 3539287) (lf 3539287)))) (node (node (node (lf 22541666164741) (lf 89619861667856) (lf 1099000917913403462) (lf 22541666164741)) (node (lf 8633913991695749628042) (lf 918820095554453520) (lf 990883183661121574) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 105557411594280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946164) (lf 1080983771027472474) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5570453523) (lf 107212853395484) (lf 747672309497905160) (lf 5570453523)) (node (lf 134702322458773) (lf 1135019265948090384) (lf 945853785531105330) (lf 134702322458773)) (node (lf 1925283) (lf 1080983764853276712) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 1004411577682149384) (lf 3408145) (lf 3408145))) (node (node (lf 33537051025429) (lf 112161864310830) (lf 6567788569145960087572) (lf 33537051025429)) (node (lf 68723570860061) (lf 138550545711128) (lf 1044956067077619804) (lf 68723570860061)) (node (lf 62129722712109) (lf 1135026961187029036) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522871) (lf 891817740586237988) (lf 3522871) (lf 3522871))) (node (node (lf 1368227) (lf 107215269593152) (lf 9002758795676143108132) (lf 1368227)) (node (lf 120410416439435) (lf 85768349777948) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675407238955417700) (lf 7600923349557583544374) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3539297) (lf 1098983324385181746) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p37005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb29cbc5a7272d125626384948923131c248448f898e123a249c4c709254e461dd9390a94b0ee4a52546f840251ba10dc521043550461019410a98f03ec16894c5a8aa0482a61c15129831fdc38cc84d0e3152fe0ed80ed0356062211ec54704791cb639681baa97b01041e354bb824252e6a2f83c6a96f03f41e254b58a3a158c27a86108e9b21343a654b38efa1f763fe87dc8ef321343bc54b18bfa52be1e394ad8f4e210aa55c0fb078952a615280a704f5529e3888842a94b01c42a383daa947038406e8034a943008c2778218a93f12fc36984cea93b192c2588680a93707f4024948109d20862a4cc1dd06ee05740c647298f3a1ca2a45c1eb2915525e326836ca92b09cc1b64caf8b4a168c2824b8182d200d2491c7f71097213442548c7918e248c5a18339167d248e1a2833f195d231e1a3833d06862e02459c8c711660d1449148c7868e0d0c46354938a7a158aa48c065291f011c0474cb98eda1e7a1e2c3b10082047ca2f83c4974b32e45d2548d9a8e31046198375180524de49b89ff0682235aa45c4bf0da6133ca1283a4a8fb0eec2bd85049a8f51f46aa83771a8d5226025859086df0e5c1b74e03809201940474cb99c060d0419b8cb89c07335c19d8e02974b2e2c5a883351749521e011802b011d5216013808ea9071a8c341548180ca08faa3fc5450a821af2168c1fb05a151f61bd83811c5151ee326836ea8f315ac0fc828527f5505636a9414a8ef1b5c1d6547590321bd63f886f4a8e707fc29e823a86e30e5c1b85471872e19341b8546f8af602bc13e546d8a1a15622d8c5b10b5a1412a35c50d078936dea35946d1b660d146db546d866e0cfc6e3546b96fa2dbc19c8b70a8d339fc74684991d094eae1da85712756519e0fc809b04d908760fe821c8f4f1fc43d354658a421842388c7f10e21518e2e485c70d7908560268214a8c30d1c2fe421d809a0872a2fc7a90e271e3c389545d89e613d432c53998a8e4e6211bc6af0d5608dc158545b8dae1a0a417c85b10ba20ba17fc6c70745086e0fe82ff04350f0e1d8851307855166288866b0b1d515e9dd8736a8ab1db43855453877213241ed5451813609aaa27c5d501f617fc9de82d28edb21543b6544d9abe1614744544b83fa0be410dc04f04355126a24824f049247caa24d26b048a4872a23d4470a3214549ba5447a482144492154458226113a189c3910625510e01e83c3010a510637987a0a83b0e34a0e543f807a0f0aa1ec3b900d603941ed423d83fe01c4155823ca8770c5c9cc5439814a100aa1bc16f02d6100a579c433085a2bca3b0c8690ec150d60c5941b8fea1c8642e87208c8f185ca0d40c98c92191c28240c5818a0074064543383fe08f2a18c0a508094e660ff9398a85f15dc2028401005e193c282542d8a3a158aa15c64b09621a0aa14c15f08fd109e26480e5084d509e0528406a84b1e643fdc7fd0ff5508e28f9421809a0862a0fc391066a50760f583a6a8370e44110859b054206c418a54198096040c01a435f8c8a059c1af5417872e1954a0ac5a30d79504e26383970cae1af2a08c5ef02260b9a9fdc4e727f6163aa07c0fb024137f61a0833b1bf95036287820ea81714cc02f83d4a813021ca03c7390de7215c3795405850e0842a01d3eb0e7550063ea88690e292086129820c8dc71e8c2e086e31042162a9ffc6df0f3d0efe1d883bea7fb139c9fdc81d10aa20029fcc6690bfd4fde2b4858aa7eb011407880c2a7e707d41408210878f0ec41e353f1817e06540cc81d4a7df0f0c2c793ed8f464fae4238820a7d30a4407493e78b6e0afa9f2c66b0bfd1d569f287548dcf1b9c42085fe8f6f1edc9f2c8550f3d4f8e28b8041078d4f8607e8120a7bf146410853dd83be06ec267872b10d21fca9edc3b70ba603f422453d982424f5e39e870f90561c3a9eac1390c2a055431993d38e3a1ff442853d1872204dc30b83150c661bae3bb88691091085e28f82168b23028c05f458d87761baa269c59109a6163241ec5690b1d1bae2bd80af08091b8628586f30dea1b84375883d103217f426d8558a79f471c17d91aaa79b19541b64007800e00149e6410581460a8c13d4103820a040c0ea53bd8eda215441d4743a77a1d0a213c5b3084d482e26485b308551a1e142920a8d0b1a1434f8686a727080c17b9392a763002400193b0a79b175416853cb8992109a3a4c28527711bbe3778748a7931d1c3d9c7f10f654f1e15182bea7534ea43aa53c590aa1eda9e1c2ff0f5714849cf46df8dbe1eaa9e0c007000214b411653bf8f564ef642a8810a77721543aa47ad8f5a1ee29dcc007000615ac13553b78ad615a495f47d18dce1f429dac00900024ece29583d290271b8440947718dce1dc23d6c6e10f594ec62b483eea75f07f417c8214a75b147c10c53ab87de1ef43ac53a990aa20729d3c1fd04291ef637587bc843307f410c53a590aa1d0a9d1c8210dc620fc2ff53a18ede1d5e4238756a73f07f410e4703906a1c0a9cec141027e00d29cdc64b02de12429ccc071047d4e5e26383f3084d06de0db81ab0c7e0d8433b878110d221621d2c38d07494e56177810705cd4e4e08385e505cd4e460b5816f080d4e3e35286a307720eec215420d83ea08329c6c6a70d3e05b41b7538ba626170498a538980d201b40ea43c187620f029c3c1eb0745) (ReplayFast.packedGroup 6 0x1f643fb555d87b210a2aadd39d069d556636a8682aaaf1f8c3fa5555874a063c3938798aaa754c41e3555182d205ac01a554f83aa0c8c158547182da51c2aa6c169024e067aa4ec6a10d521a0a22dd49d08b6067aaa5cdbd2a93193434155478ca20dbc2f4c5e90d7955162cf829eaa87013c9cf55418caa0dc2a9fc15d06ee063aa84c3852a1154961bf9524aa7b125c24d86830c9637baa9dc15d0c7e0d82a9cc6c7074a19dc4148792aa6f097c1b0444da72e0fcc07180df091e113401a5535900e1f64237551d82be05746f78dbd0c965472a99c20f2a631d043d4552f874654b6a6f8154aa574e7419755298cae1252a93c61d027a11baa92c15d093e077ca7655238e42063aa90c4ed05cd030602580c0aa3f1f8438f551d87e621960bc84928e531ca4432551b82ce19141b055198c0619f2a8bc16708fd0b861708328aa2b14f4a88551387e61032a88c0652865543e2d485caaa1b14f4a19550b82720552a84c6c70749541e0b78492aa0b057c24e863d08fd540e1f98426a9b720b43b0878129b60a7a0dbc63f0cee06dc42c8761053d54061f994ff82f2195c24953dda7ba218aa7ec1dd29f71b441d254f981763752a7bc7050f3153d61d2828f29e71d7c3cb54f18da60e92a77c6090cf953b6a0d818ea9d70f742e554e981b64e5aa73c15d031d53962598dd4a9b31b4ca6c54e3814a031a41cc79b107153863908716a9bf1c743cc54dda91637d2a6dc1ab06c153661a087e6a9af167c15054d58a7a5202a69c7d10f49534631e847ca99f133c33b94cd90521fd2a65c7990ff6527aa06c5a7272e50349e554c98f4e1cbaa4ac8050fe551aea288045011d5146030806303a9513e0938034a8871ba4397543f83762022a17c5a7085150a602280bf283f009404754158a2e52c2a07c5a70b9550366f783e727e718f442a53f180924e9a9f7c6c527bf127c26753dd8ff6133a9e8c1130bde0ba29d9c04b27e14eae25f93dca70f0ec49f74ba583f6513a49bc3b12885191e19e8646918f14449fc48b38a324f92439c33f27a121c60ed80ec90df0e6ca4a486d807a51aa435c649282921a604d93aa90cf22cc49b485d918e2e9217fc38d05fd216e1d8943e90af15c4a284855898250a2426c3b32765211e01f93de908314649f9483583ea5032419c6d3283d1ff61dd942e8fe30104a07410584020412166c1fb05990e9e1c683a6853f0e4c14f426d83f209b2137c1f904dd09ae0fc826a879f0ecc1e743d587660f5218ac391062908be0fb822e845b07dc116422b83ee08aa118c1f704610a861c982a085370e4c14d43ef876a0fba188c39106210a761c9829c841f07d4107420b83ea082a108c1f504210b560fd82d485a707ec16942cf83f60b3a3f3c38d270d0e8e1c683a287430e341d0439f871a0e7a3cec0410781111e1db844687a30ecc1e843d387660f4a221c3b7088511161db844488ff130423f447b898211ea384c79d0e111e6e3ce879a8f171e743c5477f8f3a1dfa3b5c79d0ed51d4e3ce875283771ff40dd41018ffa0402393c7fd0e4d1efe3fe87be8f1f1ff43f347058ffa1c1238ec7fd0e3900663c780188e831e3c3a046f78f1e1bda3bac78f0ee91ba63f886e88fdf1fc43f747c98fe21f223e9c7f10fa51bb641a86ec905720d44194767906a1d9a3afc8350ebd1d3e41a874e9007213440146f9909a1be23ecc84d0fb120a642e885a8fc721743f1478390ba1e0a3aec85d0eb9201643488048df721a437d47e190d21f823eac8690fa91e0643487808eef21a43bb480f905621023f6c82b0fd91e36415878c8fd7211c3f547c5908e1f123ddc8470f75168642b85a08f87215c3e1473390aa1cca36ec8550db91f3642a87cc8d3b21bc34e480d90e61a72405c86b0d392026438869c900f21b434e480590ce1a722d0c8290b4114d640785349007202c29a4801901a14d2273c80509cd1cd640184e68e67200427347319012139a397c80709cd06ee39981ba8e571cc40dd47098e6a06ea383c72f03751bee39581ba82031c2408046f98e0e040204ec6f901391bb637d809c80331bb400c46e98dd20062372c6e500311b7636e8018a80b07d4288940486c30e3c1b0447d898211f2234c4c308d111b6261846c88d7130c235446f898611ba210c4c508410fb61da83ec87e30ed41f843eb876a0faa224c3b70891133e25f84cea9530804a54549f83d6527aa4bc397292d51de1ca9476a9071aaca41548183fe5202a3ec20128f951ee1cb947aa877151ca1d421583fa0852a0ec6d32839519e2b89466846f038411b5437877650daa1cc3bb287151162f79444a84f0eeca1353e387624f8a1afc38f06bd085e0fe8216a8630eeca18540b8766502a9e6c39727994e6e258939aa75f013c9d742b187360ac2215c4c9085509de100827684f7080413d4279840209e2246c4c7091910261dd840888070eec2014401877610029cac203272910962648424884713242114429899210a2195c39906550cbe1cc832e86630e641984373872e0dca1b6c39706d90dae1cb836a847f07fc11f423b83fe08ea120c1ff048109f6100827c85c7080c17142e784060b9a227c3bd089d08e60ff823886530e64194432d87320cb2175c20305d50b9610182e485d3080c174427f840209fa1edc3b907b510161dd8404880f0eec20343ad872a)) (q (ReplayFast.packedGroup 6 0x61c090561b9f9e0a048115619872e0e6408382eaac2f04e4ac19615a7a60542b09c03f029a093ca0356118086583eaa9820eac1b015c0a68088ac170e5c1cc90692baa3fb2adfc0872b7e155ab04c56b0e653d869eb8f60ac0f1c4409056058ae20fbab01c0fd0ba6111a3d8c7d10f61580626280d50375297e52f833914c557fe1cc839b0a8e01c412053d787320e6ca394faf807e05349eb4f619ec23eba7d5c65b0bfd3d867d595db1ec257f628d80432aa60842afdc7a7078d3efe24094269f573efc7d555f987360e54af055f786fe34f2afac77d0e3a0542ae0c39b072a5702af9c399072a0d42af8c6c110e557be1cb83992bdb044c2f782eaabd74fac2c455e98006001413693a105a53efeaed8f61050e3efaaf3c59b053a1dac40655e58ece1caaaf1c5210431578607882baabbf0e5c1cd95caabbb355419b8d38abb71ae4353839b072a508cae055d986ae3522aebc339066e575aa30d461023d575e08f94a70bf957562f282e4a96752ccad253d7823e4f5c41a55d3823e4f5c10755d18086565aae7c80f0bf95736407873cab97028c13b55c9872e0e64ae3c2e505c613b4ae2c01f273d570e2ea85fcab83172c15e55bf81d216dc16155bda96611ba3d5c0490f5556ee1c7863f100956e602183bf2a6208322f4c5ed0bd119de31f8676ab6f133c4918634ab6b00ec1278519280f0224a03820eab67015401e80892b6351041e055af8c2a04e436581e502a21c5438e87d510a211bc31995ad879256ae2a583e4ab5305e432b8490a99b1b14a6654f7a9ee0e9aad3c6210661569630e813d0629568e1c3825f2a75568624f818eab3f04e430a846cab3b1de43c2559b858e17cc1834b5f885a2d7aaccc37d09324d52acbc51b078d3a0624c8e80ab2b1dfc3ff5593a73a00d416c832cab2339c42168e8ca833028c1009418ab1f077c0af849b29db53b42674dd583be3752ac6c33f026e185c18a544da89a3a12ac5c55310e55626ac48d7f09363012ac4c499093e2ff2ac3c499167156160f28154ab0718543174d33826e04e4699410d822204340ea5581976a127c596557f826e04e4703557d872e05b40ea555d81c6169caae557b82da0dc2abcc16f07f2124aabbc6cf0b0a18f424c8676aa9709ec2d5954a9d3f3a7c7608b1b085e3a8a74fd577086610c474f5577962e10b458355758b660394214551b86ea097ca8d54f385e6550a3cbc3610f2e0e92a78c1eb04be0dd4322816729e20d843cbc7830f251d7ea79828c8eb7166c1ba825f051a1d6c3af87610f2e0a7c0d294faaae707aca7855178c8a545aab7d56f15f955c60b6947aaadf3a1c2198e8aaadb0fec0bc886506e137560ae864509360d846ea818eaad712cca895565808a02faaadc055045d551e0d48360aa7b18f433b551d9d0e127c62754f9827e0ca2a72c10705c5533626794cd0ce9513e3bf880c836f097c0db540d877a0eec2474dfb82da067a1fdc3fb02ee124a6fac3f31be9371e6e381549bf353840c44df58d3e1a8c6f7c4931bc307249e547298e52063a6eac7270f11371e38c87069b7b015429694429a53012c05f4acf8392124a4d5c8130e6926a640987a08e4b551c567872529ca37ec4d481ef2a3926a6392953d1bf237d42178de10992375456789ab135237bc6de839702da067c05e80b51a520e0c6e386d9056a0eb4aad81d501c600d4083836f06d6195413d4def959e0df46944acfa9f237e46fa8acf1bde50346fd4def959e1c94a2781c103de37bc6e3544f8e4a54f46fa8acf085e37846ea89ab135202f405a95651b8e513c6f7cdf91bea07a4a7887990ff610bc6f08dd5272e37bc24c949eaacb1c94a9e8df91bea2b3c6ea80b5017a10bc6f085a7135626a41ca86d9075a556cab2944f8392038ca27819eaacb132421481d507b22e026fccdf92aca551e56794f9a9f21c92a96d52d074d54f66ea84b50e4954766e383831a5153761cb9546a8a3011ca2880349b27514404747258e4a37d2654c0d504ba5512392c7251ba9307e89f927f048a48ca392cca91bf6537460f87251b8e0774694838129e21e643938d931bf21b54341953d0c9a54fc6de4d938e4a371c60f8d931a520e046548dfb0da653740ee842d1bc2036ca8e9555093637bc1f993cb0d4654f2ab4c3812aa95376a6e8dd4aac71e541d354dd89665372aa5c57b2795537660f87251b8e37ec1c2849729b9364e6c98acf29cb37d42198df9281b1b54ab14d939bf637d4654cc1f0e4a371c438c1dd2a121e643fd849f293d1c964388c1f1bea0ae46fc81f1072a26ac4d481df0d9e10b46ea8de1017202cc26480db1a5250346fd86d728ee0acc078955b195208546c981d502b25394a9e872506f6552aab3c3d908491c962cd818f227e48cc38f872504a609143b0882b053a0a0c2e2540d857237e4694849f070e16149aa82b91bf210b46f080db1baa102c21393cb084a16bc1ec80f1286632a410a8b7da2864a0c122923690e337d45678c1f2aca37e436c82b51b260334ab38dfb1a520e1c062842f093e3784ab48b7d10e244fc37e80450fc202fc06f940c96fb32a40408b7caad32b3c2178de10b4e031420594eb0845559eab28df90db237d4ab1c9ab135210bc6f08dd50b4e172c2af85610192558aab2c4331be9558e2598682aac3148410e486584f609dc2bd8864aabf) (q (ReplayFast.packedGroup 6 0xe6c1ca8ecd048a578477d4ecd807e03ec764906908a641442ef82d10ee21cf47e5820e9d9314642ea820f05a238e63b68736844707dc1118225288536fe0ee95549b63063c319884b0e45363607f85df08913526b0088089a8f00441694c9d87360e5410782111daa0aea1a5c79b10a508a671c8e3d093630d20e1c399072a0d2a003c3971eea020c7b58f79000e070caef8f6706ae0e646d88f61073636341108c9c83873dac0e18f1f045236fa1c5c80f104508a67b782fd1f3a145c7ba822906ae1754169876d107617fc3358f9683873dac0e181cb022e0c1c1c5845d033d1dd62058fbe8e630b4c3ba87309a77078c1d34bf38d9a18bc429879b074d1bb636683a687173dd4aef8f6706ae0e2c3068397072a1bb461a838318511bb61cb839507020e1c715438b872e0e545f98d3d0c1a058e1c28d4880b307dc04980590031001e00385131f2d001e7b581631e3e001c114c0ff08aa3e1a003cf1f000e08a42308f9c84533d8418685d50451001eb1a84611f3a3d8418685d5000e1db441d85fd0c520f8c7c941639ed63d8418680fb008234ec7c38163023e1c2c3b682d10baa114c7ce4163808203ec7b0830d1d9a052c0a3814d1dc20f7c7bf805f1ec214cc1d881f707160f1c3cf86df274a1db436e83d304620b340b184110832099c376872a8ddf1bbc3d44d3b808203ec7b0830d0bbe08a616895fb0ee5020e0418fe704523de469d8d471f3a0bdc78f8ec91e3e3dd402083c70f521c4c090818708ba3e326dfd5df1ecd351e04182291f2e020caf782291f0e3f9c7bc8d472c323c7c7ec88411ee936660be80c69a8f351c7cb4d958dba1c2a6a3c4fb2c8e3d9c2b595ef1f0e174c7ba866b050a17fc41f93eb28b134eeaf7839707320b8ca7282e501ea17947ce8f871ef23c7c7ba8d471a763e5a6a3c6af0d4e19fa114c397073208a4ae34d3b80820e5c1ca866b108236fc6e4884306ee581a114cd4721423f9caf782ed1e3208a48038f312022366480142299e32351c80d90a11fce57bc7b081f70452414481195df076e174c4208fcf107615ac399852d2846416a114cf6103ee0ec41148f491e72174caef866b1e5217fc2b5883b0e66508c2968f5084530ec435386af0cfe0e640208fd7203e174c07e95df28463f7481c82850cd621046ca883b1b1608a419c8d3a9b333f644204d9587320e6c1ca8d992bae365280fd42321253f5e35386af0cfe18a480f85d3205a577c3358fd7050a362a80fc5fd1fb3210c3d393e29e330bb480d90a11fce020c1cd83951fb23d6c80f8ec9207e578478c503f829a0f126a3d01b1a8e42fa80dc3970732179417a82e49a8f42847f395ef072e0e548318f552132010407e85d32726406c81f94231a8e42ca9c9c2ed2b9142e69d2822ca1430e5c1cc82f329c9351e3148d470bfa529c0904fe781063f9c285851720b6508c7bc4fe781063f642868fe71f3a508c85c4fe78a260e5c1cc85e505ca0bd47cb4fd9858e3de4b0582f520d1020e041851b1f971454831408381065882782c01f005a030a777c56b0b153ba601280c284570f1c9f6858a810708ac0418f610086583a764c0f5214120d600f802d018d08ae041822b106a3b24b084edb80aa58c2764cf61048a3b240788eda9d933d841228ec901e20e641ca8eef1e320bc41a64ec99ec2091402195ef1daa08440788ec91fce3c1276ad5df1ec209140788ee8810708ac41a95ef1ec23b548288f3f007e58847ec80831fce083c1228fca9fcf174c07e83b71ec207dc1c587370e7e1cf43e68711101e111c22493e1023e17f42ff8615027218f424e815f03b21b0431993d510a201543c781bb0dba025423f408381d200fc0418f609fb303a4163803f1ec2582c83482f1200e020e121820f0e7e1bd40418fcb81e23bea041c055029a020a697c56b0b1e0dfca3348418ba64f92115d5ef1ec20e5c1cc93932c3253942e684fb05de21048289069200e408cb2383b704863f3c140820b0e6e1cfc39e873b0dea203c9f595f91df600ec1159023050241a41cd8395058216dc7e5906284573d8402a93a5072e0e640748083045608a419b83451a5a0de42fc42299ec207dc1cb8399072a34bc69e822904d21cca115cf6107360e5411583371a253f2e335856b0b1121061cc839729ca0bbc1cd8395008621044228741041e5784b0d484187320e5ca7282ef2c3213ec2e682c72c8e3f9c2ff88411f9619b422f8fd890830e641ca884110ba400a420c0432aa621027f3c0431ec2583c7f35647872e0e6c13c560f8486583ab0dcf610486091477755bf8c5217f241ad5bf00863d841239553106956fe7b082472b7e082caef961aab7f56fcafc8efaab7f1ce4409873f0dea3d84296824707360e5402a803b2b7d591629580570aae021c21883d2ac87082ca01d4030b15570602b963a9ec31ae43538f612b815906295963f8b82155ab1ec08728ea155a789c6df07a53ba677482831e2558ee20883d2abd30d5caf456398a56155a3d6c7ad07dd58de33493869fcf0e6480f93931fcd58d6021803d1dc158ce27d827ea14303f41cb83992bde0bac2f290a0ac6300f41e39441010d58be2288492ac5b1ecc397562b8f3e0f1ab14c255007a1ea43d086f71026022419f946cac4f0cfc1a28d2eac4b006c10c56238ef21c1ab10c39b072a0aeab0fc0fd2c3b) (ReplayFast.packedGroup 6 0x41c17b82e8879b146c76643cb803e521202dd05f083a11847a9804108ba42a41e0879f0f9a4f14229909701fa0f3c02d908700bb11cc208844909c20faa02dd05f083a11847a9804108ba42a41e083cf0f421f0c3cf87cd0f522ddc02d813908a6425c07e83b11db212f4a778fdf03f20f5402e84db079a0f2c224801908ee024c38481e503c210da02ec3d520be131c85b851329de3f7c2b581f90d6e1a942e5841d08a6425c02d84611ea6010422e90a907820f3c23287a50fda1e7c5bb813901fa0ec42f98ed9097a132402e87330bb6175c30d84a31d2e07640c080d30e11186e25e84c70992132c40288490c563aec2168e9a8baf131c26484170c350f5682f84c7216e144ca778fdf0ad607e435b86a50b961074229909700b611847a9804108ba42a41e083cf08ca1e843e187a50fda1e7c3e680fd07623b6425e84c907aa017439985db0bae132c728880d0c3716ec74c45d7897a131c2508eb70cce16ec40643d588ca136c29783cb089211d440684cb0b8610d21e7c7a90f3e2ddc02d8139083a11748548453212e132483c94a51f7a07dc1ea847300ba421c30d83cf0fbe11ba1eac4c920f252947de81f70f4a1fb43cf87cd278a1ea45bb805b0272417c20e84611ea6010422e90a908a6425c07e83b11db212f422484e10bb6175c23787df0fba0f3c84383eb07e2034c209809910121c2426581d909450f3e26494a51f7a07dc5bb805b0272417c20e84611ea60104229909701fa0ec476c84bd29de3f7c1ef80591e22052402a8709012e006202ec05b083a11748548453212e417c1d88473087e421ca778fdf216e15ac289873280b7417c20e84611ea6010422e90a908a6425c07e83b10be62ddc76c86b70d4a12f426384c920a2421ca7780a51fbe42dc20485cb078613cc748879f0f5211dc23a86df0f9a111c26d85d70bbe3fe402d9079294a514c7de806700b23c440a68149028a406438482f110a618c4392405b897a0f541e7805d00b6105c85e8eaf1d5a170c31593f99096201a85ec1e50e123942828d05f083a11847a9804108ba42a4229909701fa11cc22287d10f4a0f02728c417099620323f4c05f0a660f4a3f2c5d3178a4f8220ec41d20bd1f3e26384c9082211cc62a441da17a10740208f5308aa425c2e9851708be42a41df87a5101e4fe485b441da17a145c1e387a5101e1f942e985fd217a1f943f48117087a1f3c20e846297830794272c6cb099e248c319441f8816414220ec49716ee174c28b83c70f3e1f3407e84470c2a04e43d2880f0f521c4c9e283b11db212f426393e10bfe05f40ec815f0cb618f436084bb083e18cc199814d068a3c441ef9079083a1a940e284c9082213949d583ad1ca1139604a805b07de139400c441f82be2144424878f0376201442a8095083e15b41f747e9a17a1f942e98517078e1e944078f530bfe2f04afc47e58f9e42f428b83c70f4a203c3cf876d0f522ddc76c84bd098e425c1de94451ff21e2c22a8f528f171754389851707621fc407d85ff0bfa07640af8fdd05a60b4424e847d06fe04dc3f287e90ef21e2c384958d00b254ea3e7d0bd0a2e0f1c3d2880f0f521c4c3cf876d07622ddc76c84c70f9e425c1de94451ff207ec2ea8451215211547a987f101f617f40ec818105a2581c24f85feac0f12f426384c91d523a5c09e959f01a657ee3ec87068f9f42f428b83c70f3e1f342e9844901fa3d4c3e795f988be42a2a61c13903ca1b14a6184ce8f9f42f428b83c70f4a203c2e987cf216d57ce1a393d48f9f145c9fc47bb8ad21f3c3e887bb0f4a0fc400183c2abdf13ac13e55e180ce514aaebc84b0e0d572637387a4ab8f3744609849b1b9d570607482baab0f0294204555589f6113aaa2c513078953be26384c9294f02bc2bd840888cf1794174441d8816421a20dc46708ca107420d943e96ef2ddc22f8f5308ba42f4228909701fa417ca21c04127c63cc679887a8a7cb009405f5393885a2ec2069c0d101a61b7285fc4c7202142ce23086ad0d4a19f2850c21b0cf940ee0838331069d2f16a5385fe96ef2ddc35686a50cfa42a45bb90bd178a40ec5e08bcaa077131c59884c909322ef45da80bb085e29c25e2d0a9098e2ddc85e8bc5178319b481d4b77a152131c5bb90a10c1a2cc659890b31782127c5e250b3893612745e550a196ee07140e68f95825e067a5bbd0a90d5a1a942638b7916ee12645bf94ef08c2114c7a9905f212e087407e83c5216e14547ca4b6196c212645b4509981aa5512849c4c71ce6126473d50698c1a19f282dd01108c5414626384c9287140e62168e669d57015449b4e91898e13247548eab085a3a42816c6d10741407e35b86a50b95406e084844ea0230ef4a2246798d8a19e2803c65702f20dc2801c38506fe2e3a7f3c51304553f762ee863f05a52cc6598958716653f664d485569faf0d5413e4fcb80be08b27dfc2a328653e7627d827c9f271ac42e54f8d8c9612327c3c4f328653dfe2bd84069edf15a42e0858a9ed714ac02b83d29ecf14acae047b188921ec44264f51862e08fa7a4c64d0cfd3cfe296955a9e631c4c08f4f1f8c1619fa766c043042138e607f82d31c72084264ec0071d9a146c021955319393c6616987f11df70dfc2ff4ee18d9a0e8c76ac34b0c5d3b3600380831fda3d8479f8ecd061a57cc8034ecd9ec2)))) (q (q (ReplayFast.packedGroup 6 0x1874ade5453899252942949521217e3a641db8fd790da4122748c0fd01f63a4474c85ef09bd3c46294952104a600ec287820f0e7e1e9c1e38fb08f57094c2878faf001a584a294c3df20520f7c29484f309d2508474b8f8120de143c83d82871ede209c3a087ab007e0842748c4c701ea03f42278e989aff131c2e985d51d32511426f47ab8a96199c6bf8fb28efb012410c46e18eda07ec39982d30aca3f5a294d5e10a51198617d87aa8a5301147d9852580ca501a26fc4c90dc103460688e9089bb03f4223811f089217f42ff81390c4e18f4a9a441d830e19b43f2414b84a6083a068d553008214ac296814b06663b5c29484d109b6137426f8525097a132433085d7078e1e7c3d487cd0e263c44a52945307be0144a90877d1f4a42fc1788e9901fa112422383c502421b740af813908de052420e80d12bf53c46aa9804109a2052c295852d0cc2175c1e3879f0eda0ccc29484db0a4a3ecc78894812a421df47f885e505e20b9ca99c027047d1df602083c70f3e1f343b680fb078a0b440a283150efa114c3ee8e9908de111a788c30b062e3fc407d82d08cc3554c02095331e22045c295852d029614a429384d109b614940e281cd2962189c2a786611f66514c1ef801b00a20094a90963101d202fc06184b5033d198602083c70f4a203c2ff94b106663b5c25e84c9294a198440387792b0e3fc418882ed062e326aac3c041078e1e7c3b680fb05a256341e246618992529433090289daf132476b94a51d9d54ce26884db2a65554e295852d09a2136c2a58a190cce3c4423080430bae54cea5883c70a9e54caaa1d5cd041d54ee01f811ea9e71e8c9f585868dc33fc4a528fa4829714b42958fa92a8642fc0a595210dc23a6407e953a9d3313247db94a520e51b86370854b21791b862a586e129e6199a370c52d0a563ea42eb86290296548412a8039029a54ec00686e10111052e296852b1f52134426d94f31d32561c0a585d70c5252c4748414baa8614aca798e992b0e14b47d484d11d22554c85f852b07be41ccac380fd1dae14a426884db09ba137c25e83c7078a1e7c3d4814b028e1f343898449088e0484237815f0fbe1c24069841d05ea3c44128820e883b13246ee845d09361072ac3c0411d21550e296852b1f5253cc74c95431f660744359832d0a4a5204a798e990a5614b47d495431fe203eca90953b89a254eaaa1c52d09a21324a5283df1f4a3b9c07d953b829a0f14748552189923bfca528ee6a9e711842a5811721423c44296852b1f52134426d85d70c523a4402194b09f53132480594a51f51532e9d286f0a923091c1298ee69e2313247885485814609eaa03c0f1011d42f623086669e9f0154a034d7f81e25242333cf5900b62864791850f098e13246bf86671ebe42f47a394ef28723cac2058f4105063d3c0219636a17b286479181f50cce016c2878d7f1d323d7c85e83b527863d02333cd7f0ccd3a5e26384c92b0d35fe2b4856b1e8e53bc79546678cce114c7a5466794323c8c02d8f410a1e010c3338f4729de3cac14186e38dc60f1a333c1f50a1e3a641db8043078e1e7c39985df1e5e1e8c9f587a1102617047b7855705063cac128824704a63cd479386671db9286685b8a18935726ac2ab4a19a1423d648508f41214213242638f5f1afe50e47a38569076a42f402d850b1d321ab435293c31e7a19fc3358a189aff428485e805b0a163a646bf86b70d4a102c7a38f411eb2172c1da85690b824f0c26481f7144a3c9c2088e96a7871cbc3d383bea17b131c2e985d51e96404479750a188be35fa80ac6df28153f260fc85092c1135fe35686a5217a428485e8d7f009e4f0c7e48fdba18642c433790469f933f24334866d20853f268578f538cd640d26bfd0bd009e016c9e193af1afe42bc85890150c52362c7a9942109d604147ed828520693d4e80a81d10d660cbc7dc8e1f061a3fd408382f32a4253ca6bfc04f27864ebc02d8d7f290a54ec7e494cb1ea6550aa65c05b098e132423994cb208e40ac31494391d8a3a9c05d842f163d532e02d86b70d4a57e4861908f29de532c7f255f98c52550e09787249f9340148098fc908e64032a9dc4a3025e13b4aa14fc9a03a016c35b86a529de3f24a65c5cb050a17046c45485898e04bc6f84d7f838a4ebc35283ad009e4f0c2638d7f290a31a475f8e590702532c80254859afe07149d786a5075a013c9e19485203a40141428fc929de028c20680c6a90b521424d8e5f1d8a0e04a65c629208d52166218c7506862fb285ecf4f1eb242dc7af86690d5a1a9433e8f4f1eb2016c35b86a5038a0734263819f0b96170475ecebd18e535fe2638d7f180942de02695e2a15303fc2ef8730a12f10bc6b85087935251b283cc9a9078d417e2e985fca0a3086c8614ebd9d7a126c7614d7f9b0a126c6bf501b81fe0b4a80cc4110fd13fe62968055049a08b2410c50f10413f7e28683c68c37132402b80550c353d4e852862920253c46296852b1db33d8ca528f809d9b31fc75dc1eb0da6532c1d34ead8b82161a74dc43d08c53a66264852d0a563c9c74bd4a51e893a46264852d0a5639467d894a520912dde1e483e48ccf019418b82a30471186e7e194a520f5175e2648fc7294a41fa251c4c72035119602793a6883b1324296852b07ab3ee4a529076879f11cc6c642f78bca) (ReplayFast.packedGroup 6 0x71c1984313826e0c4ab54c1df29cf0deca7356a78c2a11bab52c13702a137e60ec8df902a12e0605084f109de02dc5c0547580ae51d4b1c56a38206050ab50c36303a95a7e30b833f0c655a763078522ad37043c0ea5699a7a60552b4bc66f0cd64caab4ac49708195a4e07e8446ad231b2c0aa93d30c5d5a3e021820eabd757ac39d4fcb8a663f2ab46c1dd2d170e1417f56898fc61e4a78fc42d1911064e0af87292a7906460c881a10325068e35586a31e3d055e31a88510e3a054e0ab81a302a55a1ea3689a993520efab42cddf159a10bc6f956838d9a54ba54bca9d152e5a062168a9aacff0d1c5d1552f83c654bab3ec4ad0cf959ee0bc8372acf301c4a19566b80da59aab3bc58519cd59d62968ff90e871d0c2ab567383c60e8e1d1834b0c6526ae29689aaace31bc4043566f8c2e04dca1f53e580364f92b36c63d10091ece3a387b3281559ae18e823eacd30ce45ab5667807243a2b32c33f068e31eab31cc7b191a0cfc59d5661820604cab2fc4b3096e0312a12d49f284a1f9aa3ad475010d52563229494acbb0434227565b8c2e18caa64d4c927c535b62178d6ca883510442d5659881650c2b2bd3f90c6559564258830aca7028c06156519aca34fc1bc8d4a9b2b365409054cb807a01547fc94cb010d593e02280c2ac9b0a447fc564b8a5a155c4088819274a1e9c9e083c6ac93175407d82d29fb33f641e346efac0e1bbc7fc564799b20e1c5ee564381f63ed2b20cc8f17a60e1463f563f804a09ea854c3b7215158de28a96429c73177c71c53878a264e1aadfc50b2b7d58d6284963eab43077cad0556d8cae55b2a59c1df296541be24d906e8297143c0a5562181e25592b0dc50d297958662849640907b144c41e4f6f8a123dbab00c3932c0155e63658872a9fb0e04a7e48218076208279fc24d1e7d12be2579578aa130774a84486f8caa21ba42bc1f910ad211e0fa88468fcf1b4c3f3560f80924eb2850c1172141583606d942ea737131c9cd4fbd801e3ef2b05c043078d5826b04960b13ca0ddc488560b86f20e144785609938e28041bf88f4ac0f143442d55fb99b610bc67055f98902101aae9c5370a721af27dfc53d1f7d0c4e30b8312ab9b05bc24845f18d621aac2f88caeab7b102420655698ae61022035c06b03a9108606a859f0841554e0f680d703a954fe2f482e8aa6b078c0a854b38936133aa58c5ab0a09515e35593caa8a7077c3699568a88b02b42428406a7b3028c13e539f8d461aac33e50bd83de0eb2837c15f20dd41de0ef818ca0df077c0c7503f83ba54fa7f9c339066e2f227f2c6cb2b053f5e2088e6c9f73423ca778fe49f6b17541684faf89322ed27d1c0fd01f63fca76cc5e50c213b5e01f93d9041d3b3ea2f81209d332f842168be69d23560c6bfc7d51091087629082fb043924a629082fb273d21b639985651d2d1e2e365958e8c4f152c0c2800f07921492294cf91030e3dda292c05d07c90606778805d808a1492007c54b001e199c50c8f6308aa3edc28781f5030a0ecc068805d1f8e174c7d88529078e1e7c3998faf1f8501762a590bd001f3f0c0c08fb7030a3ec42a585290a1a0f1c3cf805d1f7211747e385d30c4e3ed436f83b301a215a4399800f08222132313c18507660344a778fa31f923f0a02ec1851f62152c294850d078e1e7c3e693c503023edc313878b00ba3ed23c5c54b1f6214a428683c70f464fac74b8fc30aca17042c3866f1f5906067d881850766152c2868529078e1e9440787a90e261e7c3b684c7077a51147d281fb087a189c76784bd08a2114c7dc8fc70baa0602313c4c701fa03ec7db90111f49175e016801f017d14a6020804314323d8a26fc1f5108e515c42b44dd8a421df21e7c0392c1906160c2850d1ca1061626e8e9908a6137474c84c9079e529472883b10a52548443687a5101e1ea43cf854b12523b2450c8039030a11447dc44dd9ca214a4a90854b12523b2450c8e9109ba1e2c26f44dd92523b2426e82f51252558476444dd879e0ee472883b10a52548443687a10f861e9440787a90e261e7c3e6854b12523b2450c8e9100723b5c25e85d7030a35fc22384491db205240a294b127c2189c312815f09ba11bc3ef87d50e121fcc2de80eb099e10ea76cce510a9624a47648ed914310f3e72883b10a52548443687a5101e1ea43cf854b12523b2450c8e9100720f3c0c2907708a23a643c584df078a3ecc29495210a9624a47648a19029a3ea41768317069d1e2e1d8886d0f3e1f343b6903f078a0514a9a41858bae1c4c3b68e5107623a4408b8ed7097a131c24b8463077a10f4a228d7f09be07ec0c0c7f129620f142ff82d1030206143c5849f2c0d0f3e7d98e51076214a4a90886d0f3e152c4948ec91432034429084531d32117483b8ed9029a3ea417d939f003a0f3c1a7831709bd0f3e3e684c7099207ec2ef83cf0e6641bc2b284089db33a441e24ec989923b62494c54b1252199c76484551d313ebe2b285691d2e3ed2764c3b71ca214a4a9082530a1e0344264886d0f42204c76494a51e2358fc83d4ec98a525484129850f01a258fc7e14e5189923942494ce910a52548401d82530a1e132410787370e7e1db43e687a71f5e574c7888145294a514c26f95351d3224a4a598ec908a6175a494c9291fad52cea59846aaa6b177c16884472b4a)) (q (ReplayFast.packedGroup 6 0x133abddd3ed077d5ee61a08bb2af6f102ca7157b59ab2357c2168d60af6714dc2da47eb8fd61e8abd8c0ad091205eabd7c51b2c215b162a996c4af5b2f7c65e837b190152be28b8041295e1802bd0d7a119c55e4e1a18bc885430354150529385da0cc2660c15f02ba33028add15b2f26094c12292928a83150411d57aba4d2449c122921aaf53489414192aea55315a42b592a8af4f446412590f8af4b2d14665833719614a5663f8b3b068a32328b0d29522c2092c884529584aa092494a54cba26649d498e94cb26595e8ebd292272f4643d2bd2d7a52f46090c88457a5a266091493a4f1f9e3e322abd1c24f049247f278fcf1f19055e86670842d19b55e2ebc5929524a609148b0578baf1643d41239108af17094cbc55741a24e49a412693129c4b5d04712579f8702322ab02c09b2c095e76ba18d52a2b74414878824722b55e6e2168bf8af3307c4a3b5797849e091493b5795849247fabc9d24f049a47e28fdd1fb06a15e4607e9442af1f145c92a578d968a33941a28ccaaf1747f41269252af13015402b91f4af030c248fdc317060d441e8fd910721e6437c12590e4a20f5e041288243220d5e06bc09130a3f75e2412a8249049e47eabc4d78923de0934912578984a6091493957878a26143492957858a1e145428d9370af071504a195781848e43eaa65c24d29955dfe0219386aefb49d41419258aedb0914bb6577b8baa17fabbcd23f23e609348745777a232091c87c57758ba617fabb9d7732282439c12390fcaee75dcc91a824d23e15dce122825325011ede3db83eeaed70914bb5577184a650220d1c6ab0d4619fc0d18605195d5bbe1bb96eeadeb1aac35196f4aedf16aca139720ab170884ac54b85970a093412991ec970b4834122925c86730ce45c2576d80aa5022bb5c0552ed10ab6156970eaed31454a04c03b2812083abb3d241258e0a0499d569b84065a6abb2c05700aa4a3abb1c04128295d8601f90d0aebf1454107575d8a26511abadd1fb05064972bacd14326ae48dc99d9531807a581ca98814a9c4b389461e5757a21e0a0c872573ba54a0a0c90e571bae765c6abaad5dd16b53896712837b1aa15bbe0ae8dbe95a707745694dff867e37fab34d5dd2cd22d9a720c33f2ddd2c9e5938e40aea71e1cba8c76721315c6eb8f971a86971b341a583a6ae9f18541d15743ae8630041ba8c30964f0d145934ff3804200bc0634e1984be42625c4cff31c320d145c4574d9212126c51d574b8da20e9aadcc51b2b710c4630b8310853b097c14e42a18ec20a823bdc3150ef60a72ba4c12f06115956b2a85c4905720ac2e25741ae8230bc1ba8bfeae8f1b442e2574587e61092ba1c38106ee3512ba0c38106ee350ab9fc0b301724e72b75d4972dd651eab9ec61508d15ceeb8f81e303ba2ccab9cd73906f20e1461757399c7a0ddc6374e41984e0cdc59b4e199fe63862619ce4106f20e146194e4198ea0ddc720573794fa2bc2b9ac4a90cf90d2e1a58630845f017c117569982725a64ac153df8d824f7ab99c4c30c2a50fa53ed73314fa0dfc56e572b8d9a5caa3bdc7670ef55cce1bc838514f55cc61a595829877126461d55b78be6125cadb572f905219c2b4dd69b00695c263928ac1068a297256cc2d72e120dba569c61706720e8a52fcad914be0d1419f8ad295b32bbc537833715b12b5630a8ad4ae5b0f64039501b8baa406aa8cc6ab0d465462593cb2b06722c9ab95c6c11cbd4f7624f93dcad371ae435b810b2d355ca661e8e2506fe397a615d72918a20de46155729ad620ddc7175495871e5252b93c53f07b558beb178494ae4b19fc22e8682ae471794173572181b6109272dc6cb0d9a396a1d1c6cd0745035e06b8072ace71b34b394e158c2a185c70a571f83d6077c0f28b2aae3b035c0a080729cb3310c24d8e58ae372e840ec8c3cae3336a42168da2ae2f392c724842d1c855c56304939eae27144cb1854658bca5192b88c0a1013e0752afdd5fb15295c3e2ba827aae1b02ac0ea413d827a5bf2b85c195018d5c260e3832cae0f006c01280c6ae0b07241b957038be618c2b80c1350661525625f949529655bfe24c8dceadfb126c0af93aaab430ef4ad48a3ea837127ca0d95a0adf71f743cc56158c2a04e4b0a8632adf316146eb56f7809a1642b13c4ab2c4d5bd6306867eade7080c19856f1a8e231f2b77c1370c2e5afab76c32d06560504a1956eb82ea09ea699cd3327555ba606a8706a983530426756e7810e1bd43b956e5809604cab71c16d05ae0dbab70c1ff04060caab6fc57529095b7635586a30cfd5b6e29b8562a96316bca5856d9804600c4063562788965732aeed6272bb917be10183bd0bde1412b6bc8b5116e1412b6ac96512ce1412345c197018d18d616d832c8c6318d43458630ada7039c0ea56d1814e09eab67c25f1ba95006a009584aa5f04e4a9756cd8f061cb2b65c383068a0bfab64c07516ed4f769ee8676ad8f0e145ff56c583b24f52b61c52126e95b0625c8682ad7f58543174d9b9b3e10bc6cd56bd88a2125233cc1d90d82127c9ee8678ad7310ccb5c56bb826e04e465956b9885a2aaab5bc1e503c22a6aa0dd41b099d5ad63658d0aab4b0e4430e944f2b495acea008154ad63127c1c29424ad5f04dc19f96992cb5054e3ee871d08da054c21e811708c55ab616b947aad57) (q (ReplayFast.packedGroup 6 0x6d608081af80ce10341f9809c834f131425f85c10869040626084c3097e3aa204ec4c5098612fc7494067898612fc73a4019808e141c00c84430fa21e941df4019808e006426284bf00ce4f8c3d087c3086a1704228909a80cf141c26284bf077e1e843e184350b82426c22a8f568033011c27580670e02147c41b879f09424f1400c8f151dc63c6c0218f9f1e021dd47834019892e1e843e1879f278a4e942758507098a12fc01e94d3045a3c6c21b843500323e243ba8f828033006403b97ae803300f43d48741280a125c38985070d3206bc0d3868f0032211cb0997af0b0a0204a578db102390066261879f0dbe13141e880e9278a3c6c01e87a90dee006437c95b50112091404e85d507da3c8478580a501463f5204ec78509861b7c26283d10e8250140fa876d0762141c34d86990d2a06bc0da809d079a0a0c2bf83610e660fac29a877f0629027626186df098a0f443a093c51e36141ca6983b1079a07d434d8699035e06d40dc82830afe027439986dd0202200200cc0e900321be604097ae8033130c36f84c507a207d4283803d29a61d0437b83b10d361a640d781b52b6a02241228803079a15fc39985d50df200640488f0b1e433d0c7998f2d28763c92785c19d1a510fb63d487412fe50fae2ea82ce845b13ac34d84c5098206e434790c1276a42242e283ed07d620b4005809b09b21d847f0829f020a3f04122822c906f141c42d8f151dc6010c1e144a18f4a1fb42508f151f8a3c2a250c03d0f4a1fb43d4874109423f147c794052065128626084bf215a128433690408e03141c7878701214e216c3d287ed1f8a42d2380c507007a534c2289094888b1204842885b0f3e4f1478d90b480cf011c283883700ce0efc3cf87a50f9a1fb42218fc5212a11448534067906e141c26284c30e02014403383bf0f3e1e9436f87cd0fda0f442218fc520e241d422c84448e03141c380879f077d1c063e6844301e2523c222c837278a3c6c28f84eb088a3e0c7c48f2127c61e943f68fc50eea3e3a37fc291057d111641b8445276a010cae887a90e8250143d287ed101e1c4c9d280750a0e1a6c26081af034e06e425f80ed0e021bf437f874d0ef21d8439097f3053e5fd42c297af1e7652bc25085ff031e136c2ea8121023a0c4c00683470462096abfad5d10f521d044238f3aafe70a0c1e6483780ea1a6c0d381b90d1e430422293b50b8a20dcbf5c70501d9430686090b4a9a70f1ca698442a11342b484487752135430628f8f98a177178c1df508d90824092221c5d30982130c221507d80ca3efa7e2c4c1097e3f12835c0a500693e7e26084c30ba63e7c1e14fc58cd212827cfd4d308853d7604f80a52795011e023906a9e371314260856907d5042604386f70f95011e0238f5d00825fdc26284c3097e1e7c3d086df0f8610d4bf990bb07ba0f8c0844047808e41aa084cf1b20fa015c1e84047898a130c8608f9f0a36011c78d810920fa015c1e886df0f3e216a222c4c5097e5faa084d0c11f3e011c78d97f11f8a01c41dc81ff098a1304ae8879f278a1f340258109006a024405283ed2119042626084c301ea042422290a2808f011c8608f9f098a12fcae8879f0f421b7c3e1843701d2023c26284c300a2019c1e8907cafd757442f18436a76b131425f97eaa1835fd478d94232176013c26284bf01e243042e084350f821f0c36f87a107864ed483e8067011d5fde1e190c0afeb131425f94232176581c3d087c3086a5fce2e090c0afe30914bd741618a36091476d4097a776025c13681610db95fbe2ef82d087e315a41f856298a5a01543cf9629274a556abf6c43308623772af9c2212cb609643a98852a713078404095f29eff02bc7bf45eb804200bc0614241a71209022f3c5eb0bce1af2bf5d5d10bc610d2bf4c53d047d5f9e0ec81db14c9178e3e287a28bc3178c2f086bcae63079c3669731074d5f960ed8387031d5f8e3268372afc3079ca6fc3830749535e0f3837507491ec606a94d68bb71b4c0f583a70f2a212c30a86330272537c1a286150da607ac25f838d085a16f475d83a70f2a1e4438c87d9100a54d4b53959f0bb611d407e80570f61537e1a294dea77f1e543ec96a7085e58e49df884cafbb0d04bee57df8c2a18cabeec08129bf5614a6f941cad4f04e4b5342c185825f6e07285b32fa2109aa75c345283911e62cf839309821e543cc87910fb25804402847908d902360178406811758342d386d529d50006046800101155f669f187eb8fd61292bebc5170fe217545e257d58a861af2be9c1ff05615f46a3782b0af9f079c1d257cd83ce0d2abe5c3bb08195f262cd8804af8f0a1491a57c583b60e1c0c957c3896e1a12be0c6ab0d3e172aa7dc55f0ac20322a4cc4b70f2f183434241a5822e52620d0c37504be1b442cd81a1053e06940d5879683431d8c3b087830f220d840d094fa8247189c02d411d8246001408e573981fa03ec9775729ae725ca275bceb71d86127463557bf9a1212745f348418a222102bc3c51b2f0d5cae365972aa8cb0bd4a324e5b8d92396a31ac61f0c690c4e19f8312829700ec0a556278c9e589ab3cc5472cf112be32984ae8837131420d473183f61cc2697c2851a5d579e1c995e6aa9f0e6caa7444da81a1132bdcc5b30b4e0af2bc6d78d2f7e5ee472657bf86860d1c5cd57bd8d96) (ReplayFast.packedGroup 6 0x31ca69c3bb291f12cc20653b5a7520acc05d89eaa7534ed49d494d313ea551ca478031004612d40615595863e08faaa3c8fd056a10c448553a982fa4ea2aa1c387032554a609c8a32a9a7534c44f46778b0a19daa76c1bd0759534e4fa8897056a10b4451548f8062008ca474d119a220ee41f24a4fa9a629243678a4ea9a71b243658a44a9735e2c8ad866f2ee5523ebe580c2a8af07bca3b544b949a126c51f543b8d92154c9c44f8d87760ef47c65401a802127424f8a38a803241c24c890293e318544f853b593d60eec9da840ca77f04bc23153b5896a4ea60188023017d27d62d993a89393272431e810113e94ea61dc83bb01ca10aa9c9c1c7037e067a9aac1c105614b4e1dc83bb0b4e10aa905c68726aa4ae414192328d0f482c3439250a4170a0414392d2a183169c21150bb82de503285ac0e5241542c60b48125033d42be0f7819ea15b07949ef95950625429e94a8d6ca12b4254670509b868e0d0c5d347e78fce50943ca849710965c0c23145e38bc610e284acbdf2d62339a848c2d706a542360568408a11304dc19f9584a10f5ac45395085ae225b4a841d00719f90c8e19196a0a0eb0bf41a94d6d991231fc5e996b1191d2ace5598d6d1b0141c6677842f1a0941aebc297872482142491f4f498dae3d22832c27b04ee15e41b7506387b613cc204505d89c20b4a82cd7bb09a5415e2ea82d2a0a71434b25504d8a1a14b47ec503582fe03e40904d4786ae351c1364ecf81f63b3a812c76d1f692ee62178bb8a04704e4b5996a69feb0d1c09c94012d4d3fb62d397269fc3036c240482f905e17127ead4b902393f3e84396068cab19541b9451f8a3e512a7e0c5770906101a057c0af0af609ea7cfc1372c460c4a7ccc2850b1e4ea4a334f9182ba0dfc0c74193893a064a7c7c6d72d813e262168c149b3336643f84f878bd20baa7c1c2a928653dee0f6819e9ef30a8c7c381049eaf0e4409b87089ea72ebc7a1d39317513cce0e3836e9e5b1b1c0af849d1b7d3c9630f832f06620b6c1a947638eba1d8a09ec6cb02793c86124824d0c653c6e326945a9e2b015428696309e1f08ec11c84f32c7d0a6e1be863f04be0a6c0d581b106c2567418a4f0d89721a12783c277014e5c3214dc37d04be18fc14d87650ec61de43c1954706293c061a1941c859f17541ab82ce9dc727ac4f480349197232c46480349d631c941a28b729d5f03fcbf74ea9ad460752749ce931aca0de469f4e9387060dd471747e38fc65d52739c5130a1a145c9c24e618a1a5e3a6f0c3432cfd2f365e683411cc136c627984eb0ac534b620887b69a2313dc2778562959f13e4278856294630804be9484785b20ca2041c0831fda408c42383572bbe3f3a423ca311ec20e5c1cd88471a22088463e4a3187320e5c6968847a046576c7bc828720c520de296855690070e5c1cc82ef05c51f8e1ce96688f8b078c0f38a6a8e531e5442587d90e320d1421986cb2d4e04e4bef8fe52fba56142858057277d1c062b5858e8df30efca5695be87ab1ca47c887e300b628641ea8f0d009242bc10c850920b214840208fdf21621e94380880f1ea617fa1eac7291f221f8c50c803907aa1be402d905907621434b03879f0f521e8436f86f710261f14b228803030a02440fb86dc8f8b41643948f910fc6286401c83d500b60934a10818509d61f1474b908290071f8c02d90590a1a1ca47c8804d07aa42840e281cd2c6203a40cf80be9003013c9d647e38e52508c7c847d78aca04123d7c74107991ca63d787288fa310c46b547c7886633b21eac4c900aa015c1ea47c588223f7c9ff884c8f6f1edcae847b98a32550cbba47afa06a0a1c85746f981fa03ec37c4729abfa4162380c5d50ba61be67fa90bf21211bae2e984488d37127c0ef94cc8c9f19cc34985c4891f1f8c3eb41a783be53b20b9c17702e50276022906a80cf0bd41b74019813a123c25f84c309823aa400c806707e6114c0d344958e5219d2247c45d0031112e0bc865706dd111619983ac82e705cc01a4443838e073ca2b8494811b023428241b987ae16bc21441af884610943558ace834f123424786ab1bc104060bc95288033131426184bf1d26040400c84c3097e3ac4ab58e74808f5a7c37583128033110c0d38019008e131426084c3097e28cc7548e9314623abc2fb81af0d5652c422581b9092a072421241af898612fc2628e9309823aa42218423035e069c02383dd07be06e482e84451e1d14d632786530a0912062d393ca888712fc2618e75098612fc262810107e63a4a116c0db085106e61ef83dd1e1e417484a803d036b145ca6941a7845a011c0da81b90a6a41340d387c10f9a120422145358b8214d234cc2a32cf108b602381b5045a06e628581b889031304261840b090239ca34ac04d017d1a3e3e287ae836b4194023850b003206d4a69804328423e620dac68f092e06d2347d09b08a242b229ac4c5097e3c6c21a87c30f71128605293f48033128400c8047098a12fc83285350f8210d42e0905d0a3e3dec29a883b103a1a3c8268569204a0a1ca2c468f89d61dd484690528a6b13ac9e287cd1e3641343ba84438886414a250c019008e415c250905d20ca19a428f8f7b20ca12fc3429025050e3612250c019045b011c82b9065098a12fc2e084350f8e1fb47e24019803206d20dcd0bb034d))))) (q (q (q (ReplayFast.packedGroup 6 0x6240c5444582b2057ca068a3e8313244c24d944b2b4250344f3815912de0dec0c4427f8d96079425f83b907760ef4a598a3f2b42503424689e7035e056431b838f145a10bc2168a351156294c09c8615056e35244c9411982321174be58a1a828f3f9451a41198be609fc338845d0f7604644a5814711c60eec1de83852d62127c22283450c6e18f424688ce828f0eec1de890f070a127c22286370c7a123451e411984fe19c422e87bb0d8a17cc1dd83bd10f21234a25811911265c7ca4f87f70fea1ffc42588290f36051c4878a3d070a551a0a3c147115e27241a2862e828f0e14b459547068a233a08cc3bd077612343dd86c50be612fc08c88810d421b640a388d7119e22bc45d88d50c7a52cc1bf83930b361fcc40286150c2e225c46041478db20ef41dd848d0d8a12fc28084ef09fa13dc0f284cf0fe622241bf817f2daa079426787f710961a840a38fe50c5e185c4dc889786922b644ea41478d420ccc19f8147112e25e456c8974912f1a841c993ab019603549c789d115b226da444c90f11ce240c48589c9072618f4be448818f76238c3dd85f3023222dc362837f02fe228ca438ed51112220448c80cd07264eaa444d4871daa079426787f70e32225c4c78889068e02040aa48a3806213f40f883ad04f6251c178836c912f0e4c0f284cf0fee212c2f994871daa4eac06580cd01aa229c44b83470c624b4c2a988a29dab051c0a2912f22920bec4a9d5fd21e121e643c940d289622dc2f98637088a1aac34f850109de13f427b88e3070a05fc44996d50d8a17cc0f284cf0fee212c699862f12a60d1c1c989189a6718544ab495383ca133c3fb884b07720eec3178333028e0eb49d581c10856254a4e4c61511fd21e635586370d8a12fc1dc83bb02b207242158879093e22bc48788e711fe23f40f28393027218546a4487987721aac1dd81c9085606f40ac869f0c6e17cc22288791126527c1c287f7115e243c47f884b068a3f9243cc6c5075a0d244e4850109de13f427b88e32dae254c69947bb8be600c427e8ed510f21eec4a5889305f60bd413d81192d1e0dac1b681bd0d3e0eb276ac6c5097e0ee41dd83bd093e5004457890f0202503424681e511e605640e486370d560e3c21588fd11fe04e430a8d4911ce252cb6583451da935262cf8d488f7700c427e8879129609ec343811987760ef422286370c7a18e42468a3d1206233c33c8119266e4d149a687bb089121e61dd83bd03d60e0ca4f94cd0fea1ffc31b863d10521e6c24691a3119d19c613f85f308ba0eec85d8671081a42a2338c1170d8a0ee41dd86711e9a527c267889303d2079443c80bb05725c847a14f4da1761b1401884fd0fea1ffc414879b1e9a07948d1894b112609ec857816d2c9619d4a508686a3470e0cb65954714793d3685d88cf0c7a19d41be8383118a224c501c16d215d259ea7588928ce35f2c4a7427f88ba09fc097867112ce470485d849912b5259e85d86c50be600c427e91c1093228f446781e512ce0d144a58893130a42bc0b689d904be09ec8c84967ac2e28ba338d0bb0d8a17cc01884fd0ce20df41c1894b112609ec857816d13b2231431e849903ca465c26782852e5e1fd2338c67121761404277803109fa13dc1dd83bd2dae259c4ad8f4d09320bec8ee91d5234646c42ef9441068a280c8cb4671a17651943388f4ca15312645054f4d92b61264b5091c88ce342ec01884fd06fa0e0c4a5889304f642bc0b689d909321a1a13fc46104fd111634d94cd03ca22ba13fc6c507720eec1de827f237a46ec79b91bf2382127ca0088af281a12340f28159039218dc355842b11fe106c47e427f8be60eec222944b04fe0d54338840d11f119c61dc91d1077647548e483bd23ba1b142f984bf03be0e1c26787f30fea20a47a686710c7a256a7a6cf4d0cc615a428995fd22ea0bd48d181fb215214bc298880484ff512c362827f118a23cc4ec81e502be50d4a59427fad1e512c8e4803109fa0de44a5827f232e0d5c8d194652d4357f48ba44458d8a0eec1de8101281a12340de869f088a0dfc1bc88af121e23fc449813903ca18541d683332d7d111636289e3118a23cc4ea8615027207941c296bf088a224ab47c38706fa23cab3fc8ab12fa28b2b34c3851e59592e31f863d13b158fe1c6839312962622b09c5990b36576e51189f513115676ace84b5096e286aacec8f90966244aaa3c63d0d8e19d2a96c1cd0d79519e28d968ea88303fc9d0c35705a64e84a3353a9ab920efa7c6c16d06d53b8e9da82be9407252c13d49ff85ae0cac19486a91e6527f60f186cd2a5927e60f1834a93e3144c42d420d8a3608324f7c5172c6127aea208088845f14cc117495392a6035449e49c987220e4c4ba497d87720eecb9048f789523e32449c893140600ac01180330062534c771489393d627244fe89f912fa23dc9da89ef085e02ec44941b786fa06da4e4c9f913920ee41dd842d27512726219889292fb27e4aa389ff0d8227c44a5897d07260eec1de84bf03be127c26787f30ff62024add89c8aa8f252c4be83b90776164c2cf842313dd4ed61dc83bb21814ea6b9089ee9297551c9d482b314064ed4ace89fd13ea27bc1dc83bb129616149a0841126914ed69d493b52a8e0acc50188f7070e252aacec2b72751512ea00944b1225551e9da80310046) (ReplayFast.packedGroup 6 0x4dc38c877910960544189862f022e566a43cce871cde10b4745487786de0dac433c57929091eeebef8d7f2d4d1cd65bd858516fd1bf647489a30936267a338c03d270d18ee10182010cae0dca280c2b906a113f628b83c689ef5df48f744efa2561044896448d837e0eb2222d75722650fa60f883ac877b0e1cabb43bb8d8a133a1d7c03d13d509fe31d86390e6906262fb85f5299104661c98d4880671aa434040318aa60e8a015c1e32e95008e011811929a6285a011c0230232534c504402382320624019802b0062008ca6988ca834b1b2ca5941898232062447b94d3141506261f4827f075e0eec0d283bd0dfa227c0c480ec877b069409c84c3120e58fc44f815f03121bea1ddc3af04fe0fa408c84ef0772224c15c89071262291452796c4877304e44fe43af84fe046403a83b90e321e541dd84ef075e1b3469d43b980ea09fc1dc83bb913e020449843b982321234306813907d20ef427783af2a6a045c23184b32db10ebe44982b91a2109fe08c848d0c1a04e41f4861507720ef436581e5075e25f41dd844509de09fc0a844ef86660d14bcc8892888b01d4ac283332f32219a1ddc1e50d9604e426187150e321f543fb959f2d4e5ef4a59847709de23f420c8706875f12341f481190776045c1d781e50d96057ca59849b28690eee0f286cb0c1a04e426183bd08c6125c25997bd0fee1ffc3ec96a709ee057c22283b90776032c20c8425140d13de3fb87790fe621f427784f70df6033c06688fd13ea239a27bc15902ce23cca3d96ad058e0c4c47744ef871a0e4c4a588e6888b5bf47ab838d071e0e4c4a5889312f211144ba448d891a04621f4c11907d21236a69899a87d312dc1de860d277d0ebe32d83bb11f2567420641a583b2078443e4119823206944d741ad827254d20d2c1190e4a140427781190c220ef40118033035a04cc23181a52db2129c47589a10f1626920d9c3470e4906b608c81ad133506962808033006213f40d2894b112609ec1ca894106fa0e1c4cb88eb02da55ec0f7836b0d3e1ab417390bd063255f401580ef1dc642120d2c3831281046608c8a130232069448381ad896a5f2a0d5c6d92179069608c8a4d0232234c5248a13075e227c0d2898912fa288c06a859f035906961d7889f0d8207641dd83bd13ea252c5118385036613143cc87910e4e0adc5229613035a06ac1f48a39020227740d295ba87d312740c743afaa520ee40c481ad0d2e584c52293b51446167c4c4894b070a0d14b3996830a9601d41f241b3868a5a320d6c6c103b254a4b1f83bb077a06b451c84a7281a12340ac86372e6628ca0d6c6c103b254a4b1f84c10c7a057c0dd8809034b18545194189819e0334aed41478aa65f7a08cc1ad028e062424f86c503be133c3f9878102320eec1de81b3034a252c44983af1302282c08089cd2b46253a1d7c49f0d8a077c26787f30f020ebc51e898507d2045c27b89d92b46256a27bc49f0d8a077c26787f710961de438c8445137a5634844969f049a24b2222c34905ae0c121f4c49f07d2530c51743e9868e24b21d7c49f0d8a077c26787f50e420eec1de8101094e118ca06848d022e05640de869f031a0dfc4ea83ad0666530a0d2c49f0d8a077c26787f50e420eec1de96b1068a285c51e8101094e278c0d284628367127c36281df099e1ffc3cd81b32a12224a0d9c15f0d8a077c0d98387283506ce1ce894b093e18f4362815f088a0fa424f86c503be133c3fd84bf073a252c44281b3075d111628084ef09fa13dcb6a43e9927a0e4c06693ab0272255a1d7c2b912c506ce49e83930b3634cc40441ad828e062424f86c503be133c3fa8721023200cc01580310046232c0d688cf02be06bc1c388b6835f1b140ef941a835b0eec1de8101094e2314231837f02ba045c0c64189823200cc015803100460ef40c488af025e118c25a88ca831304641de8189121e04bc23184b5142d06260f281470d8a046425f83b907760ef40c487150e321f543fb84cf092e118c09789c9280204040d788f311fa56ec20b96a711fd06260a38119077a0624222812f08c6125c25a84ab035a185450441ad90ee1b140f284cf0fee212c31785f70bea18cc3ec83af035a06ccac2815107d2567c50443e98072149c07e93e10e161b7c3e68733088e16747b596a6836704e450441ad8d8a079426787f7109618cc31787f30fc21f643fd84bf035a1eec1f48155036604e433847bb83ca1b1426787f3097e0544a6181b30ce359b451741adab3e28bc31e94d1035a20221f4c0390bea1fdc3ec87fb075e0eec07e93e10e161c3c36f87cd0f4a1bac22396070c7a5a9c40480571ed6412c1f486dc888b079436283b9077a272447f81392b0a054403a827f822e118c24b84cf0fee212cad5863283130464199834711be04bca508308828f046446d8a5503ca1b2c0c48497099e1fdc3f987ff0e321f64425879b0ce2244c2558a3f04fe244c097816713ce28d4acf8147138a0b5c182834912cd051e22286cb03ca0cfc844969f028e054401c850b0fc919c61dd83bd0ce2057c0ae8a3f0202279a338c8db03ca29543658189092e133c3ff879b0fe609fe46d844514aa079425f827f132653ac4a5427f87261bec06680d52cfd062646d8a5502320ef42318117025e244c13f87f50e420622222c13914690626489844503ca)) (q (ReplayFast.packedGroup 6 0x21d40148021110e22ec48a896b1106228436281e9011e235428184f109fe13e44aa96d511af04e436283470c2a5a44ac2866d298123560fe81ff21fa439c12389652712255245dc8870052008445d88d3811e233e0fe8201119b44448738283228522ee44386d9019600a401088bb029e023c2b68897116e232c11088991271232e4e1837d136122de0fe81ff0402437c14090f8914b032c44c8387044223b2443c2030402229444188a9116e0e1c1be8886916f220c43f80cb040600bc1008021115e097c45b888e914b21d41018201114a245449c8899126a232c48f863b1f1a24ac3c588dc9197032c0fe820104be231690188c1af5e4aca45dc203005e080401088b79f1a02fa452c081114222dc45288d891733e3448848b78196080c0178201004202fc7c688af04be230a457c1fd03fe080492d8245240522961c3837d115a080c1008f8d1185228e0ff820105020a1c122925e9143140c27884ff09f25b5a44ec0cb04020df412f91109133080c1008915070e0df448f8f8d11b9221e4478f8d10f521d6525887512ba080c100838706fa276c7c6890490eb21d44ae46fd89e213e42b186fc90eb24bc017802110ea290c36c80bf0196080c0ff82011f1a276c12f925b044226fc44b89a290eb032c14893e68dfb07f40ff977284cb0dfc1c38944844724fc4ca837b11d1053e49f899506fa26b2065c14f0196088c37e8265085e21fa37ec18d056e249c216893284cb06344934223925e032e0a78265056e032c44e888703fe0adc15a8891114a0d0ca0e8795109616a40fe86fd0a96441c2e5822306a11bf636997df1131032e0ff8201029e09942d482b1039e072415a818d04061bf44ae89f7019621d452597e313b6291c36694d68197053c0c6826503fe16a410082b50562032c0e786fd13ee079c3cc870511a2225604080ec910f0adc0148021011d21d636397e08dfb10bc37e47038daa172a37ec9ed040607fc37e8329143a0ccca0e8a290e52233237ec9ed136a233441987950e3202048448a2884cb09940a7818d141e28142168a1484cb0994381814f031a21d437e889c90eb053c0c6843308622882381c14f04ca06344508a27085e290a37ec42d112909960a782b30dfa18ec3818265148602ec41cc9fb0da629444ef8909093e5bba132c14f031a099441c8951085a257241cc14f031a1614515842d1495099615988390176099241cc1fd03fe48dc941824501e2450a391d747107240b2381c6fd095a053c06c948314611bf60a782b30176053c1328887029e0364518818d0e0621d43918a37120a3cb452596f50df9221e0a7818d13da27ec21689f690eb5d3452147038e06290c4848a3b02be514c4b04703829e063436887030e4755cc3cc842d0e4e23ec8378a1e8e0728dc482815f1b7d0cae4708f2d12b109961328313129223d41bd89c686270c4c470837712890c4e1ba838111e10b264a48a0106fa271a132c20304020dac1b681c90d5628c2111c20303fe080435086a30662081e0e782b083bb0de4be7418d81ca16cc518414f829e0aec0c680bb12fd06360a782bd040e24ec0fe8021005e02fc47282651322261c10184ff2dd625dc11180f121ce053c4bd81dd03fe47c448b9773049217241cf87990e4e5aa4837849703190996103814f12f61b1c79689830c7625dcb77849f130d088e0a782bb03fe081c49d826505064a0c0788223228509960a782bb040e08040ff925b01e24444111c245122d081e49d814f12f60dd41c18977114626420c6c6830c96260a0a7c93b122e22e40a7802903fa00840c6872305721c6c443418d829e00a40ff82010042063492d824522221c0c047418d840e082443a818d12ee053c189897304ca098c141832b115e0b2c1648222915f080c974432b9172053c01481ff00421c0c443808f010243f2189c313069225c2189c20303fe0cac19486a10919053e4b888af069225cc4c68617122e22e4199814f031a25dc0fe81ff040222dc15c898b159e1b242a9862d10921ddc1898357170a03c488c48b7915e0d244b988b9026e263430b89170666053c44381e101025a444c348af831a25dc10181fd12e20c0c180860d13220dfc457414f829e17cc0c68977040607f44b8830712760dec457c12f11c922ae87082872235053e0a789708e37023c04090e6829f053c47285f3040607f438bc12f060d1c0e48b81fd03fe1c0a0a7c5f3040607f40ff88b912e20c0c18383330692045c48b8973026e053c381c2b9159e03c4bb9414f922e22e40ec88870102053c38b871b0e421c0ca5f4723922e26340fe898b0cef2b3c2a992348adb00bc01080be892b1b0c33b418d90ea080c0fe81ff040218ec7c6898311ca13040af8971114626441b5836d093a18f40de81c70d521a7c19883ad12e60ccc1c8898d1172245c360861703b204dc24a85f30bea17dc183811711560634391871f0e321de43f086fb100a053c189958d27e6534404a856d00fe03fc11148ab840608047c688e5114622ac4c84495840608047c688e51172228c4c8898d0c76260c24a88ab870e24ea24ac1d90d8218f424e815f0929229e9429239048a451231dc1790c75228e1018201292d227e1f98dee8b5b16b41584897869242f2449c25f0b36536c2e248898d521a84a76836e910b008c05b955091031b2cb2d487d8c2e) (q (ReplayFast.packedGroup 6 0x5faa2f5c50309e213fc27c80812dad0c3e0d0830f122911fe325945a861f09940d082030402053ca4b80cb05220afc4b081f10b3651dc187822311c50c3e19980cb069222d44b2847f128509960d082030402053ca4b80cb052225244ae891505760af418986d311a222bc3c891110ec242641ef960d12a106861018201029e525c0d089db04ca271c189856d0402080c0a79497092a247a132c02f004202fc1018201029e525c06582b903e2277ca3b86cf123e0994111834911862784ac589b084cb032c0ff820124b6088413241a183420dec2b680cb05220c3c15e8495124224bcab994f10f2224ac3b09099124e53a47f94495840223da187c1a106f615b40a782b903e251dc1878265840207f490181ff24b613c427c8265123a0d2448d430f840207f41bd920303fe496c0658221118106862b682030402053ca4b80cb120a0684484859b061e0dd411188f52f320d24456890d06662374476847f844204dc30b877a861f068447188dc8593183418141a1840608040a79497019607f40ff82b911ea0c4cab9925b24061e443b088dd2132091c45788fb257644441f0960c829f032c148814f057611fc0d0863b11520c3c0a780cb092a1e1c12f82c90bd51e1e478849f13b5125647a849f13ed0b26454847f034223ac3c3863b05921254187478788fe3fca2f5c47f0c760b24454830f029e080495e85851072290a24ac0cb0d8e23443c887610f024264a7489cf2b4623ea23fc0cb08fe053c148878688ff125423f85ea892b18ec4e5863b0342125c05d888f13b623542179513139d068631d814f01960a440d0849513961e1e05d82ba892b0684065814f05220aec23fc30f0592032c12f88a901e202ec44e88af1249068631d82c911520c3c065802f00420684478825f017e03c444e88af11b9068631d82c911520c3c0a780cb040206844e3825f02ba568c95c87890f0e1e04393876710b25f9424a889113f611fc46d41a183420b24454830f019607f4a8487910ec21e04ad1887b11720a0c7f984a7246522e60178021017e0c3c31d82c911bd11fe010847e90f718ec16480cb04024ae484c89cf257a18ec454830f005e00842c289df017e11febdb8fe08343053c18788a9059218ec45c80cb11ea2404478863d04be546c0b381a10f121e1c3c089090f1e1d9c3c8847f213221ec1f38fe111f522e631d88a9029e22e44f989d70d8e5bba45cc63b059222a4187814f019618f40af88b9138e097cad187890f0e1e04393878f0ece2164bf2847f092a22441f389fb1fc2236e84c89ec9173057c16488a90d8e36fa31dc2c91152080c100863b06d6236c0b688b911ca26ec79688ec91cb080c100836b02da18ec45488e511d723bc24f88ea91cb080c100836b02da0c3c06588b911521b1c0ac836d0c6e0b240fe81ff1b7e23e446e822111c923e6a9c81eb120923be4808499120923ae24e8a369173053c10088db13660b2418781fd03fe23640a780cb04422482164c8a9061e053c101820107060e1c1648f8d11e922a6187814f0406080450088a906ea0e0445c89e4915323ac454830f0196080449c88ef0442270c46d89e504be23de45788f381e24442477c30f03fa07fc10088d891d7032c0a782912b8121ee36397cf2a1221ea474c0cb05220aea187c30f029e032c14888e1057602ec4a648e78c265c0246ac9e50932275a468c3a52ae6078c468430f861e053c0be960912d6080c0fe8949128a257436395090c7e057424f87990f261c9c41490770cea045c2f98307127d232e065829105790c3e4b5820304020dac0b688e1029e0c3c1c2894890eb177caf48e388657088448a430f840608041b5816d0c76053c1958948829f080c1008875057223540a7830f12d61b0c465836d0c6e2262465c8d510ea0c3c4b586c3029e0ae44a2863f1133032c48a82210b360e4c0ff8acf12ca22d42a986172b1a3eeca27430f829e235443a80cb03fa07fc100830f11ce161446f88990442232a473c30f029e032c0fe81ff040224e44f2822104be496c452d25f050e47b2187c14f11aa032c0fe81ff04020c3c49c8221114a2362472d25b050647c2452c0cb029e21d415c88d5061e24e4110820103fa07fc07888b7159e5e2c1428b84861f080c100836d0c6e3e3431d830b0196166c0fe81ff0d86161418788a5119747f4140925e861f032c1c9820303fe410494192e904420c3c49588dd100a127442c953c829f032c46a859b040607f40ff8201029e18ec7c688db137623b448e89c3128612741c386c30b0a4a0c91b8247105d053e46a8875029e270c4a188cb0b0a237a0a7c0cb11aa166c1c9814f122a25ac45a894512aa1b0c31f84c312ca1854403884b0aa60d1cbef48e383fa13c40ff84f904021bf692d920304cb091c2b192ba829f21d415c826512721bf413289e5040607f40a7837b06920c04097891084cb21d446a820303fa161446f814f04ca0df41a48301025e23c246fc0cb03fa07fc1009283246e4af4078825f2286091448f48d590ea0ae4065893314a2258446a82211382236c4ef837d0dfb03c437e48db840607fc100836d06d61aa4b5548d5840607f40ff820111aa277c7c68909070e236692d91f105064a0a46ac0cb03fe080412f837d24b522ee1be88a184be4af2443c2210aa655e2417c82f2a7921d60658291057e) (ReplayFast.packedGroup 6 0x41a2046d6e305ae1e1c04648ab880e15dc34148a9843e51fc29e812289634a74908828325d1116e0f786d702de4e6c258845a914b038c01a48a389661a1244eccf9085a33a244cc4312d01225e0108ed901925562448d62d07a5223e07e844889f313e429e853b00e600d2446c0a12e15222ead4965902011ece31e8499100a1fcc1dd455d8f6608ba2adc55d09a2156a29fc53f2fa911ee9e48fca852f5cf4247847a813b05bc05e82968047008c04e4535804614d20b9c02302e5220e011955090ff008ca95487b804653ea42cc0232d35068e01181a290ab008cb9f4847804652c22f8c0230be120e601195929007008ca0c45b1804616c23e2c02328a11e3e0118cae8193008c064478780464e7201ac0230069141601185048ef719a42694769901e1c3ca30473187e60b2238dc513126d1c5e16483da8dff126ca2946fd8ee61f2421c468d81f617543984677970a5ddc87045ebadea1c0a2b6c7c30871150e0e5952c861f077c18741dd8d8e0772281c2492c5113c63259734841b010c10644ad8a860f6a24ac51b1cc111360f587c486bb04fc423435b820e200a195c0230522032ca5141538272054a189c3912cdd0c3e36293dc852f129c2264293aede08b2134c39d164d09961a29672844f130cad241a183b24f7a0a7c0e32e5902363548330805f144c2c34021819600a4010802f011a053c12f81a1092a22bc46941a1819602340a7825f040200bc0fe88c4829f25340a7856d110625740f4802f03fa07fc100925b095a480a0a7c1a1029e15b4441895d0196023414b816703d200bc32d81ff04d20a4c25692832efe49e20d0c8cb061e03a4046802f019607f40ff82010342099412f925b240608841138acf2576143ca0488f284cb0684132808d005e032c10181ff04022454110925b24c20d7444c86c912c906860a781a10dae02340658313112e0cac12f893e865706840a786d70626225c01788e312350c4e046802f019607f427881ff09f208044a1891d04be1bf2132c08d005e032c4b0893304be238a046c2030402053ca4b8945011a223c01780290042247c04788c30102233a046c1a10176080c100814f292e272a017c1a1040608040a7949704ca0cac05d802f06ea272a017c02f04ca068405d89e8805f008c13281a101760cac0a782030402525c065850303fa13c401784ff03fe13e415c86d713964fd4a15825f011a2664b7a82c9159e5e841898b8506b622da2b6c0bb03410d6e0a786d70342032c4998221134e225c4e0432b929a068405d82648627283c2168a048593036c9e54297829e1b540d0942b12b1099647482c9029e0c3c36a81a1019600a40fe81ff04020084132887f1106097c4458897011e223411091ed114622da132c14f0342515c199830f0daa50ac16480cb072607f40668265122a24ac12f84c102ce246c44b88b1123a24d40f0813703761c1c3b4829f0d1a21f2132c1a1029e0c3c36a942b28ae0b2406581fd03fe080414b822104ca097c452426592ca25642608167019603341c980290042023c13288b4852f032c066833307260c4c4ac84c102ce255414b88b48627032c12f802903fa0804010808f0626225c45f808111550c4e06580cd06660e4c4cf88bd0982059c0f08081133a04e46e342c9840608040a7949713c2080c100814f292e230c19582030402053ca4b888f061e0b2418989b0865706841018201029e525c199834528ae271a189c2030402053ca4b89d30daa06840fe8995112e271cb9885f30e2d0b261018201029e525c44780cb0052008448f808f0102088445b894484cb07847cf835704c90a5e09c81e10102371a14ac33f10fa1fda132c0cb03fe0804110808121f1088e259949c83430684132895d052a12fc47081df040608040a79497128a0574065839303fa088c189835706b6252445a89650d960b2419983491286185c43e8f9f052e201a164c14f040607f4164429584ca257447081df040608040a79497128a05740d081fd0ada0a4c4b089150cee2592149c2030402053ca4b894503fa48441ae80cb03fe47c414982950052008419589430bd6252415c8883122a1c6c45a45eb897e032c1c9820303fe1b4cab987990f2206ec473880486570cac065456d84ca257447081df040608040a79497128a06840ff856d0bd649841ae86ff0ef649fc2598ff28ef7053c24b849b08fe256237fc8e101962524ab987990f221e3c3b087b112a2036c4658fe107ce18ec4ac9397129918ee24d88548bd725542f589610d9e245445a89650486091412393d48bd70ae44a489150486091cba78964895b255448a88b512ca090c12282470d964f52187c6ff019509960d082030402053ca4b80cb005e008412f89db04ca0c3c14180bf040608040a7949711bd0c3e13282030402053ca4b80cb04be23c40178021017e3fcc2569573138e0ae418744ad840608040a794970f321c9c83789d70c9612b434186d51bea277c21689ce861f080c100814f292e277c0fe891f0cee2782132c2030402053ca4b80cb04be23c401780210702088c14089c713c21b2c05f82030402053ca4b89e101965e6415c891f06660d244ef85532be626c20d0c2650342053c065830f0572257448a8883019a17ac3b4829f0d1a164c3818955116a25942a593888bd7245415c88830bd6032c06688e103be)))) (q (q (ReplayFast.packedGroup 6 0x99c7de81f700e623a419985288c8323dc85f87ce8a53125c0e281cd033e199c02d80d10be61ab43528683203e41ac29497af204e419c143866f1a5514a635686a5092e1a0c25e84c709923b2c7be8f770a523e6c1d883bf0cde23b43cf8c6f18c6316c6348c7518e61ccc3678fe50c2a166432093f8920b1184039490389322f92133c05f1f7a016c03988e905fa0bc433387cf048e114c13347cf892e3df47b685290a1a15761df80411d9d11de0208fd484cf23dc7d1850f2c223b5c0c3902680bf01cc229846111d223dc02f83e307ba01cc22984610a9617cc19982672ba21ea43898043092e07140e6819f098e1c94bd786311206241442881870fba2c9460c8c1702421104acf4267892e07140e6819f097a131c2648ed31e823ec482a902720923bf40c382450e4a305460d8b25183215743188419099a11dcaeb405f87c60f74039845308c223a424b81c5039a0bc40cf88f703ea24347a08fb120aa409c7f790491dfa00fc7d183b7030e177c02f87cf048a0484827870b29de4e943b686dd1fa23f2c13382d2921b574402197af0f521c4c481890512173e8cb0e49059f5a091477c49039e4e091476e48f7892e3c8c7be8f8b0a5203f4436c0410242517c1e044a3850e419a106cf3d050e3d62105cd231a4a12646954073841621b403983dd20fd01ce436820b00e60f74824407390da082c039866907ba41ea039c8f70a32582c3d2880f041a082c24b89090946118c1ee8072894742fc7978903120a128a484c5192ef521b647b820d0416125c1e4886d121214640398f4108c6582c85f890b0baa3cba039c28f092e074435983e300e6103402580a51d2e13fc01a81292075242e28c95c89213082c47b8fc720da430c147849707c63c74206824507ce56e41418fb890db125c7ed88f7041a241c28d828f00860f1c3cf83b303ea125c3348fc31eb214cc22a909d0ba621b42064907a0da23fe334906691ef083410588e91ec63c8c4818fa11f3619a447f851129de3da447b83dd1f01241627d8e9691ef0ecc29994791eed083610588e9041a3e847b18f9b0a2207dc47688f707ba3e041d985330e5e1e9c9f18f7c91ef174c2ea88f71f15240eb4a828e91db15a42b58f8529de3da2106c20d0a2a1464861420d807e082c1068fc7218623b439f975f048a23e61f18f1c91db1e9c1e3906c908b125c231420d822e125c74d803f041a3edc7e190bf1f4a175446388450e8250147d6420d807e045c105849708c6083485f83e3048a3c5c77e8eed0e771754460420d892e118c85f9611041e41b48338fef0e7a19a42ea86e6841723a402d88d31f7a23e4123820b2c22409a105c49711da082c83690c32c160a1c3d487410419082eb089067050e082c39e873b101e4fac480c5ff09c2516247cc8e91f7a07dc02d88d301a23e847be83b111f2199c47f8f770cda3e6ca3c8f6929de3e142b493c291ff17342e984a31f1523f63368f7691f33df424b811708c6586c85f87a91eda1c4c29487f091ef42fc7b648f5951a2a1424c8a8691e714842f295c505cd23b63368fda91d3508c10a82fb009a428424b828f08c6131c264821909d613b4227802d2b79238e10f9491049a3b92281c5032c0d11e6a778f2b05063d62147c28f1ba2125c0e281cd11fa3e54479428f851e11e447648e1ad9a54da23cc28f08f223ca147c6a5098e0a3c19988e911c642f44708341116d23a6147833328ae11e4473ceb11b8111e624b88fc851f23a426388f5051e125c26388b711fa3282239c12f215d0a3e263828f11ee238c2398497038a073423c819e8aa32bfc24c8af688f3424c35b86a5022e56bc1f185ca851f125c23988ff08f207ac365817d038a131c0978dfb11fa3a4c84988e711c654bca6c861500fe1e543c983a30e321f64425875d0aa2094c0d6959f1fca0a3c33487e488f307ac36584c7099250746e68dcf1b962dcc30a81390e5211e447c48ff892e131c4708dc111fb1ab4352906891f701540c248f99b1e0adc56148f59d023a3a470ce470932393a45bcce70932337a239c47302fa23d4479447388e6238447a812f116d23de24b86ad28b523d623984972165238e7d78bac91c3131c47088e3189523ce26388f191d63a2473e849d189523ae4778c5109323122474c6ad0d4a125c3414473898e125c0e281cd08e623ac4748e891cfa12740cf8c4a91d3131c24b847311d651a426384c911d2126447848e9899223a2477c49b093e3a0a45bc4c7116e375a475c6ad0d4a114c33e4473898e1324a1c84970d5a1a9423988eb211511ce47784c7099211cc73f8e7d11e310b473448ef892e1ab4352909d11d71a0c47548e591ca3742476c4c72b8d23ae26384c9289a51a4473858511d310b473848e79aba12646b248e59ba610b46e548e3885a313424d8e7e91c3131c2648e691cd6126c62248df830e40c246dc05500ae061246ac01b1dd1234e285850f1f4123462e985d520aa42fc7f74889a0062ca41bc8b2a891b0d244448ad9065a1a7c24648cf803a507a465c3950db2179a462c2b910b9230e2ea85110cd615ac2ff883b27761db46a348c18a2e19a445fd5c9078522f680382ea9173147476c48b7adfe374214fc29f0d2654da45ac64b2cf9157609b81390ab9074e12f97532b4501ce0e881d300e501ae037806a915f1274be248ad8dae) (q (ReplayFast.packedGroup 6 0x16c850862900be3c7400783d508a20fb478485d3041914a65498cd3085e33320b2c6272846286402d8165001e0f5435b86ad0d4a1324026892907da419c8138efd0cfe41b4284866b0d66102c2e5904f0b8234342948ea48d67003c1ea84c7097605f422887e520a9189ea11805b14320134494800f07aa114431383cf0c823e8a1e7c05b0a1a286402086a50d5a0134494867f078e1e9440787a90e261e7c3b683b1001e0f5435b84c7024205f425d840b0b960f3c821909d0ba63bec1698ffd0c830bb410a43cf8f464fac1e79081206215a43358eac879f1ea438981210f4a203c3cf87cd01a2174c42086eb079e40ac3c585690b82290439946278d4a1ab433f850d0082003c1ea84c71e3a430c85290472c0e03f43d487a30e264fac090817d0976102c84785c11ede15a41c385868ab3174c7e44529849a104472843cfa04e5054823420d9dfa505478e41d187620ecc82441c580ce3cd20c0c02d04f9019e007845f07a9017e007845d07a9003e0e28461038a019c850805b11a61154007805f1efa3e2c7d085d30df1017e00781c508aa019c850805b11a60344128961120da415431485d303a21562007c1c500ce428402d88d300be3dc48049611048e094c0c0800e83a3019c0e290a100b6234c40c88170f4e203c1df95bf20d9071635281c500be0eb435981d100ce048c10f832f10ba0834033866700be114c80980fd00be019c02d90092c361ea438980412c3a4012106c0670cce016c02f90092c361e944078845204242fc7f485d5118e4072044c255007202241e788fa80cf0f8c0338461041a41b422a905500be402477e85291efa23fc01d824f0f7114a64008066841b0f8c106806708c214a44008fa08a53083403384550a2e20047c58ee510b61e9440788fd2ee9128e3b68eae841b146cb0884a300ce093c1f1846111f2146cb0587a5101e1154784820d2ee9128e033846100be408422a90130ba60f8c778803d0c4d019e1f18066861b4f8c3cf876d01f6128a033c30d092e019c23190bf07da14a47af8f2f0baa23047ac4529a17e017c29490211fd21754313c8c1203914a685f84c70a5203d407d844f1dda40042e6814d0a2e4f8c7ea87a502fa203c7d58b308a5314a4313876d09463c74861814d2a89189e385879f023e4f8c0a68f1c8a533bb4800851f829a510a251c5d52c86145c9f194430f4a0cfcae7430d83a2017c359849700ce118c85f832d20123d048368fef01f6175428f830d1dfa053408f87111086128a186c5d501f6017c80494d51f620c347da876d1076128e463906680cf019c251851f9e8200fca118f7c8947010402194231e450fb61f68041007a3b721f6cf4100723bf2033c45307da017c24b81c5039a132403390091e82415407e819f204e061c090870d0de60f8c77e8057029a0214599842f165d11e6baf906680cf019c229851f11ee114c02f851b2c1658443d4871308f20f8c251447980be11e40d985288a3f125c0e281cd033e1a9402f83ad08a6131c306830116620f8c47b95d12f5e1ea438984a30a3e14a6809961f2009147e42e814d068e0b5ca468ef889473cd41278edc88f354ec08e80fd11bd019e1e087a90e261ab40e684790c1a019c17a81d100be1acc1968497038a07340cf86a5075a1ea4389879f0f9a114c251851f1e963cf479797291b1a126424d82691885147e2298fa3023e04840a6818707c63be2251c05f1e6a40147d1818710d911e635281c500be0eb422984791b6e23cc79a890b200911e628e805f092e0744359832d065e14f444b949287db0f7402f900b209211e423084531e8a41cc02080fd07da3cc41ee879d1e890fb61ee814d07d911e61ee84791f02412402f900b092e41fc28b84a308c63d1485f93e31fe21e7c3d280fb0baa1db440794432c860cfc2fe44a387ba115483985d30946230483d44a387ba00f4b078efe88f30f74824851b2c22017c1ee900b049e0fb61f18efe851f0104798879c841b3c743348f1682cb147c850405f88f2087402f84530c8223da02fc20d00be087c23c81230a3a114c35686bb0d4a22a414781ff092e00fc0b2860705e214147d1840d0aca53bc25183c110da061c82183ed1f99128e82a8fef204e419c7e884a30a2a0d5c43a4165841a00fc0fa805f043e11e4091851d292616dc22986270be614a426494a5066612f41a7830b062e3e8c47490491da63bf482a8fef0766015c2ef82d10e4a1dcc31887110fa61f243748851023e04846c68165028a052424d81bb1bba033c21d48e988f2114c106805f069e0c5c7d1830b007e0f043cf87a90eda1c4c090818720623abc7f5420d88f208743208f230c823d0410695fc88f31904294828f0992017ca528497098e118c85f83e50a7a10344749423014a3a5ca19823f09f636c4185844f056e007c07a80bf02fa23b47918f4108f257f2476c86d20da3df47f789072c864ef448448e9898e132401280270f9f5554204464180be1184294828f0992529424b86ad039a131c1f2851f081a53bc052840906e215946d885b70c820bbc18b94e48c8319048368f7d1fde409c8338fd10506230a320c6411f36410c7f182812bf9190624b975d077e1e8c9f585870cd23f6a294c05d00bd099ea1084eb020901ce275942080bf017c7de805b11d224143338073048e1902039c05f120a) (ReplayFast.packedGroup 6 0x1747de405f80be1e740e6405f879e017c1e787a110260f440e6805b01a214342ab85c11f36016c04480490b82086429090c287d70d142ed405f8112583c1e8805f1f410f3e1e783e301110f3e1e887a110260fb41f581cd00b60344a3696190c523e6c0e6800f07aa4074228909d01fa0f3a1f6c3df01110fae0e685170f42204c1e88f8107d6016c0688f1087d7583c04443d1af5e07320fac43f0c3211b20e8ce6f15fa10bc74341cd81120f7c82481c5209e074402f906d11a2419c28885690822022435b86a509920f8c02d85cb01a21704512872f11221ef400583ee813314cc399408981323bf40e6808900be3c7428c8f17078e1ea43a094051df1073604c808900863bf204cc05f01320224127800f07aa117cbd78f4120da053404c8089049e5ebc28c95b5041a015c72840898112003c1ea81cd08be3c8a0e6c0891dca026400783d5029a017c7d084511efa5e447c540998132071478180891f0a0714827851b007a0f1c84587a90e820f34143902a838b003c20f83d48133026402d80d1011207147728f7d007a0fb428683c70f3e1e8436f8813039a10c4208855711c63b220e6c0891dca03447b58ec911c658d47cd41c581a2022428781c500860f1cbd7879f04a6238ca4886df278a548420883d32c0a01447bc8eea838b034477e825302961ce4409963520cd02660e2808907ba026477e8f7d209200ec20883d11f6207d483385690a2a084439b93c52c0a0fbc7e8809103990f4601d824520321ed43a0847883eb419c14181f51fa102661ee81c5011202647728eff0a36010c20883c70f3e1b7c9e290192c0a3b9c77581f58146073204cc1c50132022401e81f507d65744bd787a9048a02043a083cd097a15a414382832ba21ea438983dd001e0f5481484110f6e00440488f0b07a2073408f8f2687a3047c79541cd8d5a07341e844bd87ba41ec04481c5013207d41f595d10f3e4f1436f97af00ee091420883d32c0a13643db80910d5a07347e183d11fc50fae1ee8f811f36104435681cd0ad227c43cf86df278a4064b0283ef1ec63da404883d1854651cc13b831706dd07d61ee854b001e13240fa8f8100ae10445808b03160e185436586331f36214438d87fb03ca133a0fac54b001e0f540b095d10f3e1e849e287c303ea0f4435984b50f710f46ae887a90e820f7437941f587ba07d4208907a83eb581421c8fe30b6e4f1c7e14099801e0f5404480e901323c5c8338f9b0c3600f41f6851b078e016c3cf87a90f4a1e841ee845f0dbe1f343898741101e1f0c83d845d08a23d641e68411218642741e984390ba603f4bba93e1089214bc3618387105d02662b1800f07aa02ec07481c501121aec1ee80991dfa3df4824851500ae1044bb68fb103ea1f043b693c52c0a3f44151845f28e611747a0830b062e41b4b218fee83eb14f4208851503ea15a41da84c7099210e421b85b70b8616ec6d8942d020a41b47e888d1050621a44488bf91ad214c4a4a4099838a03a42b186bb07ba152c2b480b30176022425e85130f1627c43cf87a10dbe4f143e183eb1d963e0402b8411203258c438d83ef07a210dc12c813903ca026404a874f0e550fae4f887a90e821e7c3b683dd001e0f540b083cd05061ee47d98fd305461174a39827720fe0c2c18b835507d63fc23dcc9f10f521d041e682870f421f0c2b4800f07aa132420887b7087210dc04c85c30b0a069c2598c5a8f1702247728eff008610441e387b70f3e1e8404d86df0f863bac80c84391dce16dc3a9cdb102091aee044805b20d6170435d83ed1dca5744bd787a111c61f0ca90841108711aee0448efd1efa236cbb8456381d2022435b86a509921aec3a9805b0ac6172c83585c11dfa3df47eb976d1ca11d4e35d80e9001e071404484c907ba1d4c77e8f7d20921454208976d1b9639ac7d88ebb1c860d2415994728ea70f742a586bb01d2022426485130f163b9477f804308220f1cbd78e671cd639bc3cf86150d9618cc36f885320321d4c12d478b93e21ea43a086b31f021bce1e6828720511ace00784c900ae1044359871a8d7703a400780890992419c2b1854b07ba3c5c7cd861b20f6146c20889370d67399c7358e6f0c4f079430a84e48ac70224264805b07da3b94bd7949108af52941f243ed8a1a0344044960711b61e7cb1886df04a6238cb1d8ec8878b13b42b141c5838a3bc40448f71078a4024bd78081201200ec02f90212b2e1e843e187a5101e1ea4389879f0f9a57f428d800f07aa1144809901d01fa174c9f086eb2eea0a1c2c297630d82563c21d43c5a012003c1ea851b296e404c22b90bf204205947f4420d807609147a740898112003c22883d482cb145ca55408982ca0224809805f02ca022481085d31de2003c1ea84bd08be402479a83ed0a2e505427e80fd0f3e1ea43d283c5274a1f34389880f0292223cb4981210bfe057c360820d07923ea43dd96a7049a01547fc8f3f0fbe58c40668f56841b003c1ea805f02ca022481085d32012145c778845f07da13f43d2880f0bfe3cd407e87a90e2604843cf87cd111e5054360815f2d2618541e2814502921e843e1900b07ca3b4400784bd0a9618cc42887fb0376133c0758419086d0226313820d00be508c02d8a1904aa02245a886f70c521ea4b03906c8c4f08340a694231431083602f8f1d2846))) (q (ReplayFast.packedGroup 6 0x10e421d858708261b143318383070e1a74ba88c088d1f4064208868e8adb15b41ee803b050e0adca42857909f6577c2db80e908f227144d0824500aa021c37893a513864cca4e2c0e924f649e405788fb082249f22b6c0f107ba15b24e0c0f3138115b614382b7015e16dc074856d227227144e3c79f0f82574421c8411228d271605786df203244ea2b6d0ff2202440c021856d0785270e117830b1319270603584ac937f21541a847ad8ae21eb24ded205050a48aa4dbc0f1136d26ee9008285243526e68f6828523e126dea1189b5a1c20a1487347ad813610443d6901892ff25fc14092cb259a26ce20885e32ba125fe95e934112fe4d224d8d2b105024c524d7c51b135a0914b1849ada4be0a0494149a781e2446a4d2c24f2ed1268e92d89a180aa0914b89499fa2260a0c874499da1d60a0c88a498b8af209e24c2c985131630a41be8c42810b00f4ad8808493370e64282892d087e5bb24cccdd11d7637023e5c41108721f043e593c50dee4ec40424997882223ea4cac5610abe08042e485c71f7e0c7c012894104ed264e2bc81c492b35e4c5d0427584020d4c4ac82d712821aa4496836f04ea1ef24c8d35b267647140b292e8931f13a4b124959873209e42f3857912b1263629c862293170dd41c18c349313222459c49879d2638841be8e4e930b0e041c3837b1c55260e36a867e9303132421f830692ff026c2b88d2c92fb0784543497b826e57d4ac6400f872a003c264846292f3184c5e04939899224e24bbc4bd285925d629e879d11fd25ce364863292e31b2c3608ec292df145c28d975d24ad25ae28e84c90c212236025888c8fe31fc40e249679d7a127c24c8c6492830e5c0e281cd1281259609480348afb1aa42be4963893e30ea2bec57d12592586af6846292bb195cb3d495b8ac6031a48cc0251231256619081c492af0fdc9e549558f3a08e24a8c92d0389253e05b88fe929b5c1c0a1410189761144080494b893e530a4a4c8a9047d251e0e288a9125a08fa4a2c31f0389250e90f84112441045608a8034928319442824905920a399249fc42f1c8524f60269652922338044888e5c9277079453149398a62118a475c8eb28492476279891c8df3142c37c4933aaea529a498d46f081924b6310861f0a0924ae29a8173092524a630b8b86924f030c0a18562924315dc0e2491f84e6141248ec4fb0c45246e27593d8923300b40a146f98baa1be248bca5d158e56bc5654915838a0dcc21f8622922710fc9ca407380e65212488c33f1741243e1c38ba6921b30fc1bd8e2692172f14090490995ba0df4578490781464192050c0a1017d2416702833f174d10162a295948483029420280c709e650dc120468b81421a2a120c21f1ec206143c3824091ff08fc4418787030923f64418f7a91f7144c47cc5e310b523de0e481c1033d23ce0cd81970309134601e805509a123b6051857b28de222c20448e9a3f60d4a471d64707020e0c5f644d1810e58c437884d121711a3e347843891bf178cb03456d8f4210442b648dba45e104491648d38a1a3f62468c41f2e0d232e02a852d2c79225e2b180c288d703cc077818488d31fdc3f987d90fc211a42358691035211f243ac0c90cf921ae29a881690d3042c0a148459ca60cdc7074843887e0b9a417cded1bd610b46ed48198916205e2bb840886d30da413e48038ad63e62400c569076a14442e993fd27ed1fc629a81228fa702cc01a47c98506487a3e2c1750f7b05c401a44c7898e5c1a14ec59b0539123616b848c8f73129cad447b786560ac23dac2a3015d1e76036806903091e2e2168a6a8de700fc27e87a5101e1e7c3b680fb0baa1bcc48495f105a11bce28d94aa8d7b1fc4a2f84fc8d7723ac75d46b781ca50ba359c6cb2d3e4f4c84446ad8156061234dc63f06fe1a6a352cceb093233ca007c00f119501ae007806a8ccf003c6c94661801e51aa29fc00f0a7d186e00796608c33003c8424323801e0c8a2f4c00f1d51179e0078f068bc3003c7c345db801e54fa2b1c00f2e2114c600785e68993003c2f04241801e0902263c00f2aa512f600795d288f3003ca31443f801e17a220fc00f2af90fb60078802821b003c08643e1801e1f121eac00f2a9d0f4600794dc879f003c9d941d5801e21aa0e6c00f282d040e0078102838b003c35e4185801e0752091c00f0bce5972084c045280d022600781952cc1019e213954a80b7104402b81090871003e0e2800f00ce073428d805b0112199c7a383e11e8a582c208879f0dbe4f1480c96051e4e41f4795400f80b6073400785130a2e3d648288f9a801f016c00783d50246117c333412381120f840e281cd02460194a118f811f0a0efc208879f278a58147bc8f68824702241f081850246508c7c04185a8463d8a091c1c5284607347c283bf27fe4062068c4e109b6034202dc08907c6016a068c3ef00160f4a02fc4e10bfd016e0e2812300b607340208fdf01a2422c3d2880f00be022400783d50496091c8068f850cc2423c815884108a24202068c05b00be022406883d1030a091c1ef8f8081a30734020805b1fbe1e7c36f80d10b820f3c04483df20f503461e8942100b606140fb81cd0a1a03440208fdf0f42204c2aa87a327d60ec404484e90a42578483d907f0ad206242c343d1839a010402d8fdf0f3e1b7c1e7c0892032) (q (ReplayFast.packedGroup 6 0x1a74142925908064a9234ed26908064c32331d2af050a4c4a30fd10f050a449a130d32d0a1e098227fd2a324360a0c98a4263800e03cc07780f10bc60adc1e99679057216dc07495df290a572c03981d50c3e01bc27f841f06a2231488388e324364c4c934931504c6449a30fc2b7290a13cc07780a32a960f6c1e945e38d423e4a2b6c32f06620bb41a9453389e60f6a27fc5e709a30cbc84883308827245414184128947010c296824711a5104692992d705024d5a13ac2752235100e01e824087a7001c1b9c0f107c90c9ebe3920c864715b44da42d590aa5e32156c78706a1098e28a82618076090612688ca84132d1c6788345199905ce4d48554824702b40b9840881a3178c1e1400787ba001a02dd7af2639001e00385610abe508c2db80e92c1a03c407782b70b8e1724079805b1f2e43d49228057041207fca39950d0616006c01280270f3a0344924824110d6490405d8479007a0c94496921707f205ec0918355249a03fc2ef861f07810346208830b1f2e10e43e086df0eda4f141e980d12c0a136490783ef2b960c8c008835505aa485a104d42300b6001c15b80e90b6e49148fe868f249202bc90780a503ee03c487a805707663e5c2e485c7057258342b0855f248200f410480bb0172102c92882ad00425e8c43589bf08f211ac06b8327006a03d4088810f249a485c1e085df0f3e1e843e686dd0f86112413182610876126c60342ad807a015cad880868413001c078942300b643d4920803d056e03a42db924523fa1a3c92480af241e02940fb805707663e5c2e485c72c1a15842af87fd2862100c23c84fb09fe0c9c104801b003e012c8bc82ad2f460dcc244924d078203f43cf86dd04c609846cb437388d60c840a142ad89a2097c65e4209818e268c0b7846a80b703cc2e485c7056e03bc078960d000e15842af80e9041207fc10f94732a1a3d84185801b00a2009402d824110d611e418f8325125a0fe409182ad00760dcc98e92f526ce093cb738eae855b453489184a322ad016e0798209043e3d8415b950d0f3a009c012805128e607fc2e485c7057203bc07880070ac2157c2db80e9055a016c2be8479128221ec29a817b0176261c4bf933a80b700ec185821f1ec217242e385b72b962654191817902460dcc9ae9361263a093c02d43738a365744b18879f049e1db496e8eaf26490ab68a8914d1366454a104c007055a5d9401d82b701d216dc0788209015e0ae44d7928b26ba14cc12280870de24e94aad830b118a0d4498e42ad81d216dc00380f104120adc05789a704eb0a048a1420984ea00ecbb28209010e1bdc3d495d126ba4d84347928a84130824122928b251e4a4420888f884eb44248a8868f22a5001e0038275056e59e213ac007055a0adca86806d043e3d8413a846b01e601a40138025003651cc2af960d03fe15841b9824110d602ec23c8325125a0fe49e6817a8c730d1c1a08c408c3f32e416a4373856e5434036821f1ec211ac2e485c7004e00942af82b928e654540ff8561284616dc074857d0a86250443d853502f602ec4c3861e855b001c05182ad057209d410f8f61284616dc07480f101de0adc2e480f31f7e0dcca3995cb015e01443ce80bb081a0c2c4ca832302f2048c30f863908ba117c259975d060e238c3928663247a48ec90e81b30f95198e47d8937068e250a31cd0eb21da438c87784110dfa3aba30fd0e72456236c47d437381de0adc0798fbf2b9601b44684275800e09d415b950d00d2009c0128051003651cc185855f2a2a0a1c141960d043e3d840ff8561284616dc07480f306e609044358479063e0c94496861f07f2113c31c8663134a4a92331c2832ba25c4c3cf824f0eda4a6c75792aa8c730a0c4cf910d222e128eae88cb91d5d0dce074911125664ad44cb92b684eb09d415b80ae84eb001c05182870a2a087c7b094230a9616dc07480f101de0adc07981051f7e51ccae5832309f6006c028802700da1e741858995083e031c0bc840d089e09d422e845f060e1c94a04824f261a4b6c98b86f3235509d60749139223e44f425189c6846348bc3d6922c800f0f7434e8007284609d44de400786e61a74a1197892c1a03a42db82750572001c00c85610abe0ec428988fb10b65c4c49b879f0f421e8c01086df274a1f0c9f5843b03ca198c052886b08f2184c11881f90ad60a142c386c513723dcc91682490a66106420b940b24361ccc09c83510c720c84a1f815908d50c9e052832684635e2400c8f6523da481c12485330832502c900813906a20c2c190823108d642640ac95e48cc716dc47d8663136e0a1446d49b7a4121a3c90343738d3a09d44db432786e60c9a4d1c7871319245607890de8d3b0a1c1418275256609d4074869d050e0a0c4d1469d84ea03c42b64373838e05c40bc80d7006a02e4a1c432788d60dcc19389148adb0a0c1439110882703c487c42758ada03c415c85610abe104c1ee82b7015e508c2db80e90b9203cc13a923b23e61a3c91e4275af120adca4285790aca02bcb6f95cb0b6e03a428988fb10b65c4c3d193eb0b0e198c124894306a20d4cb8e96e311b609d41c18387017230da331d1f5082247da209c2b7015e3f84a4285790aca572caef825d0032508c2db80e921d2437c76f90ed0a2611e4309868f21d627040b690e7077e1e843d187c327d6) (ReplayFast.packedGroup 6 0x1aac34141ad800e0ae44d4941d0f2a212c38c8ebb02520e9409586d3035a061c6018c050cda560a1dcc007057226a41dc4119800e0ae44d48119056e03c43df85eb0d391efe75d80f1056e108434ec215097f1fc488344218252125c46d41198572001c2108d51000e0ae42108b5b1aaa0d4c199811917ea353c00382b90d3a05fe09c81e5097e0adc00382b91a260e4c09481a112961fdc3ff817f0fb21c24b5380d5079258346a641198572001c2108b5b06a60d441cc8d4f02321a762f58d5682330ae40038d550c2a04e40f681e50d9612fc15b8d1300421a7409787cb1bf63decaae8d3d02b2353431f81188d775b1c6c2412b97f60e146bb4125824a04ac01a469d816202dc0cb82ad08d5140636686c71b151086199842107730adc0038d831a2e2d8c6b983b90d9a078c30a83a70f2a1e443ec884b0ec25a9c79083c90f6258346b5442181e20f941998ebb092e0ae41a980f10f2e0ccc15c8353056e59e428083c9283a1e643df87950fb23aec24b8129000e1a7446d83a50d7623ac20694b907ce108468c48eb9ace5a9c6b746bba83a1e443b086bb1ab232a468a48db83da02ec0978dfb1d251a761998ebb092e0ae41a983510252008415b80db1fc2169caae80af0d3a03cc7ae86bb0172178c37946bb8d76401c615469d83da04bc3e543b99b062d8c1dc8d72874b2da41c28b22873f3fb42e541298252001c1cf854b137e2cea1cfc129000e2cec00382b9025231fc64686cd073e03c42db80e903c60d141d287910ec226e434e439f82520ccc00382b918fe32344e4879510961b341cf854b13750e7e15c8333000e04a459d8c8d18fe078c1cf87950fb203c41f283c92d4e3212468d0e7118b57f489b412981e204a415c82b7000e16dc4d49315224e4c3401e851307861e8c9f58eef27ee4a8c057930e910b2214127824923e12216873824321f91fc6b3c83e48fcf1f9c3f89235049e45023f8c25104aa439a3f3d3132436094c89347478e8e450412492808e8f095412590fc8d3b4c4c98691270a1a1a72132c265243647c4125923484cb23441288243250104a64e289c70252001c01082b72c1a15842af821f1ec251cc18f847911b614d443d950d00364eb42a5833305720d4c132812f08be10344774265af021174229840d1ac6352c3f38d5e82532714a1189c701e20ae41a8971d06a627144e1855f0ac2171c19980070042099417e8129026204bc22f899f006a02cc052892b1a9623ac6af426581de03cc15c835306a2157c2b085c90b8e152c19980070042099423c87470fe2273443d85352e36118c4e785f3069635446ab89630c4d099619980e90c260c8418d892d08d60c1c442845d0c1a5c6c132840d07f223144e783a31aa2258c6ab49cf9aaa35f460196691b15273607780f30abe158401084790e8e21ec29a84bb016602e437949cba19e460c122916e93931b341d049c787ba271607883e5056e03c4b3c97730a030ae41a889c50a0205041ed84e92841140615c8353056e59e428049c585720d4415b96790042169caae89c5027e01347ae8034938b0ae41a985018bc614024e1cf611dea09147ba49b9800e0adc4dc8c76937f001c64682b918fe1b341a283a10f2a212c4ddd7df190926e610f96790f62583464149b790aa0cba4dad0ff048643a24d9c5132f76162a4d7d31d2bfa489a4d6d449225126a64d48d5506822d9a4d4c343068e2d6a4d3d5eb04212696b8a89a491533d84454499f8a961b5443d971b133d2696a8c878e933f19f40e284970c26189c1d18ebb1b05073627984fb0c4607324cbc5cb281e55a2477c8ef132d09965ae8d4b04ca358a313cd511a9e35543138b5a91df357c4778bf6932f357ca458d4a932b142c120497fa26e4c340a691b8922b44dc126927891f749ac126912891b750cc012886a91a349a41239312919724b426848c5a4fe4cdc9198161227d1ff6608838318411f2e0108885033d1d1e05880b70de51d0e1c1941d1a111bf67ae83da82e714b40b946578cae58ba379c3990f0e00d40c2810f06611bc636294ce8aab143483c85548d73334c6838cc317ce1b34b7746a79fda0f92331cb4519ca3384ad78cdc82e714340b9461f8e4a0d1c1a18b708aaf12549d44411a12a332a1e9c39703090c9e5908b53168659a45a542d5864e0a1c19382832575098e22e867e84c31a9c35c85ca800f001c2f182b707a659e415c826106a6098c0fe9421009a1404274806f055a0f6c7f68f5c84c7001c15c826106a20c2c13180f1056e0f4cb3c85b701d20b54bc582750822100c02a852d1e7e1d1c9d286f50e6e2044043814b0aae00e4285917920ea495a201c9ad23f90b5615c826106a20c2c13182b707a659e42db82d50806142427b824d0a5a1d0c79f44f793720a0c143925a88070b540038263056e0f4cb3c80e92eb65dac19342d584c603c4191426184c6001c07885e3056e0f4cb3c85b701d209840fe9421009a13a428382d5118a187c20142d5865e21fc03780a51fc20f6a130c263000e03c42f182b707a659e415c85b701d2198c16a826084eb09d487a4261888a489c13084f68cc7001c15b83d32cf2178c15c866305ab008442e82d5065d198e00380f1056e0f4cb3c82630b6e03a422297a90a1213dc120803b1375100e93a932d2266100c98e4501a526140230fc61f0cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bee286851326592bde01e804121992bce15d82c501de0ac24d8c9b1244d2bbe08582ea95bb028c0634601814a10322fdd21b048a49a226ac60109aa17ea4edc9db294922be2c286c3115d227e253889e92cb04c44b247f9885e35ba349c3f5081919e62c281e50d96127c0d083870cf21bc43fc86290d2620aa569c0a3158b0a9cb874335958a2dc419a8b6e958b0d0419d8db295772d540408aa2952f5e5c9144a958486431a542c79d2a19299e24e8b10857b0e5415e4a5598f206cc5aa4a53a26a294689786692265293e8729127050e44ca526c10b05d11ef6b3b8ce286df211c211436d9a0e10cc54f427186da0dbc13887bc94835d2c1d38e5b1d810e6e5208e2906fe3992046c08d057b0e6c15dc2bd0575292ea3784268463480c11891f0811b02341a94a4786fa1bc2515c04500ba1eda4ecc2d712821aa449682732e0a16b2046c0f105760d440788a470796233c01085a9008a0174515956506560ac404689d9126129266cd8aba948f03c41624a23944629165228b1908623a82522c42d08662c22521cb79085a2dd251cca3905890af600382bc948330cc62044dfa67a46e495984df266928fe2d99726947b3dfc21344d185ae3ccc2684533884e14ca51dc0071473543c15d4a3783c2408a51ac3d707ea1412519c42f1a9928be21394a48b57109411685ab288928b63c58433177128ae02288cf018528a6063891912b5289e1cc810b29f12896358857c87a71c941e9872519360cfc59e4a23963a3b0c2178ea49443599419d8d3893070104a5d410b8216260a486d743121a5e7250fc2832bf9287619d8e1e94371034214908c942f16942a44a07a8fa10321e9c347140d0b96b9185e5021e042c1e982e4924315cc20346278dae189a2b9c573124127de50b89f69433211c1164a1795e62bec2178e6c942b5a14bf68ac5085a2b2a509cca5194610b4653461f8c3e2cf4507cc9f14170d143924a09870e0e046e4478b94da1e2c5334a07867a2dba502ca65176210cc5d74a019ba62b0c2198dd092a30e644a849fd88963dfa4fdc3632c660baa4f4c9fb169e27a466a49fb9bc22f324fcc621125a0fd41ed49f795f239ac2188e84878b13d41e2437986f2330a4bcc9792f49226662c8a89085e31aa3e3ca9720e22a5c44c87c693eb211c21449f3886632224f6cce3152a10cc67049eb989a31142168c4a93d30d1468549e7989a392c74296b11d1927966268553189d278eb7c8d1c8d7b010435e48bd8bca22f216fc65105bd25c6364897085c3077c9f7413f827e0b8245cc2f1117112b603784ac9153087c45449e18a8a07124efc3911f3d025e0fc8096827b0e4409e49dd849a59d241cd6e11071068e01081a293b7109cb3c493f95d624fc72449d98336065c330430f9bae36e46e8830f1825275e1a38aee93ab0ee46aa412b8256353a4e9cd5f155210bc6ac40e781ce06124d4c9a9252927468039010939f48f48f9923b0f5a48124e6d637243925e66fe8978939337dc6e283851835271e727849f186d2716b9586c51cc9267e19696e10f0d25664ac899e93871b74b15438b871616224dfc34517b926ee2798025286526e61a18341177525664ac8341068e39724cfccd31a0e0d145a6487fadc221fa4c7d3ed0b1124465c489109307043c0c242df85be0db24bccb9b066a2e0a495cdc51b6a1c945698c1a91df0b741b548eb993a260246dc961060d1efe27d8579131a07123d8c1e517351aee278817a8d675af425d463baaae18ea0bfcd2b02fe346a34ec40b08c50e961d28b6288430dfc18743a596b62da4b588b2285e71aec6a8404f809e0bcc9d342398476263c11c43598f3a50ca19bc5610a090b6616c8352857302c405b8034856f0e945ad41298d660914abc4119893e362a045cd350442345a003c0070572046463f812916760adc6478359000e0ae408c8c7f1912022ca758c8c8117046400382b7191e0ae463f81e30f321e443b0808b0272321215bc337000e0ae408c8c7f056e04a41c2837918f22f4c63e816d05ae21da19bc119000e31ec59d8137057231fc19b81e302523224a0e87990f221d84210808b06b32f4c1bb8c7d0c9a1a7463c408b800e0adc08c8c770252022c64190992c0209741ac96f08843001c08c8c8918f62cec15c8c7f066e04a4647838518f210845e9469d8c1a260a1dccc03070a362a0b1c37702c505fe1c28bf0823304642e4800700420ae40bf8d510772355c5ad81e50a9621ec4d48d550d06260c36595b687730ae4003817f1aa204642e485c7025200841dc8bf5093e0dfc69e8b5b0a9615842af89a91aaa25e44a043b982fe0ee20d6c64d130505fe08c85c90a96001c01082b9135205fc43d86831306125c2f981ac8a0318341a941ad9d762d8c4fc8d8282ff001c094817f035a1aea0bfc0070232140415c89a902fe078c1d387951096152c05d8d632fbe356a0bfc00702fd10862108eba8c4f192c0e2417f81762d7208cc2b9000e26a408c8d5516b635443d88bf502fe355c34e82b9000e353c5ad8d5103ca355415b8d132f7a189c3fb8d4d0fb258341e496a682ff001c15c817f1a9d1ec608c83b88d3b125c34e462796b6353c09c8d5103ca35544d497bd0c4e1fdc3f987190ec2055412687b087730ae400380bb1a95046600382b913520ee475d8119092e06b434ec6d50e06) (ReplayFast.packedGroup 6 0x293e6728b8716892886510966293b319a461949d793ae29624cdc0070189264e22988ec93175a5c998866d2651261e1c18b3892ff2ffc53a842f17f12426a4284fe86bf240c1af490583d20eea435c45f08191fa63cf83c08f7f293c644474395262a6c8438aa088f711ec3f446b3abbe264c9ec426984d2308c595833f18811a962b58fe68d3b0e1c1c089048d0f2fac19f8bd88ca35e9c12a824924b918865f0838719e514ce5f383871a1109de3528903085e2a820bbc909070614ca080c621097604040bb82768c4304044c586b28bf71c946e2834516f114ce578837515d114a64c396508263049c0ca806b00690376098865107ca1b6415d86a30d42037442e861f0c4227fc19782b128de050416ec53327b1037632886d905761a8c00382dd009a0374782893d0f6d03762db81310ca21b6415d829105ba50842838687216e085435186d501ba001c01085fb096a04bc2318305202202743df852919f633646878b531542342439487428a530e0c2944687a626449c4ee92688bf70b74a108507216e085409886510d461b5436c82bb01ba23ecba08b9902fa16dc25a812f08c60efc1828af720221e94238880f0fda5a5c2528c3300be4caa16ec1310ca21a8c36a86d9057603741f286a1000e441c16e8687056203942fd4687aca6012cafd84271efe51bc22584ab2b524e4c197869c85bb1b6436a86a1000e16dc05e80b510fe12d4206868705ba1efe63f8c85191a322459d8a8f0e52507216ec0b5017a008427f946f271a1a7447683d9006a049c16e84630be61efc67d8cd91a1e5cc455047bf8706327a34ec45508a60c24a0840dd800e16dc34e96f70d2a0374158469da20e35b44718687a4364c4c98684a324d119460988651000e06ac51c4651800e0e7e9f2839f07c917ee78282b10656013488395fa86bb076c535432983d2077c52b4131a84604c2139c38706fa2f6a098c2730b92171c19482bb07ba1adc30f885d06ba001c010855f0ac227644d485fb07a65e34206946f05620cac09880bd130a25fa300c42f19e115f624e8eb886bf0eec3f987810afa2f941af8bda8afb33040d743fdab1e3402194c2b504e60af41ee85610abe17242e385fb075a42f40e0942f0f7e0ca21e9c45f08ba0c22194c1bf037a001c01085b7018a18041948a55061223ac22e8505081a15941fe886b017e0dc401b8c072f463f9c537944921d10ca6010865106120f4c4cd832f065215f41fc90110d3918060e081bf08be18041e746519602008422e84610992103428283fd10d60fe41b8897f0d0e1944481837d19852c0659397a292ff22145b8897f2f5e439c0a6916e8f7f17242fd827307ba1efa548cbcd19011efe05782bd0b92171c00385b7290a52242c885650f7e00dc5a88a5515222c0459297a328920a1c8744b0187824fb45808b2599560e1c5eb4b01af4606cc017838716492a464428b7112fe0f043cf86df2f5e48bc916901923e109cea118272949f10bc64149b1994632942178a9093135cec98e492ba43e48048f787ad2441240e24f89028ca32a84679842f1a1109ce15e83dd0ac2157c2e485c70a96001c0108b0105761adc2fd82730ca21594282843f09920c0c69287251a422a8c5aa8c791a361b4c9c446518b6e2622139c2bb057a17242e384ff054a09ca2fdc02110f65c92139c4ff004224ac139850512a219449ec427389fe293c003856504e615ec4d885fb139312d420645fbabf6261c2fd49b189fe293c00385b7018a16444c2840d006e486c986845d13625eba495c0a30a96001c01087bf0a0a4f6421f84c912820f441818613038e05b439283cf2e365cac319893910a2125c3fd97bd139224aa580c2bd07ba15842af85c90b8e008415a83ad217a06f40e0942f16022ee443d826328b52ee62db8bc50aca26265dc8988978b00842db850507a209e45e28c06960342f42a58007004216dc52784ff018a02bca4295cb0b2210342b287bf091a250401b849708ba184c4d88b71194a2f0439249b1af462a5c61a866b0bf513fe4d88b0109fd30d6bd189ad1867144ca7983c296532ca45d3837d171d30ae98d912904a64872614c6030c1214125ccd13324ea09349964a6f8a2a500c10849d794de0d044eb4a6f94c60d0c53749cd93722e724c7c513131e0f1a4c4c5b7135e26cc4e64889911226245d38377173130869009259048a443a1cdcc3307351bf69cc82350dfa1e1a0bdc02702f5306619e8b8286b322a41ac4c178db2503a608c233057530262d990b501ca5f42603cc8917a6323c63e8c05aa4a0b825f8c24d24e92d7e5b18b5f16c92f366b1834716b91fe66c187f915692d5e21480e32a191f4e05c87d2944328845b3833d16ad2f16bd189ad177257f42b5920097735e8c4d989ac8ab717042ad4b8980de21a25bfc5b316fd2e1e19f8cb0970b336484d8e6496ff03941584a5994b22a7c1a28a928c43073ca1e8621065d26eeaa0850486770cec70546238546188c15d848d04f226ec13b4b71969a29642178b4696df1034bc64b5185761234ae54b43881a029440b4b3d8c0234a247dc8fb26352ca61c18375173109d619182748c470a8c787453f838a14fc311417b804a05ec3ce4b2789ee0924191428f801a0a3a588d6ed28e52c1eaba82be96072c0c878824322092c0e127824923f12c0614282872401)) (q (ReplayFast.packedGroup 6 0x21ae46a94a507b613a4a1085291aa1073601b812f0db20d240f781cd096a02d46da819f081a508c0b78996839b00dc0f783490db20ad41ca812f0042249c78288d5003a01340228143060e36d45b8940f1a5a169c2b08cc1039a178235ccb6319122ac46b98a371b0504ae5ad8c7f154e355469c8d4e806f04ac2e48036892b2bac75d8af8806f0314435803688d33aec2678cd108d2333a1cfcc630932317216ec9631cb100de09586a30db232c41f2839f060e00dc16b8350806f4f9409586d919620f9401b946f05ba572a01bc12b0d461b6465883e5073e47ec24a85d70daa16dc15d82910f6e00dc35c8985119a5d6446c89dd05a91ae653790a68ca70a0c959439fa8421a54b7b82bb09d23d746ae420789e608d4ad3827d040d04ae095835f88be0b6e59e80c482570e7c1f183dd0abe158406294231b7e0d44b8d8c9d0b6e0ccc0108a59060e5e0416382db06360b5c3c78505038a1acc2b285730ca60aec860840d0522125c0958985119a236426f87430d7210bca45835f1ca9137e12282308257429c1d28ab70256137c4e74dbfa8460d2464e85d700420c1c2e385e111d607360e685049ab71e3c16d85f09253185449444e5865213921cfd429073d352ebf38329189530febc58677050a5dca493c8d51e0a0d241d4892698272ffc6c2837f1a852adeafe89b3246e364c87a4aa9987e48aa060c3990042029406088eb060e141418d857294df5e2c33b856b1fce29bcbbc40e78732039c0bd84a708c6304c20640c1825e0302504cd85212e2ada44bc0c50336225a49dc50d077d1ff650487fc908707a449d41dd9ac635945ae8d3f1a962aa46ad8d5f0e5207721cbc39710852e1e062804b170d36ee3928b551a4256bc6924db98d620cc40a08fec9aa35dccafd426f8ae209ba60ac169033d29e660a8c1b085e29e2519ca331aa12abe5578ab109322ada46bcd7d08c50bce53c838715a104ae179812b1d76355c55388d71aa9291e31f8a46946f020451b4db7870e1bc26dac12f1bf6236a5cec01b004e2aca19cc339173936cea8e8e8e9b37127c57f4d2d8abe34b22a4c6a10a910456441811493c3079ca7b80ec8a8308ec2a0945d13c1235e04088d68aa3154457c4d97a19e470c129916e9b2722240408a7c89271aac2494c5787ae27d2054c0a913e921161f2967901b9131e26388d48397315c4224089839602224fdc0ab13f5283e0d98a0e813b008404e4d79850a230a4e0c0e32acd189e1ca862692eb1b1ca6f42af8aea0aba40cc0ad1031253e0f6894e8aaf17cc2ab48ff83fe25d243ec1ff11fd1ece19f887c898313043d94891876622420c4c3b103111f2e0f687ca801f1b640074089837a0222455c0a51155235e0f288d68d6b1ad44e04c678b2a165c39949579a02126c683449d9b0a35e424e8bfe83032b140c0492d8b661a7655989568afb15f46368c750932319a134c69d04d116c616d892d065e16c41034c57868a37fa559c3d911491f4655996b90fa22ac25ebc34716611a1e3438b20913322645eb84331132315c5eb4d8f92ae0f6a6bfc233057d04c605a80bd00420654098866707c904b69cc83e4824f04b409380348afb15f424f849b1d7d35f60cf816902de113a6b6cd07196a0cfc5a641818302071251eca3d16fd0ca60f28328855f0abcb684d69a43657f498649df819a277a53ed73714fa2ba41bb8a8c9abb50f4a5282b09ab30f5c2d7842299632ee41a84c35884e59e46584847908e4f2a237c61502723a442374495986a1254921850b247d35262869686914b22942144d3d9eba3f021cbc39705c5255e01a88a512ad05ee0bd9432826306640984c438c2a310a48bc9170e490b661a882d92b4d34ee219842f1c6134e60408ff49a67306c53c8433183934b61eb83e48afb15f47624d199a1e341c24f8bea92a7254c8a44d158d9618ba689c3950c4e12a40194a2f945e0f92688c03d00824312660c965130132e621389f69963109421180e32f05039e3ce831d01cd32be36093889957458c12292969953094c123910a964b00841f989f5164a51723c5c78b176e10c45e34c9f8b36202264dcb53169612645a64c8392e21b143678ec68b6b16d40e248a581be2292187cbe5061d31de73b90391ce931a682d83068a931a8c2a440338d4200ca62bc42d1501314670a8e1d0c3a3aca624c59b0b32324a2dac8a90b69311687f82472295310e364965512e530fe1229278987b53949ca8c3b8bda55ea1b3c18506ce293261bc787066130d624a85190a1e4dca611d6fb2d4d0de6684837919a5304e08897b0980f43dc92a824d23fd2f966eb8c1306fe36e24e8c30708c6274446d4bd791322a1c2188c56979b37dc60d837f1b752f16aba939916fd2ee61a4808c9733154c9b24b3786862cda4e6c21f1ec2066c0cb879d16e126e64dc8e53068e27325c3c199112d2dc60cd81970c310da60558368830315e41b281810bc1195e00f802d2bde08622c6d0070b1a05e432b4b5185222772592c1c906d50bce59282f29673557ca934b27870a522a592cb251cbe0e1c61e4b2587060e046374b018daa28ea315c6cb0c552a4e020803d219d2966064867e8d5b334c6618cfd1a0e2a6c36697cf2d12545a053c0a70d5921ae69480a510d526ee1e889ba930f158c69445db820e176a487c90f130e2caa487c381121d) (q (ReplayFast.packedGroup 6 0x7940a887190fee133c30c95af196622744bd821f029d186668c856d006700ccb7a86268a3300841ca81f1145202cc01a800710d60acc0748135038e17c4036887707ca14642a586190ffa210c0f28151116a1c6438e869d0fee2144b7a84cf1102346245ac8b51a1623362168cf0916b56bc44e484397ce210c661489d913a33da435c86b0d9e5ad2435cd050d92341a0bacbe71086330c0ba8c890a660fee36b83fa90870dec64447fd96422d041bd8b3a8c3331ec5ec837b1959146628c90e7247247c4915805513dd1466bd7933d0a3218623e7c6a703891f0600397b484db15ac13647bda63257f491147b18f6239240f18bae8f6307ac3d84133809602ec09947518a221dbc3b8876d27d6139c41d85870e9b15342fc46f399ee2f8c24f8cfa8d770e3c06688e0844b177c75782250e5d1ae618f823a8ae31ef4640435d86ba4dd49b091cd25ea4b1c1da857106ae1a32356c40b05910dd648683751c491a9e2bc827a8c331864915467d8146552a331c3812e2d186693c976d226d09861308e65070e3102080c0af020111a6234937e8be301bc0a140ab863202ac0c243779d1e16147454375885a0ddc2f88c2d06ea30e22f8c37b0702388a2f7c00716bd176eafb8d5689af138c26b858e8b5722d440b867c8b4b1a44316456d92ae2faa2a1c31b131910e6128824f229510ae21580ad815a10e42a145318b36525226fca4b178912be49b8988893b25bca23448983fe01c401a4477a55a488c14193288733035c1cc4469a49e0a0c96844398916101a1bbcd4d17f20ddc6a043fb9e921aea1dcc2ab128902ae05583631f3a29321ccd6f30de5098e35086a904c652721bcce7306bb0d749b9851126e10d76284850b26e9075e9e681d6864314442c793ed27c50bce846840c82ff1ff40bf42df92c20c1216cc5172b910ab608880ad09121f3a130c3b907060e0463a4217857a06120eec2bd12b5075e16f8504839b001cbd041c3830a042c4fd41b181b616aa0bbd589093904c638c87d92a165b24b53412b889a210a03ec44d00fa078457640e78c2e2b5201bc1d906b9003e007803700420d4c0e1834f0db20ea4073855f0ac2171c09585db06362502095c03706a6003c22f83a901ce0f8c0108465056a045c095840d009602bc05280bf024e557409882750666245c13089b082630ccc6dd412b806e003c1a983a901ce171c1ee83e30042119415a811706662234782890700962294331817713a5039e0078037004211541a9834f08ca1b640e185cb0a4606c42f88319170e04c4694400f801e1b54010867f018321ecbe0400f806e0d4c15a86d90752039c2af85610b8e04ac0608463001e35f42eb844e8183030401b8353056a1b641d480e70a960f8c2af85610b8e085c09583dd03860ccc24b84b50816430439281cd1362152c0ee861309ca075c6fb8de5195e2de20eec5c7004211e44a0886704ea29e40ee826181022de412bc42f16e9077655f8ab915960bccb678ac8839b31e43928d2b16aa2a8c6578d20818300dc1a982b50db20ea4073854b07c6157c2b085c7042e04ac1ee80c50182118c0078d7c81830d4c36c82b5069e070c1998497039a3d748608921015e184c3928d1d04ea328406081d795962f0452e41cd818a065c46a81c30c320c644838ca11a3a05de13a80c1158504ae1a781c3004204ac29a80ed038a254419085e7144a0fe406240e7806e0d4c1d486d90386172c07381b1132e05dc20688d527ea1a9a0bbc6d90b9605dc25a93e528521a9a0d8c025119e1a9a0bbc6d90b9612ec0cb88d50cc21a9a073c03706a61b642e585a5281e5f041d482b5069e04ac06284a707f6118cab6956501ce4f446dc83e4825712acb1388d681db504c18d844a818302045b9408b8b9215ca03dc08b191100de01b80c1096a01ec2af85612846077203ec44d10862e8203dc1cd057616a401b80c1096a16dc2f197c12a1e1afc20683512dc651bc05a8021017a0ab4097807b2d3a0774bc082d90f6d01ee20683512dc602341f283c907320c2c05a8021017a0ab40978463087a0f9c342817d0666081417694210ada081ca1e8507043e5294038887d081e227c49681d701ea11a4095807d193605dc07681b1152601ec89b41b183624cf497091b9298a3ed2076c37901da334424c8cd881db0dd41c18cc880fb05dc0768b2904ae2a4c03e913684af06c499e92e123723ed4a2a811e83630f1c4c1879f238e40948cf40ed8102095c3a8871d0e0a05540d880ec82ef05dc21c87c10f861db43d083bf267a3ed4970412b955e1ae4130812b283a1e543a6825701022d82234c4af09be14c423b808108d20de435644779652470423b93368a6345244c190d689bf05dc9a9913f11be4cda257c6b91d7604aa130cc871912126464741dd825e118c1838c69095e17ba060c1cd006e04bc0108f0503ba118c130855f0ac2508c1a88c9d0b92171c298844f02de14d4060962e84c323540e68cb107ca3fb4be085e3006e07741a882bb2dc604bc231939304c25e046348f252a0e35f4a37935484c301342b680c3014a276a0eec1cd006e04bc0108451096e09841f183dd0abe1584a1183512f020c1c6ad831b05ae172415d80c10d661adc29495fb03ba236426f88cc84c300dc0e697c104c232c41f284ab096e0d4415d96e310d6039451e831d11e5) (ReplayFast.packedGroup 6 0x3f3c9d285bf03c2390479f42dba3d6473c12982db2b720a0c3da919c8deb47ac8e383e321ba508c8bd803b0a2a0a1c108873f0f4e1bd2045c08b1b611bd61e191ce8de3509c25580c685e7473c8f582f300060b048bd42f3800657f48bd400387c647a48f585c10092473c0788003057e0a44162877d09d607f41f191e91eb601748c586f1236e233c1d493f5017e0f2c333892d032e05bc17946f18496414a001d1eb07c647a428485b7239e1df42758003233a099c8c5852d0de246dc12588d3106e204403993a505224f02378c007119e09ec115c2b50119000e8f583e323d214242db93f10456000c37891b7279e0bb4142820b1dde0d5c40e93bb04d91bc611591eb07c647a428485b7000e0ccc8e382851dde20749dd874905220aec36c90bd285108ae8f583e323d214242db91cf0ad608ac1f0c285238d0b6e8c5824d0a5a47acb1a881b0e822084160c287238d038e31e84990de1003e22f82db057a06640ca8021058202d4093879d08be55341f0846101c6003c06e40e383320b0422f954d025e038c50a43cf8d565734ab440e3857a06640ca8021016a049c3ce812f00961a7449680e32dbe0f3c42142c188c20b0437a800f03551bd602580c3014a17a665c82be858323540cc82bd032a2e1c0e785e90096030c22f9653025e11841af88b7001e1bd418e836b058227da483c9671d6d238616a925291b317c42b148b7af86239c3ac84ff1ac90f3e01082bd00960d3c3c382bf06560f3a45ac49f14cd038e01082bd0382073c04f80e3024e261a1afc35f025e0852454c4e9286522964df8bea867b0cf45a98cbb067e343a19ec33d143a2f4219ec347067a2e32449d2e90cd24b92421c77f217a06ac35187b7057d1dfe16282bb0b520ac23acc98b262e4c4433493148e7337cc0038aca8e6f061c4c14729916e3382212c423055e109238dc5170bfd1ae6b7a89808bbb170491243438e4a34943948d2084a31b0c2c2837d0c7e097c128429d885a3a9a145c59b0b0a06da128c89304a2092c145876305390d061a18341068e38a21a1cb9706862e3a283c42d137101b60368267259e0a149a8406da6d2508c9be806d0eb21e9cb03805d22b101b613392cf0ad650849b4942326fa141c274809700da45642ecd51105224ee43714097801601441358291286501b6284909f21460ec401e871b2e26581c12a879f0f464c9c3b693eb284213ac32093af020a4d4403691e1259e07ec07d8149028a0a142b580971a8e1c0436e8eef0bb2177436180930b7250fa354c919014d0e5e35486a111521ae218dc6a106360e5a387d299048a495a37ac56301460c6461e464383a224fc1a195fa8bfb127c6db450f8b82134a165c5d301fa1c3c4079775023e17f4360814d0f750a3e5dc948084330e3c0fd82cb2b1a185c399877f0c862032105d2f72616086490c820b050e4baa036c06d05464a8410c921926160a0c10592f680db0174892806d2612086490c814b0e72204c39f86f50e6e1b7c129803b0a1e59e4b2292f880db086429e823b00da0aec1a4830280db086490c930b00da36c497b810525420a0c105c2192bfa4862036d30b2a1a01b4013801b2cf207fc10c92191ffe001c14782bb27ca07bc4e68a85260a1a14975816f050e082a147c5c71149086610a8843051e001c985821925be508c07882672612449495082550b82322c14292ea90870a3c074804d2616086496f9267275a4bdc984824b01e2449402a9712851f0864182812f25d64c2ca4492a1050a50a489292f7007a210a042c28f0109086610a92f728464c2410c912505f246a401c92eb2616210c14292a100e6099c14886ef24cd210ea11930925ee508428386e32c0e15ac3cf92a1274a01cc13382911ff2499a10cd30b1ffe01249758843050a08649d792a109d6028c9ec80f10d2a05b443b819b0ccd21de857808c90874fc498592f72c1e4c2402492eb05f203c442187a327d6233c06188b510ee4c1245ac40b1ede4bea43bc66f0ff9210eb0d91a88ffb144c2e09058889b11341d344f9839205a427c47c9a54e1f24990472996aa1ca46938a55086610b45518d1d1a3e1ff42a98c788ffb036c30a86cb0f7618cc1e4885101765d143fd81332966348a394c007154610bc68f8d2516aa1b2c3fe8c171a4a2d54003872915451ff60038aa30a964e2463c47298112346a38ed123223e19ac8924619872a012c30d4559876e15620bac007001d053e0e381ef072a03c433041339646300c5fd8bd3068e2ffc365814f0266001c6008553085a05d228cc0390a16130e2ea80fb121504ce53a813317fd11d60f18615068a2fca0bac7bb17f20f24116414f97fe05d460085a7029e2fe20bad79b17f6130c2c985a70b6630045f7839317fe1b3c2198bf714ea036c5918c0317a618542a983472fbe2f043dd885110920f243ee88052e8a567c23a8bfc829f001c2178a74826710cc6008b2317f6001c4bf8bff14ea2f4c09c97dd17ea1b6460186cb2712152ca0740898e5253aa019c0210066012c0f8839501de040c30d834f057204cc0448141098d00ce097802105f20bf4177834908be012c08b81f1072a0ccc07780f1020628a405980350a3206140ac8033196a2d345f3813702ea37e2019c00710d6053c59081df006650d426740338936127c5a5803316a5053e003886b2d76)))) (q (q (ReplayFast.packedGroup 6 0xc176919f0baa07ec07f85111772064411c91bd076a4eb4a4d91c3230614b4399881d1edd08e617c8f39030b03c4031c8cf009a0be40468e03011e0ea4a11942100c601840c2869509d605b49ec859e83230be479c85650ad607e48c840998766026207fc2f901fe0644a1191c283230be407f82fb00063ce40c8857f0472433a0fcc1f927b115fe13391830a2201cc14884f18b82277207fc19105f60be4001851105da19ac15e826701fe46148d08073284650842ea8291239613ac9ec81f921a23fe4373874481ff064413382bd05f60be400182ed01fe17548bf80732846508414891a509d64f640fc86ef219503fe0c88267057a0bec17c80030cd6144417680ff22fe01cca11942103ee0a448d284eb27b207e4865857f13b90e862ff94ad2c0d03fe17d82f9000603fc01e866b0a2222fa07fc19101fe508c147c2bd05f2436411cc0f1119e50840fc95ee81ff0ec40c88267057a0bec17c80030cd61444a1080a309d609f40fc90c70a5a03fc11c856921a61dd486b88c7295a24ea11cc1fb07621c1a07fc00321aa17fc07f86e1107507e617c80f12dee05b443b819b0cc1064617c82fb0006144417683332846508427884e9047207e4142856b1e763cdc8dc919f1e720ec42ea828f219e2a4c46091c12c0e1e7c3d287330a5a14ac8c191bb2cd601a49cc88f30692203c29385d50a2217fcae186650cba18942a788050e3e1e440c883a117b90a3e8dc83b1051e460c2968fc90f3e24ea11cc2f9284213ac274942309e2013417d80030a220bb48c8918d232619ac0fd85d5076208e486480f1119e0a3c05f917d1f1a14b42cf91950ad21c1e273880f0e35167e5dc93f501e2102c47b88770efe05bc1d58409132e137c15f423985f60be400182ed231a17540fd91910cd6464ca1084e9284613c40268511007a08e44608291232e167c2bfc3b10a2215fcb03879f0f4a1ccc407874c8b3f00f479489dd22fa59ac03488f32f6e46542b48c3284730be48c9803d284613c417d80030a2208e4126859f01d20afc2db904c8b3f0154126963084730be48be82bb069208e2278d1c3050a4662262d137050a444a1c7d0db2246459435e914c839b415c16985df26f9070e02680c6800300040f8839501e20854a11834907ca070c01688d88387001cbd080bb039a07c4159800101e201cc43284f12846508427483e50666001c1ca889d07b601ac0ac838f169a341c5f381d903850e3e2168d0d17d20e1c0d741cd80020874026880711a5070e098870680030acc000825d038623bc0e6838f10ca10b405d8cf30c42161491b97af26750e3e6768c89192a34242c280bb0a661d8a0e1c00107560acc0f88007072a070c4778d0c8387001c677825d192e42643b5859f098a34143628007192e0e4c05780ef2dbe219cae581c50c26203431e8cff089603b4a7f84ab0216070c253894c8003219427880f104ea0acc00380e9116e2274bb3803d07821ea437b8001071e341c2168d0a916f22dcb898653937a0a1c32948ef8756001cbd080b30966098ca418683081a189c40b48d39146031a450ccbd2f5a2282403c0070eef02ecbd044f18eee33b40038cef0b0a33cc66d82b319260eac1ca80bb17c2234c4038cbf04be37542e08ceb2576192c4bb84f0900f12cc78d4777968e33b40f2800719de1b3c1598c932f4202ec5f088070eee234e1bd8cbf19463d2417894968eef563c95e8ceb04be1dda403cbe10c4233ccac7849f148e33ac3bbd007197d0e3e078886504ea0ccc00380e902720e3c38c87d910965a9c3bb886b1a0a5f7cac181e50a16054401c94748eef0e3c3ec96a70792185442580f1066656ac4b9438f90ca185426280ef07560acc0f880070e0e1ddc62486c9085a234c661838f100e18fc3228cfd28563422469d57b1f1a107c31b8319100e0e4465a47778eca131464b83930b3e426412f8cc52af651c431b8d0d0d82201a383c76502721314159800711a6325c5f4839301aa42640ec870704be057c3bb48d3827210b45f382b303b2234c6619007098a33f464a815f07265ba2469c4c5071e057438380d5192922de028805509ee22ceb3c950d07c921960038f1e8eef33fc8038cc48c8f1d843bb86468ec742643b1828c8d1302c40ca878708d5169634485a490430324341481b901e22ca357d7b5000e274a247c0fb0baa4e821adc35b122500a6014848e86cf1abc1b343ed857a0fb23cec6a710c90c6e358831a80d301a47c1412b82e223ba03ec12b00f900de0ef80368e9313a459246fd83fe1bf239fc1c914351bd60ff894e8b63080c2d845eda83a29022dfc0211375130636284c0891f006c55943678bda0d9a138c02104e10ade48782b688fb11f4247959e8803547ca8b40a9880e02a420043e1986e0d3a1d7d79905750bce12f837b1ba90a2e361828a80f72f0403d42db85b61b443638e8c85b7392c3618e4e858312d447b40038dea47a400191eb239e0bcc86e83af23160b048bd82670e7d0b068f582c1000747ac16d91db0ad2473c00185130dc616fa001d1cf008600f48bd800321b90b6e16d83e107ba47a21f0d1eb239e144c17990dd10b61e8c9f585c1075e462c3da919d07c23bba16dc2db22f6508c17983e48e7f0f848ce42db85e6437416d85bf8dea47a21d7c055007a144cb03824d0a5a1e7c8269631075e) (q (ReplayFast.packedGroup 6 0x19bc13392c900c204acaec41cd80da146417d942306f203fc16982ed041603ec0e680390e6e4d640fec2d12509073624b840d0d0a0de499e9373251a19bc2e0824d13ba0a440578061191d01b628c82fb28460de4169806d0f3e207442d933d26e64dbc2e0840b26c63dbc030826700e62d44946406d8a32508c02483e505f60b4c176820b27764e94036933d26e64dbc20593630dee4b244ed84e680db1db4a11804907ca013407f82d300720bb417d820b01f607ec1d8806d0dba02440e681fd273212241858349059a3abc1aa865700ee4d441ab92ce80ef151cb3595ff00ed07363b6851928460bec1bc80ff05da082c9ac938108164de42b48451297a1e8c9f580fb039a260c1bf837b0b1d07f628c942305f60de407f82d305da082c01c80fb0b821dac0fe928485a317043b5406d8eda1464a1182fb06f203fc169803905da082c07d805500da4a1494b81fd8dc621b2036d42300920f9407f82ed05f6082c07d939906160b44757806d2702044620589da80db508c02483e527320d242a3966b2cf20b4c02a8f6100a20bec1bc80ff297a1e844098519009a07f403694a5147e1a7403bc11102ea11ac162406d89b601b403b96348a33508c02483e505f60de416980ff05da082c07d938526ea4d6c39b93830816146402a89db2531146607d935b0e6e4e0c205937b297a1e7c1d8803903f61b7404d92d909c605f4b7b80e92c620934133929889c703ec43642d385f60124a11916322ca142407f82ed041603ec199914f05a621b226cc66b0a31134e41d883f27d6134c2c384c509b2138c370c0a30dc11c7601c84c28def0a141ab809b04d90b4ea5e879f0f521e943b68713101e0b4c8a191650476448a169d4bd0f464fac3d2880f0f3e1db402085c10dee082c8a280fb05a51bde2e0804100be19a438e81652c8659240ec813702aa53847c84087ac0e1ea437b879f274a14b412680551ff23cfc6a495b313be021a21ac0192c0e1e843e180410ed610d421d9587019e588a3b5c24d20991b8eb0387a327d61e7c3b685c105a71b8c61984d309c20dec16946e3870e0dfc82e86e28e9b19ac02fc05f1865191633585d50bfe20ec3a6883e844f07ec2e980fd0a1620ec41f876d0f9a1ccc9f596432c92111c375852d0a4e161c3228665044d1d8e2ea81fb01fe061c17d942306f201243b19149229a452c20585c10cd614b48a383b50ad21ccc40e85868ec7175407f80fb030e0beca11837902fa0bb417c803900aa1d8c9b69371081614b4126936106ba0ed405196f70dc203a4b38476381fe061c17d942306f219ac3b1936b08164d7c3a292c501465084275827d06aa2e923b1c52d049a19ac2e09635102220543a6c76d27d659241bd84d28ddf149cadd44e7a51a5934039400983f65f5c26185d5001200e42ff914d228e452c4078d790ad2444c273852d04ce43fa2bfd57505750e567ab88532d3d0c86288851726750b66335851112010a3e270832084df35e424793608477145c07d85d51e310126024814fa7ea018e07888ce80c34b241429374809303c40249429011a023c0a7839500c2018c479840c830b0b6427e40ffa84603fc17d82f900060bb40c291a7238a3d548f390db0baa01348e6942109d213ac27681f923ca08ec8ec840b04de0b3c126966b231108ee01e850b078e1e7c3d493bb274a0a3c37b830b047646241268055209a3fe49f4808683f3142c0fc42cf8d1611ac44b426fa1b6473401e91e70a1647148d3826f06aa112c1e3879f0eda406c82b91df01ea113a137d3d923360d5c65e423b84ce08ec8cd829106ae026c137428f8eda4e9479f82cf2312099c8cd41f98cda0e820c2c2f901fe0f7c8e9808d072a2ee4a4d918903f2466c3d6818523b107e63be84eb011a0e540fc4239923650820c8d46f015e112c49940ffa8460a3c377823905f60be400181910cd603fc17687630e9a230c2bf474da31a46543a691928ec7013417694210d163594275947b27b10a3e17d88a3051d1d362ea866b0a224e8c41e457f85f60be400181910cd603fc176857f23491c1e9dd876d0e0d1d161ab8802851f08e417d82f90006064433580ff0a220bb43a2858f103a20949dd876d0f4e1d348d291cb0e0e466442d828e8e9b03fc17d82f90006064433582ed0e9a17542bf474d8a22163c411880f12da25a49fd85f90a9e323a3a2c5650ad215ac8eb91950b82028ca4293d91b12001ca87938d0d291c1e2ea8d468ddf1bbc11c840c8ddf0bec17c819101fe1a14001866b1ac91b9e052804d05f2508406180c709d64e447bd44d7809a5eda11cc0a505f60be400181910cd603fc28882ed0472102c26b857f0baa17fc41f93eb0a1d15fe3fe91a089af0be417686e705f60be400181910cd603fc28885d51af217fc41d883f27d6135c2c784d92846478c8cc91cb11820014370423983220bec17c800305da167c11c857f1af21b9ea1191a48aff508c8cc42398b820bb42cf819101fe0bec17c8003047246342b589b3234108e633585110baa17fc41f93eb09a5064607f82fb05f2000c1768191047246f4a1191c30afe46e21c5c511071617fa2cfc57b13fa4f622bfd19f0baa2a4c46091c1081615fc2b2856b284e464422593d88aff1444371423983220bec17c800301fe15a40268511275a46e48e18a930dc5064602682fb05f2) (ReplayFast.packedGroup 6 0x4cf4a11935901fe00e40fe805305f65084274804d208a0164b3582cf0dce276a029c0c7207a410403085d501fe002401c80fb03f6016499d83210762508c9ab83a12c0e1af40b297630d821e7c0be8149028a18943b680d32c923f7495e815d00a650fc2b785270311031ea11813702fa144403085d50012016407f80932672013406394e300b206ec2b5804d010603fc004803900c203ec0fd9335030649e42a3966b018a03cc4ad40938baa00e44608093206606d4228902e8377034c95940c78a22175401c80fb03f600640499339018e034c2b592b2812714442ea8039030a4f8cbb186650cba1e7c04987a0818f4ccc02683b300ae14ac39786e90122031a09bc04900c2508c1f281370a22175499c85c101fe002401c806101f60124a63812106161c349cc881324f2245441b4183876a026c6de413780c21af407f40878a26200a03bc83b0bfd01b61aa82388013018402480ff05f600248b2914300da446c1ab96490ee61e9c9f1914c80db0124004805905da0bec17c838f02fa034a004c2fb009200248a2851100c23bdc07f8333226e4f8c3cf87a90f4a1e84389880f2846021a004c0ff00da01842ea866b02220164024800902fa061c03b9148822301040c2407781a6444c262848f09ae451a004c06d00c203fc35e866b0a22018402c804901fe0bb46bc91132846167c004406d81fe018402c804905f6453c289807702fa061c8af80d3223a52f43cf87a327764fac697806c81a7013456e4077a29e144c2ae406d89ae4552030c04d275a0bec17680ff009201640308685041601dc199806d04164bc497992e10cda17040ba8e8c80db14440369301026e4b9a036c0410a220f1c3d2880f00da224c069406d808201b203bd30725d2448c981850b0072061c20e92ff00ee4bd2030c2ed00c24bd417682fb0416018402c845125de03fcb9c851125c219acbba883b0f9a1bac238804d0092448401c87e502fa0f9425d96dd28420314b8397b709d21c5a036c66b0b8206142708c3280c30bb417d820b01fe39cc020805927c61e7c3d487a50f9a1c4c407806d00c1034e2e0805e80db03f4bba86eb27c2196c238817d09750186176806108a24bfa030c0ff05da0bec105806108a24b8a030d3e30f4a203c020866b0e36138461984510b824bf202cc33305da03fca11806100da0bec73980590092034c0888137008219aca5e87a5101e1c6c2708c3310821704980845125f904de33594af008252f43d2880f0e36138461986c90b9e17443f68fc50b8216ec7fb965682230ccc07f80492846018403682fb1ce60164069804105da4b9c08884e10ba604dc2e089d8826f4b8c22892e482230bb419980ff0092508c030806d05f639cc02c80d3223e4b9c02088c125ca0f942e0876b02224982069d4bd0f4a203c3d487130f3e1e8400c80878baa1c6c32e95c30d821db4b21861702ca04dc35e81d92c92057411d83b101264504043815506c21c543778fc881271af40b281d90eda59240ae96430baa03ec0fd80410762021c1b0856b0e66014c1ca85270625014e02980930db9021e30b8391026e03ec0fd804107621e143c487830ef2212c0dd880b2b0e5a7c06985270b72159c14c85a080b3508c17d806d1ce603fca5e879f0eda0184176808725d259241aa805904724af202cc2fb05da03fc024806d00c2021c97486bd07620104a118e73297a1e7c820903d228603ec3b6964905f226440ec81450f4a203c2ea871b2b861b043d4964326ae3f74210861702ba07ec21a854d18ce50fc02c8218810f508c17d806d1ce603fca5e87a5101e1ea4389879f0eda0184020804905da08ec81a930722463fec0e6818703064c0c043840b24ca07e64ed83e4839b52f43d2880f0f521c4c3cf876d047601049f092ff00ee1144981407790da03d433681f92fb21734238844e80db0184a11804901fe0bb417d806d00ee0de499d914d25ea19b40c3871c80ef018403686690a2203fca11804905da01dc0c381cd01f6175426188c70072452c2e084d2839b0bec17680ff0092508c030806d092e1a1403b8227081a0294334851125e617043bd8587050a159494f827b04ce0a440e64227830e19a44128823103e1c443f7880f1026047425288c708e2136c2ea92f322421704b1a8175120e020405d8b1c80ef4ce497085d5118e20ec41f876d27d659241aa86690a22125c20685c10b0e15aca3792b280db0184a11804905da01b4285807726764b8499b81fb0baa102c1f293350b820ed42b489db24f224544d5407780ee4db417692f100924524030806d0a1603fc2e0864509b101de030806d0a16508c02480ff05da0bec17c840b07ca01dc9b0914d25ea0ed401c80fb0baa276c94587630a5a04841ae86e10e1501de030866b0092102c03680ff05da0ccc2288077276e0b3411392ef253e17042e982850715089e1da866b0a161d1496085c1044e2102166d2bf1af24bb203bd42109d6142c133807327b20a441aa81cd00ee451c2789286839b4484278926280ef15a41da81fb0baa1d44b24406d80c2508c02480ff05da0bec99c837926d64dc4979840b0cd64d7c3a292c504ce4a243b1800880c3013417d942306f203fc176820b01f601241f2851900da125c20680a5039a12249cc830b06920184a5e87370f3e1db4757807726a1018624b8685267a))) (q (ReplayFast.packedGroup 6 0x5214bd1837d2af61614716433593c6374a03bc333016202dc05d80ef03da001c23393ad0a7a0d841ae816d111a01dca16830880ef001c199833507d20acc35083c5072a01da19acc110669119e077846701620d742a383e488cf01c41f2406587ba019421fc3e301b904960f68125016e072c0858034886b28cc5534313838e0c4a047c0f1011a023c1a488cf011a0eac1d483e3008a017418380c3285207240b7816d032e10344cb946f057e2f14ab482b0811f03c404742ada93a520c2118627071d023e047808d07be0f8c1d5940f160d023e04683ab011e0f8c2e58a14811f0a0404786b1011a0ea418381c700ba233c1e5834f06620ab420693f4855b55a415695a908ce118a047c08d07520c1c0e481c7008a023c1d793e4857b0af43444059857a0162212c2bd15dd107615e896a87a30af4354408b857a022a1dcc2bd0d7102ae15e80aa876f0af41dc4181857a06021dac2bd0a8105ee15e817a87670af42da43af857a23ca1acc2bd06b10e8615e853e872b0af4526438f857a2482085c2bd02150e2e15e857286f30af449c4361857a23fa1aec2bd0de90d6e15e8948869b0af44aa4339857a131a190c2bd10f90c6e15e846a80d70af40354313857a199a183c2bd0cc10bee15e861a85f30af42f342ed857a1782169c2bd0ac50b4615e84c8859f0af425e42cd857a11e2157c2bd087d043615e810c83ab0af40ea4103857a040a0e2c2bd03890a06078800e84f7057c37f426f857a251a136c2c70be6045c0e5424b846a0aea0b1c9850266058c2ed42478b520f442b0855f123e16fa11ccb9b0102332a083c1d92d49029e17781070636091c05382ef04720eac1a640a7857a0c6405580a729520a9409085c91b61091e1d4835284734e541ad85c70789089e0f281d9189508662f981ca841b181430585048417271c72441fd946a211a0e5c30700120c120a5d575015e1092032c5a72aea2d5a024d1b903fa470c8e285c10396433c02480650a26052c8b795d10f464fac0fd8f792321052e0e590cf0092052c70140498396433c105960f2306470c29681cb219e082c9f884dd0092000c8d5862904963522105d18322de07f48e182472f5d07f60e583e3219d07362e084a2839700f48e283c3039645bc3d088132846470c8e290b7026e000c8d5862904aa156a0e5c1cb040a01d46cb97ae8397081401e8075238a144c1e187a327d6072c2db85c70b925ebc12789cb235607348c881fb85063bba0e6c2bd1f7e0a8c01283970f9d072e8e2803d07861e7c9dd81cb23825ebc1028075029647144e582bf05220a8c8c88db107ba0a0c42b95752cb246f20e5d1c5007a0f0c3d193eb040a01d4289814b0396272c15f853d054650b48c88003050619a438041cb840a072a0a5c1fb22de03c486791b92ba21ea43a081cd0296470a0e6c0e901e2433c0fd916f237205848c18007238a1d4c0e641fb81e246e454991c50a26433c074942323860f942e088df0482103ca529182839b287c8c841cbaf5e45ba0ddc3af057d06d6155950c8307169433941658726327a09bc0090429048615e82af0f9d03fe33484d4818f072c19c8bba813714541064083a7ae2a1203bc53d162101b603682870502466a036d179050a45a2030c6532ecd016604683a90ccd014e00493f080270edc07e8d948013508c03080830baa014c07f80090072016403685110cd6026c03b81110026130c2ff817d1076034c3b687cd258659241bd85c1071615949db9427014a57e423893db2581004e33585110baa0a141ab856b2c921c1c3b7881d10761d5c2c485f904da1534009868c8123001c5a74077812201da04dc66b0a22061c261409180a6020c036866b00c2175408880fe80ef014c041806d0cd6144403085d501fe0244b24876d00ed0246029806106aa0d5c11c92c480db0134041806100b203fc17d8379013601b404880c72c921dcc3888d98818f018404185d500a603fc088837f0d7901b604180ff00a6002401c806101f607ec063812100aa04dc3b696432c920c2c1ab806d25964e6492f41378f3e4f8a090c3b101f607ec36e86e50e1620ec3b8823a818f0ec402b89c2813703fc0418061018e59243b682fb06f2014c00480590135031e029806106aa0d5c11c92c6813701342ea803901f61c2c41d81210bfe05f40c3838701a64db496397b704dd020e02682fb0106014c00480ff00c203ec0fd805905da031c9bd83b5026e4dd40b2817d01a64b641ab809b03061a2c1b54183807232f45c880790dba1fa20b2c2fb01064dd407f84e300c104de17d808300a603fc03080fb2706061c43696c32841031e052804d00b2508437384eb0de1020e0418053001203fc03080fb00b20bb417d9423127a0de4062817d1f1a031c4c192c8818f0a141ab8aa516b2020463e408385f6508c1bc80e901fe002401c8059026e0134063808326e6508407984e90b820904946966b00e2256c5c0846a818f0beca11837901fe018407d80c702fa260a063c0ff00c203ec02982fb28460de439b800900b2034c0b286e725aa031c9bb4165826e013402c942101e613a415e88352e0e256cbdb85f107b60d24bdc82c8826f508c02483e4818f27c43aa86f680a7014c17d942326b24cf400480592c0e1e7c36f942109d6031c9a18f6b081e50c47b3934a818f014c17d935b0012) (q (ReplayFast.packedGroup 6 0x28140db822700622ed409d8bb116ba16145d788c91e860acc06d8b6b0cfa096445d8b9084b302c405b80db03e2401c20f8f8d05261e1c5c441b780622ed409d8bb116ba16145d786c3093e077c1c38f430566036c5b5859b036e19f45c881930433401c5d641ad806216d45da403182762ec45d781ad176608641138baf16ba09645cd813b176253f43cc87fb07021ec40d2948b175a125c7a1829b11ce2eac5ae8259173604ec5d88219044e0e045d9861500622d1214dc64b16ba09645cd813b1762086411394fd0f2a1f645d9829b11925bd46f78b9d045a0ffc5d583c912ca3a6cb9e4259968a04ec5d882590aa62eca12ccbb316e604ec5d886c90a4e0ccc36b83491706185c26b82b316ba2dac2cd864704421d2c416884904b2171431682830be6130c31b867e8a4f04ecbcc8a0489af04ec502421984320a6e3068b72843323245b996f50432036c5ce80b1024908665d7813b1e8506b62198a6483471b5c85e9799018904ee5b98baf02762ecc3658219293218341138b5d0346344c5d6958f06f606b45c84219800e135c5d98a65175e04ec5a283491706185c1998bb50d9607a415a83a916d62d74110829b172203140978dfb092e086226bc13b0db2001c85e80c4887b088417b413baf1a2ebc2d7800714ca10bc5d485a70e062ebc5cd941d0da61e54425813b0be62eccac18baa82772ebc5cd8ebb092e50740038a650da610bcac08bb52d621e5442587d90f220e345d98bab1fca185432f84d708ce2dcc293812f0c2a118c0ba843d00065cf4236811d02763c4c38545b587062d722d7cb9b168a001c5328baf17663c043ca884b2f1a152c464855f0ac216d4be68ebb0b5e17cc24b88748b6b2ecc36a85af89ae18545d545a58b0a2d722d0cce119ce1ca424f95cd044d163e32a895d080d0cde2af83368b17171c1ae429f8ec21e0414f4589aa1a5e0c2e5431181f6365210cc61707761fdc3bc884b06220b1c10c862e86b30e5c61a835908160e3a2c3c0210182516a1b7c3f506dd15ce04782648adf03c47014567840a221412783330fce159c46282050ea609d22b3c24f040a221419987e7000e231413a82a31f7e0aec0d593e48ac728b43c5455b83961c922a6c0431a2100fe020803f2ccd0b9ea2e82ce85c70b8c61d82e68a8b001c472454187561b6a29fccf3197e0a2c6494535acf2456a130c26113a9148647196408a33465c8ba828323c91436938932924465dac89743078bae16443db41fb92522e2c30e8bbe800746b48da80030b8246cc0fd942322d907ee8d582872bf9000e8da8003231e0c1c0fd91b3284645b4021850d219a3f9cadc8565048a04148c0450d8006463c0fd83e323650c1e001918f236a07ec8d994230a6a45b2001c00322da1464001916d00861a948da4003860e43348da85130ad614342c5881d277646d42b585132842508c27491b30bb2000a183c3070a1b46d414291aa860f508c8d9850d2c0e1e8c9f58eef2369000e8d69181039a45b40fd877d231e148400191ab0cd60a143fe41fba36a07ec8d685c10a12028c13391810a7e03c4a1093f52aca13ac290817d27b2000c0b6830707be46ac0cd814b0cd646c420694a7077e11c43f5453fa19a2bdc3b541fba35a1704284916d039a57448c087a327d607ec8c787b5235e3dbc29ac2872355146614191b48643151c03883208913012c0818488860b001c1af8215216e0c12063c42f018d13de01086070c1e1e3a273d09b16a60d1466c443f866610fc2b085c909ce0ccc85e853d10ba00840978519037e18d42828535025e13da29ac333217a217422e942306020c941c58b6e8a330ccc09790bd10ba0aec11980210a3211740cf8883017a5e3228cc12f066642f442e84f7a8465e02273c5c9066642f430f44e3832e02dc05887870635009600d8025182221fa26ec1ed2a9a008415c429f82ba097c14f44bd88ba05d2242c49f1ac9120ea9184bc844f266c6278bdf189a311c1138a7f28762cb2113cc4d0906313c623861517be27944b988510fba1b24596959f2d4e10f41e480f11896089c5e09615092e27ac08b822d0b5e0f94a16846289072cb42418c4e83071b0c242884b030618b4430869710551216361883110be193a241c34717bd0d6661a8483090a0d620f3c1e71dc1136634186090191135eb958632807700ecbb044d391ea22d4589849b163112de29a85512b9a100e53f8d9b15f10d9e051956485cb302415f40ab85e202ac17242ed85da0ea4201831905e21174a2d80ef06cd100e178834e80ab58c402a82f789ee100a176c2f106a5080e304820285d30c942a2823f0497009c176420389a61b5425b954904061e5caea4203896e134c36a954905ee4e4c101949d10420ba426b83530495135e178824b84960cba269c4b7058a0ba62f281ef0dae0eb478d82f12a9a0ba20b2cc3f0d5d006600c816489930064b2b44c780321aea262c0192b75130e00c95e6897b006439644a580321caa251c0190df5123e00c870888f30064406446b80322022233c01910090e56326868086bb1474168850486770cec1a38c1886770cec5d9407781e20ccc05d80b7016201dc1ae887f0d4242f4bc6435d80ee02ec1ae94230e8e45844bc82b314420d8603982850ca10d7605d897900ee221419991070176001cbcc83e905660cf434f8db11442) (ReplayFast.packedGroup 6 0x15e41b443ff84fa1eda1fcc42d19e50e466848c950516330a18ac1d92a850a66357866313d505ae1e9845f11d104f66b0813b827636246c08d870d9635d430a8b6503ca257c1ff8d5302d6125c25a84a72f7a04cc6bd87f70fe618f40af847d0e321f643bc884b0fc2349cb539505027a34dc2468d450d361084262852f100104f60af863d0d9618540f28391067e04f4844958d1102130420d824d053211ea0b5c3ff1aa604ec6c48d751b0e18546c08b6502720fe40b58d270692322c69b84170266068424f87f717821c643bc83152111105e0b583ff1aa6349c1a48d37001204ec6c48d811b0e1b2c5b281e508e605bc3d98d7b0fee1264bde416b9a4e361c6ba8b651b020fe409d8d890d9607940b58d37082e127c4a590ad04da0ba220bc3ff1aa6008409981ef217a02f485880bb0d461a743e8416b87fe354c010848d1a8a105c0998473217a02f405d816b0d4221fc6bf8882882f04ec6c48c051b010fe66c383f916c904ee6c38b6507f20ffc6a9813b1af612cc6c38b651b0235d401084170a961b2c0f281310fee52cc09981ef2a9a516c05e9483081a02d434e8816882f0ffc6a9813b1af612cc6c08d870d9635d430a8b6503ca58543dd8bc1022e0f2424d813301760b043e8948308510ffe6c08d870d962d940f28d75068a53ac3ca884b0262152cbef413b8276349a1fec19d140507f60fe89f487f30d1c6454107867e041a18ac255049a0c521eac56b131d0dde6558c0686db050c10b435783de05bc0ce819e86730eac0464277894e544a0f3c60d013a5cac010860f0c0e141400385f30e86079cb8d82770fee1fd43ff884b10521e6c68a95830d221bcc19c83a719b10ce6b8d85f30cea238c3768c7e84ef001cb8d84cf092e104420683f907ea09da0f3cbe719a6342467b83850c2a079a189c41709890c1636b85aa833b003c097819d032a02ec26e833902820d3a179c2f72fe20182174d58312465ef2043d17922d201248b5917306ae021a0a9c4fb131a0e2a05fc007009a0384061809f014a594ca118215001202fc0d582bb0efe233c51740e181c20854a1185ea81c30ba4a1084ed09d2001c1af8215216e072c05f80b5001206aca11804d0bc628e4be086bf01c20374311957b004a54cc1754025804a20e2070c009009a0a6c07040e782de1cfa070c075216e0134a0383df2aea038401283af10ba1d641798b1915e22c7c5388aa101ce2b6c587883302a61e62179c305085e0bcc5de43059cbe3a8406789e085e710bc72a8ea701123a52174c0bf042a00240d582ba85cb1b4c4e240bf842a002400393e5017e0ad4a1088a9048e037205fc04d000e02fc04f93e50142164410a8009060a508415d877f09d216a411f81f307a90abe29c853d0a760b3411682e4853f1a84174429b837e0c4a12cc03d0ed502660fb809883d7071c0f540ad871602b2123c0f1285106b627481ac8077010c01d4029804e00a2112c4f50e91088e0fb822480df01bc37e4219839210aa103c39d0bd907ae0b584f883af07c430c41c18042075a0dbc1df0bf906b627a8c56831b063449640c794be031c488418b87e630d20b6c425039504862ee922681830ddc6b1409d9a0e02740b68cd6813b0304687809d17d6062c6858007153e32341c38d19056a32640668121198e5aa414f871e824306dc09081ac836f062c6858007153e33940608d0f013a2fac646842f19e20e1c36281c1272e0ff20d6c18b1a16001c54f842f19e21b640d6814b07ba503a0d6c0c11a1e02745f58c8d070e1b144ae83fc8243062c6858007153e10bc67885a70db20abc15a8f5d035a19f409083ad0a86503a0d6c09d0182343c5f58c8d070e1b1480383fc83170304687809d17d632341c386c51a32077c2c2836d085a33940f88cf101660acc06d867d193202e41458193198e340439883f312ba270442c416d813a030468c8d0f164e2faa060cc8d02da0304685809d0316125c2b68ce52a0223320c5c0c11a16062c1b641a98c1a3d220c5c16d018221ac685809d17d6077c0c587ff099d062e3cd94fd19ae1b5c1f480010566036c33e949705da3d220b6cce5191a0304685816d19ae062cab588cc831702745f5827b1a0105b66638c8d0182342c04e8beb06da10b467882b32ad632641798d0081830304672413b8c9612a445640c1800e2a7c30086d50b4e24d406082230389027649a816d0316342c0038a9f085e3394678955d0b4e027468784b90daa1c0c15d954901820b342b0813a813b062c6858007153e10bc6788ce502da335c0f58c8d12ea1e6404e87fb1a0212641dd418b82da16dc0c582c482db062c1b68d0b02da06aa0c5c0bb19c905b6672818b126a0aec0d4816d06a60d440ba82f12dc64e3412397c08353062c15d85a9000e2a7c49a835306a205d417886070c1e12d405a8207081a10bc28283f519e1062e0038a9f126a07bc25a954d017a02d421780352aba33c20a8c7f70fea1c6439081510352062a09dc4df0d6e27e4213403180622ed45d781b7173604ec1139581164d04ee0188bb502762ec42d28baf043209740db8b9b035a55cc3c9875d051a2d7210cc13b176200c45da85a502763d4c0db87b117362ebc0188bb502762ec412c8b6b16ba0e0c3ad897517221e4c41495770431096607285b316fe135c0f680b701620c8411641b78276))))) (q (q (q (ReplayFast.packedGroup 6 0x1174043840d07c6004417880051b6203742bb85c9059a0c940a9400588ba021c008851d001a184417883dd081a029423080050042141419b853d0a6e0afcaba85b10562102416085d711790046006851d0c221184008942306010046006851d0c220f7422e8087081a0084008942d0a0a0dbc0098351002a0c7c0454015800a01f428e81c1285a0024199845308c211741f180870be6152c00a81e701325ca453e8d93111226141cd82e512a65a640ab8187085e314a00ac2c10efd004e36c834902a5004600483dd08ba021c206845308c20f8c00284f30abe14f429b8011002602643e38225055d004e043800508ba10342af853708a60f742798011058a150416782e7044a0d5c002889914460e1c3e84011ab521cfc1b5400d88ba021c20680a5000a14741ee82630042003443d82cc801b5b6c6d882bf058a55d43138408800b021c28e800707ba001422e84530c062b3ca1696db292636c450c8539081a02cc20488ed0c4e2bca002c005000e52d2002c005000e0f7407880870a3a2b3c22e942d078a524c6d88a19081a14e4a1080b9016621fc20484532b52118400681bf039e1094180400d81ae048c18d4005801a001c00280870a3a008422e80b901660044a4e949307c1004600380052969003617688b8800b001c1ee80f1010e14742a582f100120bf401080b901761174a1696db292636c42068539045a02cc0c88409186e112c1a8862708a6000404c8091018204cc00a8011000a005c006827500da004c18882f3242502660248b7d007e03344688aa92bfa0f042899203242202648f840cd84ea018417b84b105e60f042899203013348c4916879f0ad6177c04c40c181760024048813300c221b4036409180120ccc048920b030e01b2048c0070276304c64181df0122133c2f7842d0fee35bc3d98d308123077c0c3849f1b162da4b0a8d76810f0f7404380910182037c06686432aea019416140cd8122021c06080df08ba161c06640dfaf325e32060c091010e0f7428e85f30a96030400396db045a21e4bcc81a28183024404380c128ae0312066c6d700420f74a1689f7035a037c15640c1810e0f8c06085f30a9600c43d880cd010208e41a5809c819b2bf41a58aea81231174229808707c60244003855f00ca00840e895fb006214742f9854b068e0304318808110a21fec0ea40a985063082048c03108c22b3c6d8851d2db650b404383e307ba17cc2a58091045a21e4bd083470182000c0a4834b2e2e0acc357942312110246ab789ed13ee02444b88347035a1854317938911ee214457f8af9044e1fec0d0408787c60f7428e85f30a960ccc230821d00420334a49942d2db636c422e8539010e52d445c80310a820b3c054956f13da27dc048863112e255d40d68d59043221449c480df11ee02bc2c7872715fe089c6a584031f222b7a054cdb10666152c11688792f4202a40d1c7b106965c5a054c3a905660d241e886af241609d417b9431048a08c40d1806c810f0334a16853908ba0f146d8851d2db6524c010821d08c20f8c1ee865b037608b417697a10a02189c78d82b301521abc13c920b00c209d417b82450462021c0d1c187044e02dc0f58f7a819b11742e3855f004217241ae81a3000e11841ee851d0a96033421488f70189033600381d12bf617cc199863110a21fec00384530f2e00c406681d595ea2be40ea8615096e2f02066c3330c62214438280072f9a033449f82b51491075657f8af90aa207941dd40cd83c203320ddc9f72aea0b0c21186270151068e2e385c9083a098c0ea40c1818207f400385f30a960374032821f2bf607a40e840c1a26614742a583dd292644a489590fb0a2607f40d180c112e20efc018944d0f3e07949ea9014834707f41ee9133224e06ecaba94230346439416282870f8107f60fe845d081907f6894942321ca57f4a11851d088a08043da857b01ba52a41e281fd132509fe1a4947282db0d240b6419f8856542c02b827e82d302f407285b3031a4f2c0b4840b033d0336066889484ff1b1c1c697df2d4e11d430a850b2c7214ac2fa881110261b7c399827f109a167423c43d187a21a9a136c8cb06a1096e2e4858a8393074c6d441bd806e0ca44be410f839206f4081810f039507a612d874f109e18c208dd773050e5e2a083cb2b166e2c82048ce7715ea10cc73a4089969e341423d8d0d01120b843fb884b0e32046c04e86c5194e3014662848d196e185c856833f020e09b43174089969e07a466a809d1a0a024454e808919f107a6653809d1a0a11ec68686c501222a740f48b4f098a0d240048cb70f6627b426187f719fe126448244c58122329c5f481ef025e008485e86a3057e27b43e38029096a0b04aba80bd216206b46c744c3812209dc3e3447d8e4e41ba23dc09113da329c20dc4b30f2d046e162809188f62fa420d8d0d08fa335404880e9027a3414362809d0566068464b8ca70fee1fcc38c877910961e04ad18cc5091a32dc30b810721125634b4f833f1a2a046c4ca44a987b20a4a20dc47d19aa106c653447d88f62fa4682847d10e2343223ecca70f2e11ec5f484971a0a5e7ca45447b8176338a14ac6c103b20a540d0442b83c6308c376441badea0084bcc86d70002106c004834901de08b41dc81ad0742192406483dd041a148a20dc0332f31105e0e5834e86d3) (ReplayFast.packedGroup 6 0x580c0d1415b81fa068a04ac20302b6025424142038ad20fc41f7815f082a120a053c51b0762029c88f84592f5e088c89e41dda26e57f40e891370086450c00291450a3607742c283c30f4a203cbba81a283bb44dc8a181db224e0744101820506462b4c02181dd227617a41648fd707ba44e2101c1d103b6449c0f3c00502e907760029145228607742b28db10af616dc13a8fe683bb509c3ba8471227a174c1e1879f09561f342248d8d111e03d488f804905de5b920edc5672f5e44da0e8d143226e010c0058205039a0f0c87e87a90e82074409a87e72ebd074689b80430016073487e85c103a21f5c7f341d18016081488891370086450c13a85c10d4904d609a83228347114489e419f833e001cb2f419fa9061a14002870282e72cc41a3857c82ab12d490582c12a950476ab882030d0903fe0f186ed0f2a212c3ec87190f36542c040819e81f30fcc249873081ef4c7499692751e2a44ca04bc0f1263a4cb493a9133049a025a075c0972639033e0038f1f011214fc2168390815734d42168d30812f03c407491331db649d2049c0f1010b0acc3f84075acf2036411e80f30096122403782d280e3098c196404180960af43c381dc805f17040b9400ba6ae00bc04280712672010491a800b00e900be0498085008248d403893390a36002ca14808d26ae0afc140817d03de0b541528049005e4d64055855d25cd024e0428071008a0104005935705aa028c2c881a3002608ac15d4085808248d4afe933880e34d5c029c041246a14548a0933910b6025c3d481550f5d010699c800b06be00bc85b9358805f0124017804122824f8c3d48713001640dc02993130a3e053407c80f7023a02140be81db01d6031400a96950905014e0208071228101069f187a90e82145c02092352bfa0554107402f805e023c989402f8092014c99c93e30f464fac020935726a617cc99c800b118219a434284e1005e16dc15f83df2aea2912029c05306664ce400592352bfa4d5c03ac0cf05a9014e024805308a24d3a029c0752282024c02993128127024c03a914126724f8c3d2880f0f3e4e9402080fd0ba6510c3b4905f067e15bc940822f07be4cfa049c51126ad01d607e933900e2147c9894071a6ae4ce4049864125cd002e038933900ea4d5c0059235012e0554afe4097af5e48d2005c00b267200c409b81d126264d4c0a6845f0091002e038800b267201d40f393568017002c038c0f12281002e038800b26ad01c60789141267200f403a80e900420f949ab80710a8e03fc1e197130f3e4eecb3c80d9054602cc05c840b01e64aec01a8489021a15ac04b821908c5002e074933901fe5c4c005851310b61e7c9e28075268e15a41f7840f08ad03fe03a81f92672144c42d87a5101e1ea43a0879f277601d4074802107ca01c4b3c829101b202cc05c840b006a4d4c07f869901e624dc95d8489021a002c2b5846304d60866af182d481ff4ce424b840d0f6a03fc91a82d5079903fe09b90b726264d641a380fe83cf144c8a080e92502268476d92350e8e04dc98941d1807a00c409b9313029a012410d804f26b21cec97341558fce5dcc9ab82d5026b0a8c1cb81ba819f0d9c10280132f5e4f1c13240c19fce159420392a8802706ac1ef857f0026001c0aa80c114165c2412b85fa8183001c03e80c102aa033c4ba87930eba0e0c1f1805d079628ec15d86a3145609741468289261a4c4c0e69268819f001c1f180cf16023a24738842f15fd033e0098007019e04d46fb40cf87c600840674155802637140038013158210bc6e141359bc610bc56840cf8e0612e44d240c18686004e00380c100261abc2d381e680270f8c2f585e32f8206ac003807d01820174010807507be285c25a80bd017e02d4b4e887f0fc65d243de85f308a6181c27b95cd0a0a172c557836f0d7e10d43fc89e117e6033c00940c795f652f2060c3e300ba06ac003802107be178c50b8135096a02f405f80b52d3a21fcba48607018214140aa836f018d055605f84fe826b178c1ef81ab000e01f402e80750afe074449f86cd043211343ca87190062055409a832f2afd086600381ab07be15fc321417f82c605fc15b8ad904d25772108c36305f1080630a84c8820f041c31c88a48133501404c873d09c2206a0fec39301aa38643b384a483d70c240bf41e987be529406e41e79eba593a0f0cb31068a15f20eacad1159612645644099850e19ac04c41d3a48e406492541cf8486442a0e0c66b07a9051e7428e7519c23a1c3688146833332242c28d08832b11c4bdf890309362fb2065c49d000a41aa035c3df001e032c15d80d900d5032e00780ef038101ae14880cb03320654025810300d600d415c83ed07ba0294517877e838307bc0818195004201ac15c800e8377028c0dd41bf862e092c7a841bb95a60aec35383ab0389068e36c8ac50b950646003813d18e60e047314187a63e001498d4157807608420a9d795152d052655d8c78827715ec2d6409ba4e24ca404d9222801b00343e3412393723332066c33b149d03063038a06813314544d3409180120d4a045c0810139021e5998b9317962db40e98b62802f01b40244015814a1a52009c6170c2a3832008c03f22e1001622983dd000a021c22e840d029623b2002c021000a13d427d825b078900362b183471d3d0016006851d0c22)) (q (ReplayFast.packedGroup 6 0x375c6b2830305ae060427f4051892e0094002800700a201d478f86af0bde103405980bb284604cc039830501be0d1c6b440df8232360a039c02500a201d4a1180071e3e03346b4406f804a0f74039822c80a301bc0129423092e03c4002800701d2127403a97a10166103406f802100860c2422a896511da0144b18806081ef0fe40cc40df800e284a03ac075004903660ca8d03120633f206ad50d02f60fccb8340d390321032037c0252846125c078806f081a034cbd587b509fd034e24b802500de103405d83dd01de00140439745045a4e7c0b94087800e00946d880b3092e001420480cd060a033415980bb000e034c0bc808701aa03641a38b2f093e2eda06ccda31c66094475140d59d4e0d1c5de408781aa021c1a380971d890356003842d01aa3b1c1a38bce81ab10b40038097093e0d1c59a40d3804203cc012942301e20c6c0418855009e5e8c334833c819b001c4ac850713d1025e04b8c6d039238ea04bc007093e10b4638407587ba068a039c6a307d101be003805b00de21e4012854b000e36c403987b12e2e0e8c30a806a80e70094a1182b3121101be01283dd2846052c27f406b800e31da02dc03100ee0d1c06f8db2804b03c403782b300d601cc06d83e52cf20f641e481f100b602cc05c8007004a022403a88b1169a2c845a4803504ee1b3c5138b4b167e2ce4a59407581e201bc159806b00e6036c1f2967907b20f240f8805b016602e4003802501120334367807511ba2f8c01a809d144e1a1c04b40cd81e201bc159807301b60f94b3c83d9079207c402d80b30172001c0128089125e33dc01a8a27013a21ac6b68097812e03dc288846e80eb01cc07883e50792016c003802501121b3c13b8075013a321464396a72abe52ca03ac0f100de01cc1f283c900b6001c012808904ee0274bcc86cf00ea1fdc3fa87d910525a9c67d83bd19e901d60d094b31a0501ce037806b000e009404480f11e3e3a64039809d10d60f941e48075085a33a4b5387d50fe60684bcc8cf280eb01cc0ec800701120acc6248ced192a33dc1c980d502725a9c30a87db0fbe1f742358767091e18dc70c909902b2330c12e837080e7001c0448b47085a2d32037c007004a02240378f1f05760a4403880f101d20f94a5280970b06532a038c007011202744ac842d023e2d1a037c0f300b601ac06d80f107ca09dc1eb80b9000e009404482bb2f7228c4213818d07ea102c086810308c630a429086db064e0b4451a860f141e4e2a02dc0f3004a001cbd0805b00e23d7202dc025000e01ac04481c320d6016c04b802500d6089c6708c810062001c044809d01be19e4673405b80d6070c01280f107ca001cbd083d72e0e50cc1598025000e0224bc6812100b61704bd7931a80d703c40f6806f00e601aa037c025000e036c3bb406b800e009404480f101765e841f283d900d624940a9806f20d6033404b406f8162085485b8124804b03c401281ed00de01d48838021016e0af42719421216e13b446b407580ea0364042d67906e501d601281ed01e201ce05b80b106420f92037c06f06e501c635183ad2f7101be01281ed01e24e64883806b042a42dc0779421039613b408584250be2107a012c06f00e600940788085135101be078802500de002c12a804280df009403981ff00e2024c0374071af32187cbc6885d020e21541bd807105ae0d02039c02501e21d1c03997991352187c42e810713fe0dec1a04073804a03c43a3802100de07c41d686a100e628844db8a9080e7009407891070e8e01bc159836122c101be00389a904c225644f48107056e19e42734025804a01cc0e8806f0b822fc2037c02501e2441c47d807303a200f40378afb265a0f0c2e185bb0f4a203c80b90b7265e19acbba932308aa000ca5781110b9e17442644073804a03c488388fb00de2bec039803d00ea4cb41e187a5216e203c3a6932e80e703c40129107000e04f447d806f22660a1488790b701a601cc89a82b30cd6228c0c8407581e2441c47d806f15f603a401e824124ea0f0c3d2880f216e1d3493b406f81e2010c934800b27160962012c1cf01e20f94b3c82b3273208f40268215216e03cc03a806f03960b4c16b829f0049074607891310b8244ca0e7c0f1097e03c415184ff1856001c09e95fd0241068e11686a307d25ee20adc0072f425c5c7a981e305b60e9c3ca884b13ce21e40a385532fbe40e20a9c0b709c623f209ac9b90411048e5f68bd505162f6a053c0f1014e5d5c02b87c8812f03c407480970b8244c49398edb2635047e1a2812281ef03c407480f6814f03c4074973b2e261112027d107000a013c89a81cf21ed013ebcb815280931c3c8b24043814e010c8738137226e013c88f804321ce449c08f84652ac201241869144823f449c89b800b009e447c02190e7023e086c37c9144823f013c02190e7216e072a027c04321ce013c02190e7042a029c8a1804321ce0bd48a28009224e002c314800b0b82012489b8a932ec6136c2aa40a78086508c87340439de607442a591370086450c0ed8005228a029c89f84fd0cd21e9440788c709aa13842e785d113b2170c2dd84c8814f125c0e891372286076c8938005228a146c02182051de60774205913b0ad257f41918135078643f43cf87a90f4e1db49e287cd0e26029c024815b1306047c0ec80950272) (q (ReplayFast.packedGroup 6 0x36c159867d00ae132c24b833300a6089c20683f3166215f41cf8553027256bcbef86150f76045c42883c90fba0dcc23680051d35014e019805100aa036c01282b30cfa015c24f849b00a6401c6d38b310afa221c70b83491be1014e24d849f0066014402a849700a638bca89822880a70acc1bd805304be3684a898da680a7009407880db026e0acc33e81f104ea00cc01081ad24064af4129805305e6035461a4057804a04dc20780f1000e03a409e8275019623e40304055899a125c159800700aa02cc02b813d120e1e748038075093e3a946d78bcf1c7e05740fe81391d6901d60128055026e001c02b890701e204f415980b3092e1e7480382750666303c6188c7318b238641be825f0eca480c95e884b04a619a4318809680af009402a81370166125c159842d00ae04cc6058c5b0b0a126462a956d0f3a22ec6164057885a125c01282b3093e126c5de8d711b4a3a743ce90071c6a0dec12f8ea72406154c0948e110692378a02ac00713d6127cac840518dae125c027806f092e013c24b86d70d06192c5a1404f81e20acc0128f1b2b9604dc36b80332e0e22cc342800500ce0592019c04f00a200cc24b8ce719c2089c24d8cdf0c96516c04e8031000e022466583eb19b900ce00380512f42036c0278025026e320402a82b3006619f41d5920b19ce328401296f506920ee41648f5d045a3f041d0405580a200941998ce11d76332a028c04f004a015c0f882b300a20eac0378075191e036c33e8025026e02cc07880e904ea482c1ac805480eb015c0288025075601bc13b80d880df01bcb6e86ad0d0901be259806781b600840d684d880af019c259879700ad019e0278007011234245f68c8f19b210b413d8cf304ee340a027c06f00ce5c6c32d804f01b2125c00380890d86009419980f1026e1484a898f1f1d32161424f8cd300ea33b4a7a825d0b321c8c021953100c101be033865b00dd019e32d804f01b2001c159805101b619f480382770ae232044508c9080a30004012404f804a0144051804f056602bcb8782c90001013e32d8067009e01ba033c00701120094199805104ba5c6c32d852100ea1614766404f800e0224012833300a20974b8d865b0a4201d421680a30d86013c5ee8ccd032603bc03383f319a1013e027802480eb196c6698c8903321d7c17f405181e201d432d802501d204dc03b800100a2021c13a920b0976102c61a8055819601540304087804a04dc59d813318f20d2463d82950139014603b82b30cb6001c0449007019e021c028827306fe31f2043c123026501460d7815902ba014465e40778566001c04486c30cb62d345f38c89033207641c383910326420a03ac02506665c6c03a8cd317ce0e1417f87990e4e40fc0c78cc302be420a03ac075057501be037802480eb196c2908007011210b4361865b004a0ccc2088ebb17ba3334ac78b7f03163342037c3330821016e01282b3290a24740dd405786a60092028c4a701f1013e1998eba807f001c1ba4025804a508c03a806f00a203bc079803f00ae02ec05c804f00b6117c17d86232415016e01280050612016c01f81b300e3001c5218b7a80b7013c01f8025000e01c4159947314260acc0289799091a033a027c03f00ae02cc0128051000e013c03882b300b6117c22a840d2f3236c4204888b019d016e0038a13004a0014184404f807e015c03780f1004a0f7402880071606013cbd1840b08be016c6d880cd0566521403b948f07a61cd203bc0f101d20d1c0a689b508262674a5782430b0a1a3c8764057800e3d4cbd0834710f100fe0128007007e01dc02b875309fe01ba02bc057014d01de0038db12861015e0128051000a001c02b8db1290a0acc184899880af014407880e908be143201fc0f301de014407880bb017200fc02b807705f6117c311809b225d01de01f805700de009400280071b62021c259810500ee0c2439a405780de03c40128005093a0f7407484450f92015c257403f8176009400280071b62021c22f803f0129029e03780f1004a0f7403b892b0152029a04ac0070612306c7c48c1c810f01bc02880f101d244bc9118477263205840829270807f02ec00380251b6202e4bdb845f0006021ca47803e810f01bc08284fe807f03c401f806f00ee02542c28087053a3b1204ac07701e2009401f81d900de001424e83dd00a2001c0748089135a03441df894309de1e7c1438245028a4f147d3809524d9021e003897100de00942a580f10b0a16ec07b804f135a06142e985cf0ba21324228900e80ef03c40128005093a5e8c075406f804a0014028806f0f7a117c184834280df26a4003813d00de01cc78f83470bdd01ce6b7842d1b05016e02d8249049e459a02dca95218901460398051092e0094002868500ea01dc05b805b026617bc1a380de80b701440128005092e1a1403a807300ee02dc02d8051004a001424b868500ea01cc03b80b7010e103205bc00701123c7c299842d0c4101de00380bb00ee5e82039c021092e00940028007284636c41e286850eb201d408684ff01de028c9ec948501e6040c15980b7083e1b6c4d18072821b001c09e8d71085a3612081c025000a125c34281030b1a23c2081c025000a125c342840d01660094a118051092e0014204956d11160acc22a81ea81634f642ba86b280e702c405d83950eb2) (ReplayFast.packedGroup 6 0x6741998007071a081c75d8791092e3dec3e5815902de128c254887907d610ac20c8e6c808302ec019403f804a00cc0ce83512f720084014815280670094078804906a60d440108033000a00fc42a82bb0636043c3e9823300d900fe00380331b620094002804906a603bc079809106a25c1c01f93d900825bd4342816b15e5010600380331b620094024835306a203cc07780052e0e00fc9ec82bb01220ccc02088e916fe056a020c049004a0d4407982bb00420ccc02080a5084e056a01fc2d7039622341f6836a806703bc079802500920d441858091006603c402782d3007e010cbb9800b062e094c1b9922b24221224b0388e90f3e114c3b68eaf246100fe027831b00920aec010802501220d441a9800700a200fc14c82d710de05c43e982332d3a09b2028c0f3009e0b4c18d8049057603bc012809106a20d4cbdc95750592014405c83f500aa2dfc1b493d906c60f641384055804208cc11a84892f021f14106816280a30124bdc82c9057603bc012809106a20d4c003888d00a223a418f80ad0a8219ec3cb405196fe04ec9ec83630b3d013e02482bb004200940488351006603c40038855063a0c64bb9804f16fe0a62027c049000e167c21382988093009402880050a96013c0598049056607c4199800701d236c402b840b00aa087ca868083072e51cc61a802706925ecc1fd83ab038a0d0c3928071090e25c4417806703ca2f04bde86970c2a1fcc6c882a11bb1019e6fb87391836161418a4055804a014402a834f00ae013c15980071b62521402481f1096603c40108855004a04dc002849d081602cc05c80e90686019c17b82751d560182036c3dd2e39019e010854b004a04dc19980f101d20d0c39280ef05ee09d41ee82172eda035c1cc82310f8a184c5e08bcc80ab0094027813700a2001402b849d081603c415980071b6252141e280210a960124019833301d20d2425980ef00ce04ac3e989c100aa0bdc13a80611d565db442d879f0f521e943d086df0eda1c4c40787c300da314421d8bc11b5a088470e406d804a0bdc2a5833301e201b403986c30b0a2df4907924900de0e1c3d687bb184901ce708842d1c3501be70f8387184d01b617b80050a96001c11083dd08be08c40e9806d04765c644b8804680ab00941998007027a01542f78073015618544b8807b10e5019e01281f108be05b202bc04f01e20acc00380511b625214012813701660124019920b00ae307c1a18349004a001409b920b0266001c09e86850042152c19980f113a2045c177896507ba035c0e3836b1826077c36784cf0fee054442581fb12e62d9a02bc025026e0124159800700a236c4a42920b28e60d241a14051804a04dc02480f100660144049915a80a3013c2598025026e012407882b30066014429a837280a3009409b80f1056600cc00383732cf25e2cbb9845f00a204f461f8287290a5de42b2854d186611743358c0680a300cc0f880f10566009402783732cf2014422f83ab026e5dccbc583c9066617042e180570376521456988670d6a12b427d83a104220d2422e855b06ee01c43dd866b1bd1015e01980f1004a013c09b82b306e659e4bc585c30b8207c402883c9066630fc2f780550f7601ca02acd67085a35ca029c45d082d0146078845f01de009409b840b016602e433e82c9138230fc42c845d03960d0a027c02501e20acc019805100a6036c09b97070cfa22cc02784bb200e0154bb98c3f026635941bf8d3e80ab014402784bb00a6015418d805700961164bdb844280af07c402980db004a01440278007078a0acc33e84bb200e11740b68335061d01561ee81b0809f009402980db01e20accb8388b30cfa04dc02880490066001c905915b183e0f146d8804f0686036c446802503e20014159867d02da401c1ee8292809f036c41a9707004a0c6c02a804f03ad015601281f101b60014159867d00aa509c803816d17c901561ee972080a7014c024802501e20acc0198007026e5c1c35788b32416456c6d8948480a7014c028845d0976001c228845f078a36c444581f1004a03bc0b6854480a7014401280f1056600cc1f29679026e1abc0808c3e80a31b5c028805300ce1a12029c6d708ba5b7433f8d3d059101460f888350a8a014430682d307f60c6a028c0252e0e20d42a2804f8692050a024c4970092013c02484970dae11fc341806f1685012602884970566001c0298049016601546068c6b18de161402b956d0f3a22ec617405780a201545998049016600940788053075604dc24b82b30066001c074805680ab0124059802501e2014c1d5813700a2125c1598033000e03a402a8b3100af1034057827500c201fc1e087a10f8610dc20788172ad210240e28db1072e30fa02ac02501e20eac24b82b32ada1e7413a8055070e015c04294b880af125c078800500ae2df433488a680af001c6d882b303e2009404183970316034c1d940559c7a36ac1bd825f24064af4129824505aa37dc13f82f6809300cc01280f100a604dc02882b3000e23c4a26970711665e2c5be80051b620124a42866d200e38f41bd8c6e80a705dc003813d00a2014c6c2849705661abcab686c3006635ac6a185990c7e0acc68b8393004a0ccc6c18d730aa60802029c2771abd014624b803300a2015402981770266544c2424053804a00cc028805501e2)))) (q (q (ReplayFast.packedGroup 6 0x1d04a339252812b022c048c35106a60f9400f808b2f82178c0ba82f108a61174198840d038e0504052849120c5023602894b90229022e045808d01220aec05f80dd05460254002800f087e00bcbc084ff0291025600f81e907c90236048885d057602fc04a80dd07ca0a8c002800f09fe0232048c1ab011703fc048808b005e067c060801f01c103fe0ad8f7901b903860998051022a070cb5880df01020e92060c0bf011613fa04ad39901b902460ad80908117056c04580918db20ad42c480dc8117007c045408d802216dc4d7808d2452487490081c1243502362db95fd263e0264986408b82b225642178134810b007c357405f8a2214240c3402fa266003c02f8085284600ba042c05f000644a4042913527c61e943d1880f27d6010c16c828504ce443a042d0b700bf439402f82870085017e87295fd225100be87d91310a5a03740fb91290a2617040e6802f077e43943d28195101e000c57b90b7027a44d402f8581031101f6129928880cb15ccbb9405f8a2e017a01cc039059501463df80ee805b11f44314023aaea04a200fc01f03ce019200fcc1700fa169c2e586bf2f821c0c007801f066605d425e8353011a02441a885f308a6181c30783e507ae033434980232b9a23dcb71848128de00c4016920b12a63204040808301be0ba406b402d831a168404085290085008e06686930189007e60b807d0b4e172c35f97c10e0616dc00f845308ba00b4011803101fe01442d080812f82003c2d380290b6e3d7408483e501ba44cc8948699216e031457b84452b9a0302011c02d0b4e172c0148693081a008c10a810907ca037434c84ff0685008e303860f004500b660b85a70b96187cbc686070c1e1a4c2068023819a05ac2928548803f305c03e85a70b961afcbe085e30e0600b4042889f017a007c083895902fe022c16e84cf0fea1c84011408b83c2522a011c08b012a008c5c240959cae0d1c668402380460562045c159173e2e9c011c15f2fca26a200fc02d008a169c014800f0e06007c04297c1113e008c1f2884501ba109c34c80e109fe102c3de4023817a125c59880d90362118c2068081089e008c02691350b9a44a45288556810b169c2e586bf182e1c0cbc6807d0b6e00c407f849700a202140c8820b020a004c5bb40858f2a1e643fd80851cf239d473d8cdd03420204113801314a5021638c81310116542a028c095010a0144098956281ff042c7438a111c92283473a8e8901fe0662085cebb099e393472281310fed04160188e4d0472408c722402d803e169c0148f5d0069007e60b85e3001e007c0168145108a037407282a3178a267c089810b08c6066c082403b876e0d6a008c54d00760042000c0012cbd0476000811c838b00040ea411580022822010c021022905260008148802b000400a400d800200320dec0010379070e00084348367000418341b18002134a0d7c001053506b6010826e83470084410405980020162007c001001d06660008494832b00041af41938002210a0c8c001089901f6000807c806f000401b418f80021392093c021024d063600085508317008434e4185800234ca0c0c001140105ee000856282e700042eb417180020ca20b5c021146905960108c2882c7000446a4161800257ea0adc00127c9056600089d682a700045114151800227da0a5c0011429051e0008898828b00041e54143800227b209dc0010d2904ae00096f6825300043e340a180020282092c001278d048e0009652824300043e840238042008a08fc0011e09046600096b6822f000474f40c980420322061c0010185031600080c4821f0004162410d80020afa082c00103e5040e0008a6c8203000444d40f980022b4207bc001158d03ce0008aca81e3000452e4035804200d2077c001151d03ae0008a7281d3000455140df80022ac206dc00114b5035e0008ab481ab000457340d380022b92068c00115d1033e0008a60819b008428240cb800229da05dc001157102e60008abc816f000457040b380022c22057c001155502b60008b048157000453840a980022c5a053c0011615026e0008b0c812f000458a409580022bf2049c0011599021e0008a9a810b000457a408380022ab203fc00114d501ee0008b1e80ef00045444075800229ea039c00114ad01c60008a8a80df0004543406d80022c6a035c00115ad019e0008a6280b70004541405780022a0202ac0011519014e0008ade80a30004575404f80022c62024c001161d01060008afe807f0004589403380022b22015c001153100960008a68800f2b8c000c03303da00940038041006204dc010802b056600fc024804f095221e435780010c2a014c271819700a20d3402d8e09087a367a029c04100660094024804f0952000435783ab056604dc0ce800707fa572c029834911c9014e012803307fa012407882b3069e526446d83b5000a30fa028c0f1056600840128033026e07b4199849709c6065c5e0834d00b6152c61f404f804203bc0128033033a07b415c815309ba042c0294049806600942558356807f0104019802b05660084012819d0062001c0358e791cea39dc6ce8cdd110e381c271815306ae12a2015c041005600fc035402b808200c40128333000e01247428e4900561e544258146809301043d88007009200fcb8b4049808200c409c80250066) (q (ReplayFast.packedGroup 6 0xc84073403380ba00cc3da82748067043415482ab00c6004c01d800f0f6a019427f83ab075201ac03f82d1025a0c741db8235042e15dc24580330cb101fe042802280d7001429e81bf00d3072c011406580ca0954044810d0552018c01d840b014a003c03581290b8206e41f983f500d2059406c807f0f564942032c06500760294031810d08160aa43da806b08d201a422b83f307ea2f1411a81650afa2f5c06c406b817a07bc1909575001901a6199800f00e50196199800f000a01ca023d575021900ee3da8063021a0aac1548047075602940628163080a00ec032838e808f011c3da90b709fe12840078275002e05340184047808e012e052804d0185011e05280c502c6011c291804b00c60eac202810d07160e3c15581ad00cb3f041ab404b814a030c0258072808f058c29e81b502d601a4a1883dd085100de00a90af00c5004e007800180025084026821509d21234009815b025604ec050823f06e2027c35582b1021900060008013940607bc25a845d02c6008c24681cb10d2107c08680e502a10006086815b02e60314000809300e60ea41d580368003043406280450002004c1f28047027a0484213840b00ca27cc077406582ee456c9cc848d0045011e022801307ca043400080c5008e0f5c213840b07ea008c634969d0199011e0a3815302520e1ca52806480270434000815b008a00141ee95750242004c0a38153070e052c02181170d82152c24681cb2fd205ec1638b7d0102011c2c2806a8127114c3dc407f800a036422e91c923c645d486b85032b72461c092851880e70c24011406798de10cc06e40018c9a0004a2d4037a00e05e456982a501da0db2016c031027a04540588105005a042425a817b081a02d40c680bf0932019c0f78037033a04dc0b4815480cf019c08a80b1020a04f40168109006212d4206818d017e126475d80fe80cf0ccc03180378162041409e802d021200c425a817b017a07bcaa6818b0d4642f2016c115006200b405f86c5070e563a016c27b01fe126c259802d1e36523c837814107ce1002016c37b004606a40a04025806201fc0168067006e024c03980b1004a057ca2980da806f02c4012809300e6126c03f402d81b6024c03980b1004a01fc24d8037005a02ac259948f1e360f9c06795172a3e539a016c09300e602c40128103070e00b4abb40b182f609dc01840938046018c018809301b603c405581ef00fe04bc25a84731bf605bc06795990049024e0f78f0d09723e3c36b860b023a527485880bd0192043405880b5046e00d2019c4b3114618240d14023821a008c05d8133004600cc21780928177008c0448033012655d41e4810f0e4a34e408940338046042a014c045005d008e392819102fe052c13b803301e600a4a478023093606340c2402382fe00a4259865b032203dc30a814b04ee00cc07986c90046170405d87f7109618ac2f988a2817705fc0d281450309008e30a814b081e4db4022802322ba04e40f2803d099e0f043fb879f0f4a1f6442586df101e5a9c0fa8f6b0e3618aa014c19101ee18540bf814b04ee00cc07980f9038a18f40c7819301d2164c2cd8029017655d421383c907ce0fdc14b8441024e061431d82e0824f05f425a812710da4792074c17f029609dc0e280f9006603cc07484b5215613040f2802281d303e431e80f3030a06dc07441938322064c07c418f832203e40c781938b0a03a20c7c17f029609dc0c881c501f203dc30a803301e64db48308045096a117c0118171229a4734260814d0b7a063a0c8c4331bca2de4a1d8ca4829f0f243dd41458972063420640cd8c0e0332022c063021a023c0a7805d008a06bc0a28247065607bc0c983af083e24c207ac0f513050636be1806308b6515c0f7845d28b6520c0c680bd033a2d0c60a818a831b116c36b88aa8043003c22980208313056c51f81b281e302ac2c2810280472de407884330225004e0098022801b004c00640898026022209ec0130279061e0098906830b004c0c24181802634ea0bfc013030105ee009817a82eb004c64141538026054a0a8c01302a1052e009814a828f004c0a3416d80260f120a1c013028504a60098128824b004c0924121802604820b5c0131b61045e0098116821b004c086415980261b6a081c0130205035600980d48293004c618414180262e5209ac0131c6d04ce0098dde815b004c0564131802631aa08ac013178d026e009809a812f004c04b40938026024a03bc01300ed044e0098b7a821f004c6f3410b802637ca084c013166901b6009806c80d7004c03541078026303a082c013178503fe0098ba281c3004c63040dd802631ca060c0131c5902fe0098bce812b004c746409180263b0a046c0131c7d022e0098c6480c7004c08740598cd6002a028d78b0cd6007e6038ca906ed004e028801f0026091a00fc1e700a2018c00f8045067201642e593f52c42168c0b781972b790216475816c80a3022c0f38050807700ec158405187ca014400f808502c2529404581372f82178c0cf8c3f2ee606ec15a835106a61344294405180a2007c22b40518116007c0288091011604dcbc5906b0bc6067c2db82b5037619dc61f8eef011a2094413845f0f4e1d0400883c702ae5de2028c01f011604dc83585e30b6e025415a81bb00a2018413a82f7007a0f1c82687a905aa) (ReplayFast.packedGroup 5 0x9400d800d000e01d4038805b019618fc00b40078b0a0e1c21080e300a609dc003401b816e108402b4019800605d400a801b0032007403d80490c2a008421680b2804305d40688041001a09dc05c8531007d0076001801502ea10cc00dc0dd011a0dec0ae81a7012a061c13b8152803300540338054802f18542cd83930032119c3ee882d2d4e56b42e240038036000c5e48003002e011405480130102010c1bd8e3a80370274001c0170042000c00e80888007008400b801b008a00b41c3810d0b0a000c0198b7c8043006c0868031179612cc78d800d02f5006e00b8015008a006c01080271a1200a6011841b0285009e36481bd0aa60d1c01380a7009e5f7c42880230e4e18343cb8f49092e539c0694027868e154c36480812876008c01496af0692384a010c0910046106c062401b870e006c04b80890102010a00dc6c1070e161400e8553068e010c0c1808100f217dc2fa81010036029a00ec10d010e22bc2188ce119fa540c676401b8f76310c2cc85950b2e224200bc01516660054037813118be2f9ca1d8c6c802b008c08680030026003c0be8015000a05ac0b681cb00e612749ec834900c2005c07a82ea802b003c0868003008a0044148803320d6005400d8c3f00c20bdc13a83c72f5e1e7c9d28ff911c1006e009946f1392048a00ac10d008a004c006801b003a02f400a827d09e60f6c1f24015821a0114009800d000600cc61f8160801b00ccbed4003802a109c0068002802b065400180150096018c0f781690019000e01080030816012a001c427022e00840138291284604dc0148195000600d40638afb006e1e7c3e687a5079204dc0ca8003284642dc228932f2646174c07e8039088d00de0108291284604dc0148195000600d4063879f274a01340198ff924ea01742a78063274e42dc228803724ee49bc2ac925880bb031c019802905221e7c9d28ff924ea1704044403580664c6c935931d00be13c2013d423008a0f92010c13728460654026804500660f9402e8065081a02d40c6806b004e008416082b0804300d4019946f140604fc0ac837907420d949c9802100d1009e0268195026e0114a1183e500ca1034035805d0066009c3db946f1406018a035c05d00ca02d401986b10d5616cc15397272ad20f3c43f802702de114c1b882df05c601a2032c033023e048c0b18a3f0f6d01760198188806f0a9ca1080a30026195c01984eb04260ffa019c037021a001402e8033145d00ee1808022806f00dc031810d001e004c15582a900e60eac1d4807e806f00cc022942303f100ce01d803300c6043415582a9014a102c0ca804d2842005401b84eb03de))) (q (ReplayFast.packedGroup 4 0x541a4800907ca4e64bc594b922b6007cbbc800f0ffa43ca007c03d118219a4270867080170004005923e800b00048bb9255000a0a3c088400b800245dc0059215249e003607d8736800b0004929805924a900060008205000a003c01d400580c60004022800f002a008c1a481cb000a0034afe812d003900060038013000e0002006c033008a081408d400180460814006810d05e20bbc031839d07520eac1a4801500360aa4155800100fd007600e824500f900760228c4480370114102849d02ae1cf43c6880f00225dccbc58017003e0e241aa95ed2bfa026426a97751731003600a95fd008a081400640198b8204f200ac01b0032018c00e80eb002a03ba00ec433011100660148019000e323a00cc019028600740438119011203bc2c28387021a04a4a8180e300550076044800713e5006e0038c888033001c59d401780a25dca009c3dd021a55d4090400d887230aa003c0630007004c0018023021a003420d81508007000c00a817102ea0064003802d002e003400d814900ee0384083863f06fa04e4263822702ce09dc045401b870e0b8424f87f50e4241bca7380c104ee04d200bc14705c21fdc3f987f50fb21c8400b809b00da0354056861506265a9a00bc49f29ce0602003c0030866000c00a8171003216142168175008a) (q (ReplayFast.packedGroup 2 0x11c0a78082801310cc09e400596c6037c6448081008a00bc1a38d8280030004011808f00c600541a48009000e002c22f801107ca4e64bc5977907861e8c9f5845d2f16005c28780048017001c0118009001e0bc417e906b001a0064005400d800248dc928924122f2003490b400f8002001c011808f00c6) (ReplayFast.packedGroup 1 0x63000600140098000800b001c002800901de04f406b85530d9e00941a3842d015e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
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
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [27, 40] [30] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h70 h84 h86 h88 h94 h98 h100 h104 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,Z6448,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4550,Z7190,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1918,(R Z5085 u86 86),Z1918,Z1918⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z5604 u112 112),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z158,(R Z3984 u84 84),Z6608,Z158⟩,⟨Z1081,Z4760,(R Z7350 u94 94),Z1081⟩,⟨Z2326,(R (R (R Z5199 u38 38) u84 84) u86 86),Z2326,Z2326⟩,⟨(R Z3226 u94 94),(R (R Z5809 u38 38) u124 124),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z429,Z4170,Z6770,Z429⟩,⟨(R Z1335 u94 94),(R Z4877 u107 107),Z7627,(R Z1335 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z5305 u84 84) u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z5999,Z3394,Z3394⟩⟩,⟨⟨Z678,(R Z4336 u38 38),Z7056,Z678⟩,⟨Z1514,(R Z4980 u76 76),Z7850,Z1514⟩,⟨Z2762,(R (R Z5412 u86 86) u112 112),Z2762,Z2762⟩,⟨Z3589,Z6200,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3813,Z6492,(R u65 Z22 65)⟩,⟨Z922,(R Z4634 u112 112),Z7230,Z922⟩,⟨Z2003,(R Z5114 u26 26),Z2003,Z2003⟩,⟨(R u127 Z3062 127),(R Z5654 u38 38),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4038,Z6670,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1154 u24 24),(R Z4783 u84 84),Z7422,(R Z1154 u24 24)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z5226 u26 26) u38 38) u84 84),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),(R Z5834 u112 112),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4210 u84 84),(R Z6808 u98 98),(R (R Z484 u26 26) u42 42)⟩,⟨Z1377,(R (R Z4904 u76 76) u84 84),(R Z7658 u118 118),Z1377⟩,⟨(R u113 Z2576 113),(R (R (R Z5334 u26 26) u86 86) u107 107),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3452,Z6103,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R Z4404 u26 26),(R Z7097 u98 98),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R (R Z5008 u76 76) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2829,(R Z5480 u38 38),Z2829,Z2829⟩,⟨Z3633,Z6232,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R (R Z6527 u94 94) u118 118),(R u1 Z44 1)⟩,⟨Z969,(R Z4709 u112 112),(R (R Z7255 u98 98) u118 118),Z969⟩,⟨Z2096,(R Z5146 u124 124),Z2096,Z2096⟩,⟨(R u63 Z3136 63),(R Z5707 u124 124),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4072 u76 76),(R Z6711 u118 118),(R u70 Z295 70)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4815 u26 26),(R Z7447 u98 98),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5253 u84 84),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z5869 u112 112) u124 124),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4260 u26 26) u86 86),(R Z6836 u94 94),(R u79 Z555 79)⟩,⟨Z1411,(R (R Z4925 u76 76) u84 84),(R (R Z7703 u94 94) u118 118),Z1411⟩,⟨(R u113 Z2633 113),(R Z5355 u86 86),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z6132 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),Z4458,(R Z7124 u94 94),(R u79 Z744 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5047 u76 76) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u40 Z2871 40),(R (R Z5533 u26 26) u38 38),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3689,(R Z6287 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R (R Z6561 u98 98) u118 118),(R u65 Z115 65)⟩,⟨Z1026,(R Z4739 u76 76),(R Z7321 u94 94),Z1026⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5180 u107 107),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3184,(R Z5750 u124 124),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z343 79),(R Z4126 u86 86),Z6749,(R u79 Z343 79)⟩,⟨Z1273,Z4841,(R (R Z7578 u94 94) u98 98),Z1273⟩,⟨(R u49 Z2518 49),(R (R (R Z5281 u38 38) u84 84) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z5962,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z630 15),(R Z4302 u86 86),(R Z6881 u118 118),(R u15 Z630 15)⟩,⟨Z1471,(R (R Z4947 u76 76) u86 86),(R (R Z7746 u98 98) u118 118),Z1471⟩,⟨(R u100 Z2685 100),(R (R Z5387 u38 38) u86 86),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,Z6170,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z763 15),(R Z4506 u124 124),Z7162,(R u15 Z763 15)⟩,⟨(R u100 Z1854 100),(R Z5065 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2940 113),(R (R Z5564 u26 26) u124 124),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,(R Z6343 u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R Z6456 u98 98),(R u1 Z7 1)⟩,⟨Z877,(R (R Z4600 u38 38) u107 107),Z7194,Z877⟩,⟨Z1923,Z5091,Z1923,Z1923⟩,⟨(R u106 Z3008 106),(R (R Z5621 u38 38) u112 112),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z165 u36 36),Z3992,(R Z6623 u118 118),(R Z165 u36 36)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4765,(R Z7359 u98 98),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2339,(R (R (R Z5204 u84 84) u86 86) u112 112),Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R (R Z5813 u38 38) u112 112),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R Z6777 u118 118),(R u65 Z441 65)⟩,⟨(R Z1340 u94 94),Z4882,Z7631,(R Z1340 u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z5309 u84 84) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3408,Z6008,Z3408,Z3408⟩⟩,⟨⟨(R Z692 u6 6),(R Z4356 u112 112),(R Z7066 u118 118),(R Z692 u6 6)⟩,⟨(R Z1522 u26 26),(R (R Z4987 u76 76) u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2775,(R Z5416 u86 86),Z2775,Z2775⟩,⟨Z3595,Z6211,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R Z6500 u94 94),(R u65 Z26 65)⟩,⟨Z935,(R Z4642 u124 124),Z7237,Z935⟩,⟨(R Z2028 u104 104),Z5127,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3086,(R Z5661 u124 124),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z233 65),Z4046,Z6692,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),(R (R Z4790 u38 38) u86 86),Z7426,(R u88 Z1161 88)⟩,⟨(R u106 Z2380 106),(R (R (R Z5233 u26 26) u84 84) u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),(R (R Z5853 u107 107) u112 112),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4231 u84 84) u107 107),(R Z6819 u98 98),(R u106 Z495 106)⟩,⟨Z1388,(R Z4909 u76 76),(R Z7683 u118 118),Z1388⟩,⟨(R u49 Z2596 49),(R (R (R Z5338 u26 26) u86 86) u124 124),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,Z6110,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4414 u26 26) u124 124),Z7106,(R u15 Z731 15)⟩,⟨(R u88 Z1649 88),(R (R Z5021 u38 38) u76 76),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2841 127),(R (R Z5504 u112 112) u124 124),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3641,Z6248,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z6536 u98 98),(R u65 Z64 65)⟩,⟨Z978,(R (R Z4716 u112 112) u124 124),(R Z7270 u118 118),Z978⟩,⟨(R Z2108 u42 42),(R Z5160 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z5721 u38 38) u112 112),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4086 u38 38) u76 76),Z6733,(R (R u70 Z299 70) u86 86)⟩,⟨Z1247,(R Z4821 u26 26),(R Z7452 u98 98),Z1247⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5257 u84 84),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z5875,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z576,(R Z4270 u86 86),(R Z6844 u98 98),Z576⟩,⟨Z1421,(R (R (R Z4931 u76 76) u84 84) u107 107),(R (R Z7710 u94 94) u118 118),Z1421⟩,⟨Z2645,(R Z5362 u86 86),Z2645,Z2645⟩,⟨Z3506,Z6146,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),Z4472,(R Z7133 u98 98),(R u79 Z748 79)⟩,⟨Z1765,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1765,Z1765⟩,⟨(R u88 Z2903 88),(R Z5541 u26 26),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3694,Z6304,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R Z6566 u98 98),(R u65 Z126 65)⟩,⟨Z1038,(R Z4746 u76 76),(R Z7332 u94 94),Z1038⟩,⟨(R Z2210 u44 44),Z5186,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3194,(R Z5791 u38 38),Z3194,Z3194⟩⟩,⟨⟨Z353,(R Z4134 u26 26),(R Z6754 u98 98),Z353⟩,⟨Z1286,Z4848,(R (R Z7586 u94 94) u118 118),Z1286⟩,⟨(R u113 Z2525 113),(R (R Z5286 u84 84) u107 107),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z5970,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z4309 u86 86),Z7038,(R u79 Z645 79)⟩,⟨Z1493,(R (R Z4951 u76 76) u86 86),(R Z7758 u98 98),Z1493⟩,⟨(R u49 Z2706 49),(R Z5392 u86 86),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,Z6176,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z767 15),(R Z4518 u38 38),Z7171,(R u15 Z767 15)⟩,⟨Z1886,(R Z5070 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2953 113),(R (R Z5576 u26 26) u107 107),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3741,Z6404,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,Z6470,(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R (R Z4607 u38 38) u112 112),(R Z7216 u94 94),(R Z889 u26 26)⟩,⟨(R u40 Z1978 40),(R Z5104 u26 26),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3013 u124 124),Z5631,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z194,Z4006,Z6660,Z194⟩,⟨Z1129,(R (R Z4770 u26 26) u84 84),(R Z7375 u118 118),Z1129⟩,⟨Z2344,(R (R Z5213 u38 38) u84 84),Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z5823 u107 107),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4186,(R Z6782 u94 94),(R u65 Z450 65)⟩,⟨Z1363,(R Z4894 u112 112),(R Z7639 u94 94),Z1363⟩,⟨(R u49 Z2546 49),(R Z5315 u86 86),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z6020,Z3418,Z3418⟩⟩,⟨⟨(R Z696 u6 6),Z4366,(R Z7071 u94 94),(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4993 u38 38) u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2779 u38 38),(R (R Z5425 u26 26) u107 107),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3614,Z6220,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R Z6512 u94 94),(R u65 Z30 65)⟩,⟨Z943,(R (R Z4678 u107 107) u112 112),(R Z7242 u94 94),Z943⟩,⟨(R u40 Z2040 40),Z5135,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3095 u44 44),Z5684,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4054 u76 76) u84 84),Z6700,(R u70 Z275 70)⟩,⟨Z1181,(R (R Z4795 u86 86) u112 112),(R Z7432 u118 118),Z1181⟩,⟨Z2384,(R (R Z5238 u38 38) u84 84),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R (R Z5859 u107 107) u112 112),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4240 u84 84) u112 112),Z6826,(R u106 Z505 106)⟩,⟨Z1393,(R Z4916 u76 76),(R Z7687 u118 118),Z1393⟩,⟨(R u49 Z2608 49),(R Z5344 u86 86),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3464,Z6122,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z735 15),Z4422,Z7114,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5026 u38 38) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),(R Z5509 u26 26),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3647,(R Z6256 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z6546 u98 98),Z88⟩,⟨Z985,Z4726,(R Z7288 u118 118),Z985⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5164 u38 38),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3163 127),(R Z5728 u112 112),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4106 u76 76) u112 112),(R Z6738 u98 98),(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),(R Z4825 u26 26),Z7483,(R Z1259 u26 26)⟩,⟨(R u49 Z2509 49),(R Z5263 u84 84),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z5906,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4282 u86 86),(R Z6854 u118 118),(R Z588 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z7722 u94 94),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2662,(R (R Z5369 u86 86) u112 112),Z2662,Z2662⟩,⟨Z3514,Z6158,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z753 79),Z4484,Z7141,(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R (R Z5056 u76 76) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2917 49),(R (R (R Z5555 u26 26) u38 38) u112 112),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3703,(R Z6312 u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,Z6579,(R u65 Z130 65)⟩,⟨Z1063,(R Z4750 u76 76),Z7339,Z1063⟩,⟨Z2295,(R Z5190 u124 124),Z2295,Z2295⟩,⟨Z3198,(R Z5795 u38 38),Z3198,Z3198⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4142,Z6760,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1318,Z4858,(R Z7593 u98 98),Z1318⟩,⟨(R u113 Z2529 113),(R (R Z5290 u84 84) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z5984,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R Z4314 u26 26),(R Z7043 u98 98),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),(R (R Z4968 u26 26) u76 76),(R (R Z7766 u98 98) u118 118),(R Z1497 u94 94)⟩,⟨(R u49 Z2719 49),(R Z5396 u86 86),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,Z6188,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z792 79),(R Z4532 u107 107),(R Z7177 u94 94),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R (R Z5074 u26 26) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,(R Z5580 u26 26),Z2961,Z2961⟩,⟨Z3756,Z6416,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z6484,(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4617 u38 38),Z7226,(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z1984 40),(R Z5110 u26 26),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3030 63),(R (R Z5648 u112 112) u124 124),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4026 u107 107),(R Z6666 u118 118),(R u1 Z212 1)⟩,⟨Z1148,(R Z4779 u84 84),(R Z7397 u118 118),Z1148⟩,⟨Z2351,(R (R Z5220 u84 84) u124 124),Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z5829,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z460,(R Z4196 u84 84),Z6790,Z460⟩,⟨Z1370,(R Z4900 u112 112),(R Z7648 u98 98),Z1370⟩,⟨(R u49 Z2550 49),(R Z5326 u86 86),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z6026,Z3434,Z3434⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4386 u26 26) u38 38),Z7079,(R u70 Z708 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5001 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),Z5463,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3618,(R Z6227 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z6522 u94 94),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4696 u112 112),(R Z7247 u94 94),(R Z964 u84 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5140,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3125 63),Z5701,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u70 Z286 70),(R Z4062 u76 76),Z6706,(R u70 Z286 70)⟩,⟨(R u88 Z1228 88),(R Z4799 u26 26),(R Z7440 u94 94),(R u88 Z1228 88)⟩,⟨Z2394,(R (R Z5245 u84 84) u124 124),Z2394,Z2394⟩,⟨(R u127 Z3261 127),(R (R Z5864 u112 112) u124 124),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4250 u84 84),(R Z6830 u94 94),(R u15 Z519 15)⟩,⟨Z1401,(R Z4920 u76 76),(R (R Z7694 u94 94) u98 98),Z1401⟩,⟨(R u113 Z2622 113),(R (R Z5350 u86 86) u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z6126 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z739 15),(R Z4448 u107 107),(R (R Z7118 u94 94) u98 98),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2860,(R (R Z5523 u26 26) u38 38),Z2860,Z2860⟩,⟨Z3663,Z6280,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R Z6556 u98 98),(R u1 Z100 1)⟩,⟨(R Z992 u24 24),(R (R Z4734 u76 76) u84 84),Z7295,(R Z992 u24 24)⟩,⟨(R u106 Z2169 106),Z5169,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3175,Z5746,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),(R Z4118 u76 76),Z6745,(R u79 Z334 79)⟩,⟨Z1264,(R Z4836 u124 124),(R Z7488 u118 118),Z1264⟩,⟨(R u49 Z2514 49),(R Z5267 u84 84),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),Z5942,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z618,(R Z4294 u86 86),Z6873,Z618⟩,⟨Z1455,(R (R Z4940 u76 76) u86 86),(R Z7731 u94 94),Z1455⟩,⟨(R Z2671 u36 36),(R (R Z5382 u38 38) u86 86),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3524,(R Z6164 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z759 15),Z4496,(R Z7150 u118 118),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R Z5060 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2927 49),(R (R Z5560 u26 26) u107 107),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3719,Z6334,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z149,(R Z3976 u76 76),Z6592,Z149⟩,⟨(R Z1071 u86 86),(R Z4754 u26 26),(R (R Z7343 u94 94) u98 98),(R Z1071 u86 86)⟩,⟨Z2314,(R (R (R Z5194 u26 26) u84 84) u86 86),Z2314,Z2314⟩,⟨Z3203,(R (R (R Z5805 u38 38) u107 107) u124 124),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z411 1),(R Z4156 u38 38),Z6764,(R u1 Z411 1)⟩,⟨Z1328,(R (R Z4872 u38 38) u112 112),Z7604,Z1328⟩,⟨(R u113 Z2533 113),(R (R Z5300 u84 84) u107 107),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3365,(R Z5988 u94 94),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z660 79),Z4324,(R Z7051 u118 118),(R u79 Z660 79)⟩,⟨Z1504,(R (R (R Z4975 u26 26) u76 76) u112 112),Z7816,Z1504⟩,⟨(R u113 Z2744 113),(R (R Z5408 u86 86) u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R Z6194 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4540 u112 112),Z7184,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1905,(R Z5080 u86 86),Z1905,Z1905⟩,⟨(R Z2987 u26 26),(R (R Z5584 u26 26) u124 124),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3761,Z6440,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R Z6450 u94 94),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4552,(R Z7191 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,(R (R Z5086 u86 86) u124 124),Z1919,Z1919⟩,⟨(R u106 Z2997 106),(R Z5606 u124 124),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z162,(R Z3986 u86 86),Z6616,Z162⟩,⟨Z1083,(R Z4762 u107 107),(R (R Z7351 u94 94) u118 118),Z1083⟩,⟨Z2329,(R (R Z5200 u84 84) u86 86),Z2329,Z2329⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z5810 u38 38),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,Z6771,(R u65 Z434 65)⟩,⟨(R Z1336 u94 94),(R Z4879 u112 112),(R Z7628 u118 118),(R Z1336 u94 94)⟩,⟨(R u113 Z2538 113),(R Z5306 u84 84),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z6000,Z3395,Z3395⟩⟩,⟨⟨Z683,Z4350,(R Z7057 u94 94),Z683⟩,⟨Z1515,(R (R Z4982 u38 38) u76 76),(R Z7851 u118 118),Z1515⟩,⟨Z2766,(R (R (R Z5413 u86 86) u112 112) u124 124),Z2766,Z2766⟩,⟨Z3591,Z6203,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3814,(R (R Z6494 u94 94) u98 98),(R u65 Z23 65)⟩,⟨Z925,(R Z4636 u112 112),Z7234,Z925⟩,⟨(R Z2024 u104 104),Z5116,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3068 u107 107) u124 124),Z5655,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4040,Z6671,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 Z1156 88),(R (R Z4785 u26 26) u86 86),(R Z7423 u94 94),(R u88 Z1156 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5227 u26 26) u84 84),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R Z5835 u124 124),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4212 u84 84),(R Z6816 u118 118),(R (R Z485 u26 26) u42 42)⟩,⟨Z1381,(R (R Z4905 u76 76) u86 86),Z7675,Z1381⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z5335 u26 26) u86 86),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3454,Z6104,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4406 u26 26) u112 112),Z7103,(R u15 Z727 15)⟩,⟨Z1629,(R Z5009 u76 76),Z1629,Z1629⟩,⟨(R u127 Z2834 127),(R Z5486 u124 124),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,Z6236,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R (R Z6528 u94 94) u118 118),(R u1 Z45 1)⟩,⟨Z972,(R Z4710 u112 112),(R Z7256 u98 98),Z972⟩,⟨(R Z2104 u42 42),Z5147,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3139 63),(R Z5717 u38 38),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4074 u76 76),(R Z6712 u118 118),(R (R u70 Z296 70) u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4817 u26 26) u38 38),(R Z7449 u98 98),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5254 u84 84) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z5870 u112 112),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4262 u86 86),(R (R Z6837 u94 94) u118 118),(R (R Z562 u76 76) u107 107)⟩,⟨Z1412,(R (R Z4926 u76 76) u84 84),(R Z7704 u94 94),Z1412⟩,⟨(R u113 Z2634 113),(R (R Z5359 u86 86) u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z6135,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),Z4466,(R Z7125 u94 94),(R u79 Z745 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5048 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u40 Z2873 40),(R Z5534 u26 26),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3690,(R Z6288 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R (R Z6562 u98 98) u118 118),(R u65 Z116 65)⟩,⟨Z1031,(R Z4740 u76 76),(R Z7322 u98 98),Z1031⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5182 u107 107),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3186,Z5751,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z344 79),(R Z4128 u86 86),Z6751,(R u79 Z344 79)⟩,⟨Z1282,Z4844,(R Z7582 u94 94),Z1282⟩,⟨(R u49 Z2519 49),(R (R Z5282 u38 38) u84 84),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3322,Z5963,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z632 15),(R Z4304 u86 86),Z6882,(R u15 Z632 15)⟩,⟨Z1490,(R (R (R Z4948 u76 76) u86 86) u112 112),(R Z7747 u98 98),Z1490⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R (R Z5388 u38 38) u86 86) u124 124),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3538,Z6172,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z764 15),(R Z4508 u124 124),Z7167,(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5067 u84 84) u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2943 113),(R Z5565 u26 26),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3735,(R Z6344 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3787,Z6460,(R u1 Z8 1)⟩,⟨(R Z886 u26 26),(R Z4604 u38 38),Z7198,(R Z886 u26 26)⟩,⟨(R u70 Z1959 70),Z5094,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z3009,(R (R Z5623 u38 38) u124 124),Z3009,Z3009⟩⟩,⟨⟨(R Z166 u36 36),(R Z3994 u26 26),(R Z6624 u118 118),(R Z166 u36 36)⟩,⟨(R Z1098 u24 24),(R Z4766 u124 124),(R (R Z7360 u98 98) u118 118),(R Z1098 u24 24)⟩,⟨Z2341,(R (R Z5205 u84 84) u86 86),Z2341,Z2341⟩,⟨(R u63 Z3233 63),(R (R Z5814 u38 38) u124 124),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4180,Z6778,(R u65 Z446 65)⟩,⟨Z1341,(R (R Z4890 u107 107) u112 112),(R Z7632 u118 118),Z1341⟩,⟨(R u49 Z2543 49),(R (R Z5310 u84 84) u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,Z6015,Z3412,Z3412⟩⟩,⟨⟨(R Z693 u6 6),Z4358,Z7067,(R Z693 u6 6)⟩,⟨Z1553,(R (R Z4989 u76 76) u124 124),Z1553,Z1553⟩,⟨(R Z2776 u38 38),(R (R Z5417 u86 86) u124 124),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3596,Z6212,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z6504 u94 94),(R u65 Z27 65)⟩,⟨Z938,Z4646,(R (R Z7238 u94 94) u98 98),Z938⟩,⟨Z2029,(R Z5129 u38 38),Z2029,Z2029⟩,⟨(R Z3092 u44 44),Z5662,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),Z4048,(R Z6693 u118 118),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),(R Z4791 u86 86),Z7428,(R u88 Z1162 88)⟩,⟨(R u106 Z2381 106),(R (R Z5234 u26 26) u84 84),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),(R Z5854 u107 107),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z502,(R Z4234 u84 84),Z6820,Z502⟩,⟨Z1389,(R Z4910 u76 76),Z7684,Z1389⟩,⟨(R u49 Z2597 49),(R (R Z5339 u26 26) u86 86),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z6112,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4416 u26 26) u124 124),(R Z7107 u94 94),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),(R (R (R Z5023 u38 38) u76 76) u107 107),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2846 127),(R Z5505 u112 112),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,(R Z6250 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R Z6537 u98 98),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,(R Z4718 u112 112),Z7271,Z979⟩,⟨(R u106 Z2115 106),(R (R Z5161 u38 38) u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3153 127),(R Z5722 u38 38),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,(R (R Z4088 u38 38) u76 76),Z6735,Z300⟩,⟨Z1248,(R (R Z4822 u26 26) u112 112),(R Z7459 u118 118),Z1248⟩,⟨(R u40 Z2468 40),(R (R Z5259 u38 38) u84 84),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3270 63),Z5886,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z577,(R Z4272 u86 86),(R Z6845 u98 98),Z577⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z4932 u76 76) u84 84),(R Z7711 u94 94),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2647,(R (R Z5364 u38 38) u86 86),Z2647,Z2647⟩,⟨Z3508,Z6148,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z749 79),(R Z4478 u38 38),(R Z7134 u98 98),(R u79 Z749 79)⟩,⟨Z1782,(R (R Z5053 u76 76) u112 112),Z1782,Z1782⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z5551 u26 26) u38 38),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3696,(R Z6306 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z6567 u98 98),(R u65 Z127 65)⟩,⟨Z1046,(R (R Z4747 u76 76) u112 112),(R Z7333 u98 98),Z1046⟩,⟨(R Z2211 u44 44),(R Z5187 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3195,(R (R Z5792 u38 38) u112 112),Z3195,Z3195⟩⟩,⟨⟨(R u40 Z360 40),(R Z4136 u26 26),Z6755,(R u40 Z360 40)⟩,⟨Z1287,(R Z4850 u38 38),(R Z7587 u94 94),Z1287⟩,⟨(R u113 Z2526 113),(R Z5287 u84 84),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,Z5972,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z4310 u86 86),Z7040,(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R (R Z4957 u38 38) u76 76),(R Z7763 u98 98),(R Z1494 u94 94)⟩,⟨(R u49 Z2707 49),(R (R Z5393 u86 86) u112 112),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z6182,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z768 15),(R Z4520 u38 38),(R Z7172 u118 118),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R (R Z5071 u84 84) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z5577 u26 26) u112 112),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3745,(R Z6408 u94 94),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3794,Z6472,(R u1 Z14 1)⟩,⟨Z910,(R (R Z4608 u38 38) u112 112),Z7221,Z910⟩,⟨(R u40 Z1980 40),(R (R Z5106 u26 26) u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3018,(R (R Z5639 u107 107) u112 112),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z206 1),Z4008,Z6662,(R u1 Z206 1)⟩,⟨Z1141,(R Z4773 u84 84),Z7392,Z1141⟩,⟨Z2345,(R Z5214 u84 84),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R (R Z5824 u107 107) u112 112),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R Z6783 u98 98),(R u65 Z452 65)⟩,⟨Z1364,Z4897,(R Z7640 u94 94),Z1364⟩,⟨(R u49 Z2547 49),(R Z5316 u86 86),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z6022 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z697 u6 6),Z4368,(R Z7072 u98 98),(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4998 u76 76) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2806,(R (R Z5429 u26 26) u124 124),Z2806,Z2806⟩,⟨Z3615,Z6222,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R Z6519 u94 94),(R u65 Z32 65)⟩,⟨Z960,(R (R Z4680 u107 107) u112 112),(R Z7244 u94 94),Z960⟩,⟨(R u40 Z2050 40),(R Z5136 u124 124),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3096 u44 44),(R Z5685 u124 124),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4056 u76 76) u84 84),(R Z6702 u118 118),(R u70 Z277 70)⟩,⟨(R u88 Z1216 88),(R Z4796 u86 86),(R (R Z7434 u94 94) u98 98),(R u88 Z1216 88)⟩,⟨(R u106 Z2391 106),(R (R Z5241 u84 84) u107 107),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3258 127),(R (R Z5860 u107 107) u124 124),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4242 u84 84),(R Z6827 u118 118),(R Z506 u76 76)⟩,⟨Z1394,(R (R Z4917 u76 76) u112 112),(R (R Z7688 u94 94) u98 98),Z1394⟩,⟨(R u49 Z2610 49),(R (R Z5346 u86 86) u107 107),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z6123,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z736 15),Z4426,Z7115,(R u15 Z736 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5027 u38 38) u76 76) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2852 127),(R Z5510 u26 26),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3649,Z6260,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R Z6547 u98 98),(R u1 Z89 1)⟩,⟨Z986,Z4728,(R Z7290 u118 118),Z986⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5166 u107 107),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3164 127),(R Z5730 u124 124),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4108 u76 76) u112 112),Z6740,(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),Z4827,(R Z7484 u118 118),(R Z1260 u26 26)⟩,⟨(R u49 Z2510 49),(R (R Z5264 u84 84) u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R Z5914 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4284 u86 86),(R Z6861 u118 118),(R Z589 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z4936 u76 76) u84 84),(R Z7727 u94 94),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2665,(R Z5370 u86 86),Z2665,Z2665⟩,⟨Z3515,Z6160,Z3515,Z3515⟩⟩,⟨⟨(R u79 Z755 79),(R Z4490 u107 107),(R Z7143 u118 118),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R (R Z5057 u84 84) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z5556 u26 26) u38 38),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3704,Z6316,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z6580,Z139⟩,⟨Z1064,(R Z4751 u84 84),Z7340,Z1064⟩,⟨Z2300,Z5191,Z2300,Z2300⟩,⟨Z3199,(R (R Z5802 u38 38) u107 107),Z3199,Z3199⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4144,Z6761,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1322,(R Z4868 u38 38),(R Z7594 u98 98),Z1322⟩,⟨(R u113 Z2530 113),(R Z5291 u84 84),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z5985 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),Z4318,Z7045,(R u79 Z657 79)⟩,⟨Z1499,(R (R (R Z4970 u26 26) u38 38) u76 76),(R Z7767 u98 98),Z1499⟩,⟨(R u113 Z2738 113),(R (R (R Z5404 u86 86) u107 107) u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R Z6189 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4534,(R Z7178 u98 98),(R (R Z810 u76 76) u112 112)⟩,⟨Z1899,(R Z5076 u86 86),Z1899,Z1899⟩,⟨Z2965,(R (R Z5581 u26 26) u112 112),Z2965,Z2965⟩,⟨Z3758,Z6428,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z6486 u118 118),(R u65 Z19 65)⟩,⟨(R Z914 u84 84),(R Z4620 u38 38),(R Z7227 u94 94),(R Z914 u84 84)⟩,⟨Z1989,(R (R Z5111 u26 26) u112 112),Z1989,Z1989⟩,⟨(R u63 Z3035 63),(R Z5649 u112 112),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4033 u112 112),(R Z6667 u118 118),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R (R Z4780 u84 84) u112 112),Z7411,(R Z1150 u24 24)⟩,⟨Z2352,(R (R Z5222 u26 26) u84 84),Z2352,Z2352⟩,⟨(R u63 Z3244 63),(R Z5830 u124 124),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z470,(R (R Z4198 u26 26) u84 84),(R Z6791 u118 118),Z470⟩,⟨Z1371,(R Z4901 u124 124),(R Z7649 u98 98),Z1371⟩,⟨(R u49 Z2551 49),(R (R Z5329 u26 26) u86 86),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,Z6027,Z3436,Z3436⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4388 u26 26) u38 38),(R Z7080 u118 118),(R u70 Z712 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5003 u38 38) u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),(R Z5473 u38 38),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3619,(R Z6228 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R Z6524 u94 94),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z4698,(R Z7248 u98 98),(R Z965 u84 84)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5143,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u63 Z3126 63),(R (R Z5703 u112 112) u124 124),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4064 u76 76),Z6707,(R u70 Z288 70)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4804 u38 38),(R Z7441 u94 94),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2398 u112 112),(R Z5246 u84 84),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3262 127),(R Z5866 u124 124),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4254 u86 86),(R Z6831 u94 94),(R u15 Z530 15)⟩,⟨Z1402,(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R (R Z7695 u94 94) u98 98) u118 118),Z1402⟩,⟨(R u113 Z2623 113),(R Z5351 u86 86),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z6127 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),Z4450,(R Z7119 u94 94),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5034 u76 76) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u40 Z2862 40),(R (R Z5528 u26 26) u112 112),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3665,Z6283,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R Z6558 u98 98),(R u1 Z101 1)⟩,⟨(R Z995 u24 24),(R (R Z4735 u76 76) u86 86),(R Z7296 u94 94),(R Z995 u24 24)⟩,⟨(R u106 Z2172 106),Z5171,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3177,(R Z5747 u112 112),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),(R Z4120 u76 76),(R Z6746 u118 118),(R u79 Z335 79)⟩,⟨Z1265,Z4837,(R Z7567 u94 94),Z1265⟩,⟨(R u49 Z2515 49),(R (R Z5277 u38 38) u84 84),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z5958,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4296 u86 86),Z6878,(R u15 Z620 15)⟩,⟨Z1456,(R (R Z4941 u76 76) u86 86),(R (R Z7732 u94 94) u118 118),Z1456⟩,⟨(R Z2672 u36 36),(R (R (R Z5384 u38 38) u86 86) u107 107),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3527,Z6166,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z760 15),(R Z4498 u112 112),Z7151,(R u15 Z760 15)⟩,⟨(R Z1817 u107 107),(R Z5061 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u49 Z2929 49),(R Z5561 u26 26),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3721,Z6336,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z152,Z3978,(R Z6596 u118 118),Z152⟩,⟨(R Z1072 u86 86),Z4756,(R Z7344 u94 94),(R Z1072 u86 86)⟩,⟨Z2316,(R (R Z5195 u84 84) u86 86),Z2316,Z2316⟩,⟨Z3215,(R (R Z5806 u38 38) u107 107),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z414 1),Z4158,Z6767,(R u1 Z414 1)⟩,⟨Z1329,(R Z4873 u38 38),Z7611,Z1329⟩,⟨(R u113 Z2534 113),(R (R Z5302 u84 84) u107 107),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3366,(R Z5990 u98 98),Z3366,Z3366⟩⟩,⟨⟨Z669,Z4326,Z7052,Z669⟩,⟨Z1508,(R (R Z4976 u26 26) u76 76),(R Z7817 u118 118),Z1508⟩,⟨(R u113 Z2745 113),(R Z5409 u86 86),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3577,(R Z6195 u98 98),Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4542,Z7185,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,(R (R Z5082 u86 86) u107 107),Z1906,Z1906⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z5586 u26 26) u124 124),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3762,(R Z6443 u118 118),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z6452 u94 94),(R u1 Z5 1)⟩,⟨Z864,(R Z4590 u38 38),(R Z7192 u98 98),Z864⟩,⟨Z1920,(R Z5087 u86 86),Z1920,Z1920⟩,⟨Z2998,Z5607,Z2998,Z2998⟩⟩,⟨⟨(R Z163 u36 36),(R Z3988 u86 86),Z6619,(R Z163 u36 36)⟩,⟨Z1085,Z4763,(R Z7352 u94 94),Z1085⟩,⟨Z2330,(R (R (R Z5202 u84 84) u86 86) u107 107),Z2330,Z2330⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z5811 u38 38) u112 112),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4174 u112 112),Z6775,(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),Z4880,Z7629,(R Z1337 u94 94)⟩,⟨(R u113 Z2540 113),(R (R Z5307 u84 84) u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z6006,Z3397,Z3397⟩⟩,⟨⟨Z684,Z4352,(R Z7058 u98 98),Z684⟩,⟨Z1516,(R Z4983 u76 76),(R Z7852 u118 118),Z1516⟩,⟨Z2768,(R (R Z5414 u86 86) u112 112),Z2768,Z2768⟩,⟨Z3593,Z6204,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3816,(R (R Z6495 u94 94) u98 98),(R u65 Z24 65)⟩,⟨Z926,Z4637,Z7235,Z926⟩,⟨(R Z2025 u104 104),(R Z5121 u107 107),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3073,(R Z5659 u112 112),Z3073,Z3073⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4042 u124 124),Z6672,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u88 Z1158 88),(R Z4787 u86 86),(R Z7424 u98 98),(R u88 Z1158 88)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z5231 u26 26) u84 84) u112 112),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),Z5836,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z491,(R (R Z4218 u38 38) u84 84),Z6817,Z491⟩,⟨Z1382,(R (R Z4907 u26 26) u76 76),(R Z7676 u118 118),Z1382⟩,⟨Z2594,(R (R (R Z5336 u26 26) u86 86) u112 112),Z2594,Z2594⟩,⟨Z3455,Z6107,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4408 u26 26) u112 112),Z7104,(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R (R Z5010 u76 76) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2837 127),Z5487,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3637,Z6244,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3849,(R Z6530 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,(R Z4712 u112 112),(R Z7263 u118 118),Z973⟩,⟨(R Z2105 u42 42),(R Z5157 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z5719 u38 38) u107 107),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4076 u76 76),Z6731,(R (R u70 Z297 70) u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4818 u26 26),(R Z7450 u98 98),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z5871 u112 112) u124 124),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z567,(R Z4266 u86 86),(R Z6838 u94 94),Z567⟩,⟨Z1413,(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z7708 u94 94),Z1413⟩,⟨(R u113 Z2635 113),(R Z5360 u86 86),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3503,Z6136,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z746 79),Z4468,(R (R Z7126 u94 94) u118 118),(R u79 Z746 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5050 u76 76),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2881 u24 24),(R (R Z5538 u26 26) u112 112),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3691,Z6291,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R (R Z6563 u98 98) u118 118),(R u65 Z117 65)⟩,⟨Z1032,(R (R Z4742 u38 38) u76 76),(R Z7330 u118 118),Z1032⟩,⟨Z2203,Z5184,Z2203,Z2203⟩,⟨Z3188,(R Z5752 u124 124),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z346 79),Z4130,Z6752,(R u79 Z346 79)⟩,⟨Z1283,(R Z4845 u112 112),(R Z7584 u94 94),Z1283⟩,⟨(R u49 Z2520 49),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3323,Z5964,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4306 u86 86) u124 124),(R Z6883 u118 118),(R u15 Z633 15)⟩,⟨Z1491,(R (R Z4949 u76 76) u86 86),(R Z7756 u98 98),Z1491⟩,⟨Z2700,(R (R Z5389 u38 38) u86 86),Z2700,Z2700⟩,⟨Z3539,Z6173,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z765 15),Z4510,(R Z7168 u118 118),(R u15 Z765 15)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R Z5068 u84 84),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z5573 u26 26) u107 107) u112 112),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3737,Z6348,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3791,Z6464,(R u1 Z9 1)⟩,⟨Z887,(R (R Z4605 u38 38) u112 112),Z7199,Z887⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5098 u112 112),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u106 Z3010 106),(R Z5626 u107 107),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z167 u36 36),Z3998,Z6627,(R Z167 u36 36)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4767,(R Z7361 u98 98),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2342,(R (R (R Z5206 u84 84) u86 86) u124 124),Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R Z5815 u38 38),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4182 u124 124),Z6780,(R u65 Z447 65)⟩,⟨Z1343,(R Z4891 u107 107),(R (R Z7633 u94 94) u98 98),Z1343⟩,⟨(R u49 Z2544 49),(R Z5311 u84 84),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,Z6016,Z3413,Z3413⟩⟩,⟨⟨Z694,(R Z4362 u124 124),Z7069,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4990 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2777 u38 38),(R Z5419 u26 26),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3602,Z6218,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R Z6510 u94 94),(R u65 Z28 65)⟩,⟨Z940,Z4648,(R Z7239 u94 94),Z940⟩,⟨(R u40 Z2038 40),Z5130,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3093,(R Z5677 u38 38),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z238 65),(R Z4050 u76 76),(R Z6695 u118 118),(R u65 Z238 65)⟩,⟨Z1168,(R (R Z4793 u86 86) u107 107),Z7430,Z1168⟩,⟨Z2382,(R Z5235 u84 84),Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R (R Z5857 u107 107) u112 112),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4236 u84 84),Z6821,(R u106 Z503 106)⟩,⟨Z1390,(R (R Z4912 u38 38) u76 76),(R Z7685 u118 118),Z1390⟩,⟨(R u49 Z2598 49),(R Z5340 u86 86),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z6119,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z733 15),(R Z4418 u26 26),(R Z7108 u98 98),(R u15 Z733 15)⟩,⟨(R Z1655 u94 94),(R (R Z5024 u38 38) u76 76),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2847 127),(R Z5506 u124 124),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,(R Z6252 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R Z6539 u98 98),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,(R Z4720 u112 112),(R Z7281 u118 118),Z980⟩,⟨(R u106 Z2116 106),(R Z5162 u38 38),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3154 127),(R (R Z5723 u38 38) u124 124),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4090 u76 76),Z6736,(R u15 Z308 15)⟩,⟨(R Z1256 u26 26),(R Z4823 u26 26),(R Z7466 u118 118),(R Z1256 u26 26)⟩,⟨(R u40 Z2469 40),(R Z5260 u84 84),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3271 63),Z5887,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,(R (R Z4278 u38 38) u86 86),(R (R Z6846 u98 98) u118 118),Z579⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R (R Z4933 u76 76) u84 84) u112 112),(R Z7719 u94 94),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2652,(R Z5365 u86 86),Z2652,Z2652⟩,⟨Z3510,Z6153,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z750 79),(R Z4480 u38 38),(R (R Z7135 u98 98) u118 118),(R u79 Z750 79)⟩,⟨Z1785,(R (R Z5054 u76 76) u124 124),Z1785,Z1785⟩,⟨Z2912,(R (R (R Z5553 u26 26) u38 38) u107 107),Z2912,Z2912⟩,⟨Z3697,(R Z6308 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R Z6568 u98 98),(R u65 Z128 65)⟩,⟨Z1048,(R Z4748 u76 76),Z7335,Z1048⟩,⟨(R Z2212 u44 44),(R (R Z5188 u112 112) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3196,(R Z5793 u38 38),Z3196,Z3196⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4138,Z6756,(R (R Z374 u6 6) u24 24)⟩,⟨Z1316,(R Z4855 u112 112),(R Z7589 u98 98),Z1316⟩,⟨(R u113 Z2527 113),(R (R Z5288 u84 84) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z5980,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R Z4311 u86 86),Z7041,(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),(R (R Z4962 u76 76) u112 112),(R (R Z7764 u98 98) u118 118),(R Z1495 u94 94)⟩,⟨(R u49 Z2712 49),(R Z5394 u86 86),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3553,Z6184,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z786 79),Z4522,Z7173,(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R Z5072 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),(R Z5578 u26 26),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3746,(R Z6410 u98 98),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,Z6480,(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4610 u38 38),Z7224,(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 Z1981 40),(R Z5107 u26 26),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3024 63),(R Z5640 u107 107),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4018,Z6663,(R u1 Z207 1)⟩,⟨Z1142,(R (R Z4775 u38 38) u84 84),(R Z7395 u118 118),Z1142⟩,⟨Z2347,(R (R Z5218 u84 84) u112 112),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z5827 u107 107),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z455,(R (R Z4190 u84 84) u86 86),Z6784,Z455⟩,⟨Z1366,(R Z4898 u112 112),(R (R Z7641 u94 94) u118 118),Z1366⟩,⟨(R u49 Z2548 49),(R (R Z5318 u38 38) u86 86),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z6023 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u70 Z702 70),(R Z4374 u26 26),Z7074,(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4999 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2808 63),Z5442,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3616,Z6224,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z6520 u94 94),(R u65 Z34 65)⟩,⟨Z961,(R Z4692 u107 107),(R Z7245 u94 94),Z961⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5137,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R Z3097 u44 44),Z5686,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4058 u76 76) u86 86),(R Z6703 u118 118),(R u70 Z282 70)⟩,⟨(R u88 Z1217 88),(R (R Z4797 u86 86) u124 124),(R Z7435 u94 94),(R u88 Z1217 88)⟩,⟨(R u106 Z2392 106),(R (R Z5243 u84 84) u112 112),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3259 127),(R Z5861 u107 107),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R (R Z4246 u84 84) u124 124),Z6828,Z512⟩,⟨Z1399,(R Z4918 u76 76),(R (R Z7689 u94 94) u98 98),Z1399⟩,⟨Z2619,(R (R Z5348 u86 86) u112 112),Z2619,Z2619⟩,⟨Z3467,Z6124,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),Z4438,(R Z7116 u118 118),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5028 u38 38) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2855,(R (R Z5517 u26 26) u112 112),Z2855,Z2855⟩,⟨Z3651,Z6264,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z6548 u98 98),(R u1 Z91 1)⟩,⟨Z990,(R Z4732 u124 124),Z7291,Z990⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5167,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3165 127),Z5731,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u76 76),Z6742,(R u15 Z320 15)⟩,⟨Z1261,(R Z4832 u107 107),Z7485,Z1261⟩,⟨(R u49 Z2511 49),(R Z5265 u84 84),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z5915 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4290 u86 86) u107 107),Z6862,(R Z590 u44 44)⟩,⟨Z1447,(R (R (R Z4938 u26 26) u76 76) u86 86),(R (R Z7728 u94 94) u118 118),Z1447⟩,⟨(R Z2668 u36 36),(R (R Z5371 u86 86) u124 124),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,(R Z6162 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R Z4492 u107 107),Z7148,(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5058 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2921 49),(R (R (R Z5557 u26 26) u38 38) u124 124),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3716,Z6319,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,Z3915,Z6587,Z141⟩,⟨Z1069,(R Z4752 u86 86),(R Z7341 u118 118),Z1069⟩,⟨Z2301,(R Z5192 u124 124),Z2301,Z2301⟩,⟨Z3200,(R (R (R Z5803 u38 38) u107 107) u112 112),Z3200,Z3200⟩⟩,⟨⟨Z406,Z4146,(R Z6762 u118 118),Z406⟩,⟨Z1323,(R (R Z4870 u38 38) u107 107),(R (R Z7595 u98 98) u118 118),Z1323⟩,⟨(R u113 Z2531 113),(R (R Z5298 u84 84) u107 107),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z5986 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),Z4320,Z7049,(R u79 Z658 79)⟩,⟨Z1502,(R (R Z4971 u26 26) u76 76),(R (R Z7768 u98 98) u118 118),Z1502⟩,⟨(R u113 Z2739 113),(R (R Z5405 u86 86) u107 107),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R Z6190 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4536,Z7179,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1900,(R Z5077 u86 86),Z1900,Z1900⟩,⟨Z2966,(R (R (R Z5582 u26 26) u112 112) u124 124),Z2966,Z2966⟩,⟨Z3759,Z6436,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R Z6488 u118 118),(R u65 Z20 65)⟩,⟨(R Z915 u86 86),(R Z4626 u107 107),(R Z7228 u98 98),(R Z915 u86 86)⟩,⟨Z1990,(R Z5112 u26 26),Z1990,Z1990⟩,⟨(R u63 Z3037 63),(R Z5650 u124 124),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z218 u6 6),(R Z4034 u112 112),(R Z6668 u118 118),(R Z218 u6 6)⟩,⟨(R Z1151 u24 24),(R Z4781 u84 84),(R Z7412 u94 94),(R Z1151 u24 24)⟩,⟨Z2358,(R (R Z5223 u26 26) u84 84),Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z5831,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4202 u84 84),Z6792,(R (R Z482 u26 26) u42 42)⟩,⟨Z1375,Z4902,(R (R Z7650 u98 98) u118 118),Z1375⟩,⟨(R u113 Z2569 113),(R (R (R Z5331 u26 26) u38 38) u86 86),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,Z6028,Z3437,Z3437⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4398 u26 26) u107 107),Z7081,(R u70 Z715 70)⟩,⟨Z1606,(R Z5004 u76 76),Z1606,Z1606⟩,⟨(R u63 Z2820 63),(R (R Z5475 u38 38) u107 107),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3620,Z6230,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R (R Z6525 u94 94) u118 118),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4704 u124 124),(R Z7249 u98 98),(R Z966 u84 84)⟩,⟨Z2083,(R Z5144 u112 112),Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R Z5704 u112 112),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4066 u26 26) u76 76),Z6708,(R u70 Z291 70)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4812,(R (R Z7442 u94 94) u118 118),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2401,(R (R Z5249 u38 38) u84 84),Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z5867,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4256 u86 86),(R Z6833 u94 94),(R u15 Z531 15)⟩,⟨Z1403,(R (R (R Z4923 u26 26) u76 76) u84 84),(R (R Z7696 u94 94) u98 98),Z1403⟩,⟨(R u113 Z2624 113),(R Z5352 u86 86),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R Z6128 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),Z4452,(R Z7120 u94 94),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u40 Z2865 40),(R (R Z5530 u26 26) u124 124),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3668,Z6284,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R Z6559 u98 98),(R u1 Z103 1)⟩,⟨Z1023,(R (R Z4737 u26 26) u76 76),Z7304,Z1023⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5178 u107 107),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3182,(R (R Z5748 u112 112) u124 124),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z340 79),(R Z4122 u84 84),Z6747,(R u79 Z340 79)⟩,⟨Z1267,Z4838,(R Z7576 u118 118),Z1267⟩,⟨(R u49 Z2516 49),(R (R (R Z5279 u38 38) u84 84) u107 107),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3317,Z5960,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4298 u86 86) u112 112),(R Z6879 u118 118),(R u15 Z621 15)⟩,⟨Z1465,(R (R (R Z4943 u38 38) u76 76) u86 86),(R (R Z7739 u98 98) u118 118),Z1465⟩,⟨(R Z2673 u36 36),(R (R Z5385 u38 38) u86 86),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3528,Z6167,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z761 15),(R Z4500 u112 112),Z7159,(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5062 u84 84),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2930 49),(R (R Z5562 u26 26) u112 112),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3722,Z6338,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z153,Z3980,Z6599,Z153⟩,⟨(R Z1074 u86 86),Z4757,(R Z7345 u94 94),(R Z1074 u86 86)⟩,⟨Z2318,(R (R Z5196 u84 84) u86 86),Z2318,Z2318⟩,⟨(R Z3224 u118 118),(R (R Z5807 u38 38) u112 112),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R Z6768 u94 94),(R u1 Z415 1)⟩,⟨Z1330,(R (R Z4874 u38 38) u124 124),Z7620,Z1330⟩,⟨(R u113 Z2535 113),(R (R Z5303 u84 84) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,(R Z5992 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z671,Z4328,Z7053,Z671⟩,⟨Z1509,(R (R (R Z4977 u26 26) u76 76) u124 124),Z7841,Z1509⟩,⟨(R Z2750 u118 118),(R (R Z5410 u86 86) u124 124),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3578,(R Z6196 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4544,(R Z7186 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1907,(R Z5083 u86 86),Z1907,Z1907⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z5599 u38 38),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3763,(R Z6444 u118 118),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R Z6454 u98 98),(R u1 Z6 1)⟩,⟨Z876,(R Z4592 u38 38),Z7193,Z876⟩,⟨Z1922,Z5090,Z1922,Z1922⟩,⟨(R u106 Z3001 106),(R (R Z5619 u38 38) u107 107),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z164 u36 36),Z3990,Z6620,(R Z164 u36 36)⟩,⟨Z1094,(R Z4764 u112 112),(R Z7354 u98 98),Z1094⟩,⟨Z2331,(R (R Z5203 u84 84) u86 86),Z2331,Z2331⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R (R Z5812 u38 38) u112 112) u124 124),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4176 u112 112),Z6776,(R u65 Z440 65)⟩,⟨(R Z1339 u94 94),(R Z4881 u124 124),(R Z7630 u118 118),(R Z1339 u94 94)⟩,⟨Z2541,(R (R (R Z5308 u84 84) u112 112) u124 124),Z2541,Z2541⟩,⟨Z3405,Z6007,Z3405,Z3405⟩⟩,⟨⟨Z690,(R Z4354 u112 112),Z7064,Z690⟩,⟨Z1520,(R (R Z4985 u76 76) u107 107),Z1520,Z1520⟩,⟨(R Z2774 u38 38),(R (R Z5415 u86 86) u124 124),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3594,Z6210,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3817,(R (R Z6496 u94 94) u98 98),(R u65 Z25 65)⟩,⟨Z934,Z4638,(R Z7236 u118 118),Z934⟩,⟨(R Z2027 u104 104),(R Z5125 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3082,Z5660,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z232 65),(R Z4044 u124 124),Z6691,(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z4788 u86 86),Z7425,(R u88 Z1159 88)⟩,⟨(R u106 Z2379 106),(R (R Z5232 u26 26) u84 84),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3252 127),(R Z5837 u124 124),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4222 u84 84),(R Z6818 u94 94),(R u106 Z492 106)⟩,⟨Z1383,(R Z4908 u76 76),Z7677,Z1383⟩,⟨(R u49 Z2595 49),(R (R Z5337 u26 26) u86 86),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,Z6108,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),(R Z4410 u26 26),(R Z7105 u118 118),(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),(R Z5011 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2840 127),Z5502,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3639,Z6245,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z6532 u94 94),(R u65 Z63 65)⟩,⟨Z974,(R (R Z4714 u112 112) u124 124),Z7264,Z974⟩,⟨(R Z2107 u42 42),(R (R Z5159 u38 38) u107 107),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3151 127),(R Z5720 u38 38),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4080 u76 76),Z6732,(R (R u70 Z298 70) u86 86)⟩,⟨Z1235,(R (R Z4820 u26 26) u107 107),(R (R Z7451 u98 98) u118 118),Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5256 u84 84) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z5872 u124 124),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z568,(R Z4268 u86 86),(R Z6840 u98 98),Z568⟩,⟨Z1414,(R (R Z4929 u76 76) u84 84),(R Z7709 u94 94),Z1414⟩,⟨(R u113 Z2636 113),(R (R Z5361 u86 86) u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z6140,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),Z4470,(R Z7127 u94 94),(R u79 Z747 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5051 u76 76) u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u88 Z2892 88),(R (R Z5540 u26 26) u124 124),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3692,Z6292,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R (R Z6564 u98 98) u118 118),(R u65 Z118 65)⟩,⟨Z1037,(R Z4743 u76 76),Z7331,Z1037⟩,⟨Z2204,(R Z5185 u124 124),Z2204,Z2204⟩,⟨Z3191,(R (R Z5790 u38 38) u107 107),Z3191,Z3191⟩⟩,⟨⟨Z349,Z4132,(R Z6753 u94 94),Z349⟩,⟨Z1285,Z4846,(R Z7585 u94 94),Z1285⟩,⟨(R u49 Z2524 49),(R (R Z5284 u38 38) u84 84),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z5968,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4308 u86 86) u124 124),Z7037,(R u15 Z634 15)⟩,⟨Z1492,(R (R (R Z4950 u76 76) u86 86) u124 124),(R (R Z7757 u98 98) u118 118),Z1492⟩,⟨(R u49 Z2701 49),(R (R Z5391 u86 86) u107 107),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,Z6174,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z766 15),Z4512,(R Z7170 u118 118),(R u15 Z766 15)⟩,⟨Z1871,(R (R Z5069 u84 84) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R (R Z5574 u26 26) u107 107),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3739,Z6402,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3792,Z6469,(R u1 Z10 1)⟩,⟨(R Z888 u26 26),(R (R Z4606 u38 38) u112 112),(R Z7200 u118 118),(R Z888 u26 26)⟩,⟨Z1977,Z5099,Z1977,Z1977⟩,⟨(R u106 Z3011 106),(R Z5630 u124 124),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4002,Z6628,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4768 u84 84) u86 86),(R Z7368 u118 118),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2343,(R (R Z5207 u84 84) u86 86),Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R (R Z5816 u38 38) u124 124),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4184 u124 124),Z6781,(R u65 Z449 65)⟩,⟨Z1356,(R Z4893 u107 107),(R Z7635 u94 94),Z1356⟩,⟨(R u49 Z2545 49),(R (R Z5312 u84 84) u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,Z6019,Z3417,Z3417⟩⟩,⟨⟨(R Z695 u6 6),(R Z4364 u124 124),Z7070,(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4991 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2778 u38 38),(R (R Z5422 u26 26) u38 38),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3613,Z6219,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R Z6511 u94 94),(R u65 Z29 65)⟩,⟨Z941,(R Z4676 u107 107),(R Z7240 u94 94),Z941⟩,⟨(R u40 Z2039 40),(R Z5134 u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3094 u44 44),(R Z5679 u38 38),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4052 u76 76),(R Z6696 u118 118),(R u65 Z239 65)⟩,⟨Z1171,(R Z4794 u86 86),Z7431,Z1171⟩,⟨Z2383,(R Z5236 u84 84),Z2383,Z2383⟩,⟨(R u127 Z3256 127),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4238 u84 84) u112 112),Z6825,(R u106 Z504 106)⟩,⟨Z1392,(R Z4913 u76 76),Z7686,Z1392⟩,⟨(R u49 Z2606 49),(R Z5341 u86 86),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3463,Z6120,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z734 15),(R Z4420 u26 26),Z7110,(R u15 Z734 15)⟩,⟨Z1659,(R (R (R Z5025 u38 38) u76 76) u112 112),Z1659,Z1659⟩,⟨(R u127 Z2849 127),Z5507,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,(R Z6254 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R Z6540 u98 98),(R u65 Z69 65)⟩,⟨Z984,(R Z4724 u124 124),Z7287,Z984⟩,⟨(R Z2135 u107 107),(R (R Z5163 u38 38) u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3162 127),(R Z5724 u38 38),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4104 u76 76),(R Z6737 u94 94),(R u15 Z309 15)⟩,⟨(R Z1257 u26 26),(R (R Z4824 u26 26) u124 124),Z7478,(R Z1257 u26 26)⟩,⟨(R Z2477 u44 44),(R (R Z5262 u84 84) u107 107),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),Z5890,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z586,(R (R Z4280 u38 38) u86 86),(R Z6847 u98 98),Z586⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z4934 u76 76) u84 84),(R Z7720 u94 94),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2656,(R (R Z5367 u86 86) u107 107),Z2656,Z2656⟩,⟨Z3512,Z6156,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z751 79),Z4482,(R Z7136 u98 98),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R Z5055 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2914 49),(R (R Z5554 u26 26) u38 38),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3701,(R Z6310 u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,Z6572,(R u65 Z129 65)⟩,⟨Z1049,(R (R Z4749 u76 76) u124 124),Z7337,Z1049⟩,⟨(R Z2214 u44 44),(R Z5189 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,(R (R Z5794 u38 38) u124 124),Z3197,Z3197⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4140,Z6758,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1317,(R Z4857 u124 124),(R Z7591 u98 98),Z1317⟩,⟨(R u113 Z2528 113),(R Z5289 u84 84),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z5982,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),(R Z4312 u86 86),(R Z7042 u94 94),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),(R (R Z4966 u26 26) u76 76),(R Z7765 u98 98),(R Z1496 u94 94)⟩,⟨(R u49 Z2713 49),(R (R Z5395 u86 86) u124 124),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3557,Z6186,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z787 79),Z4524,Z7176,(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R Z5073 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z5579 u26 26) u124 124),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3747,(R Z6412 u98 98),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,Z6481,(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4616 u38 38) u124 124),(R Z7225 u118 118),(R (R Z912 u84 84) u86 86)⟩,⟨(R u40 Z1983 40),(R (R Z5109 u26 26) u107 107),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3025 63),Z5646,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4020,Z6664,(R u1 Z211 1)⟩,⟨Z1145,(R Z4776 u84 84),Z7396,Z1145⟩,⟨Z2348,(R Z5219 u84 84),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z5828 u112 112),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,(R Z4194 u84 84),Z6787,Z459⟩,⟨Z1369,(R (R Z4899 u112 112) u124 124),(R Z7642 u94 94),Z1369⟩,⟨(R u49 Z2549 49),(R (R Z5323 u86 86) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R Z6024 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u70 Z706 70),(R Z4376 u26 26),Z7078,(R u70 Z706 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5000 u76 76) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2811 63),(R Z5445 u38 38),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3617,(R Z6226 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z6521 u94 94),Z35⟩,⟨Z962,(R Z4694 u112 112),(R (R Z7246 u94 94) u118 118),Z962⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5139 u38 38),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3124,Z5699,Z3124,Z3124⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4060 u76 76) u86 86),(R Z6704 u118 118),(R u70 Z284 70)⟩,⟨(R u88 Z1218 88),(R Z4798 u86 86),(R Z7436 u94 94),(R u88 Z1218 88)⟩,⟨(R u106 Z2393 106),(R Z5244 u84 84),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3260 127),(R Z5863 u112 112),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4248 u84 84) u124 124),(R (R Z6829 u94 94) u98 98),(R u15 Z518 15)⟩,⟨Z1400,(R (R Z4919 u76 76) u124 124),(R (R Z7693 u94 94) u98 98),Z1400⟩,⟨(R u113 Z2621 113),(R Z5349 u86 86),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R Z6125 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z738 15),Z4440,Z7117,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5032 u76 76) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2859,(R (R Z5519 u26 26) u124 124),Z2859,Z2859⟩,⟨Z3661,Z6272,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z6555 u98 98),(R u1 Z92 1)⟩,⟨(R Z991 u24 24),(R Z4733 u76 76),(R Z7292 u118 118),(R Z991 u24 24)⟩,⟨(R u106 Z2168 106),(R Z5168 u112 112),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3166 127),(R Z5745 u124 124),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4116 u76 76) u124 124),Z6744,(R u79 Z331 79)⟩,⟨Z1262,Z4835,(R Z7486 u118 118),Z1262⟩,⟨(R u49 Z2512 49),(R (R Z5266 u84 84) u124 124),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3294 127),Z5918,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4292 u86 86) u107 107),(R Z6872 u118 118),(R Z591 u44 44)⟩,⟨Z1452,(R (R Z4939 u76 76) u86 86),(R (R Z7730 u94 94) u118 118),Z1452⟩,⟨(R Z2670 u36 36),(R Z5372 u86 86),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3521,(R Z6163 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z758,Z4494,Z7149,Z758⟩,⟨(R u100 Z1797 100),(R (R Z5059 u26 26) u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2926 49),(R (R Z5558 u26 26) u38 38),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3718,Z6326,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z147,(R Z3938 u38 38),Z6588,Z147⟩,⟨(R Z1070 u86 86),Z4753,Z7342,(R Z1070 u86 86)⟩,⟨Z2302,(R (R Z5193 u84 84) u86 86),Z2302,Z2302⟩,⟨Z3201,(R (R Z5804 u38 38) u107 107),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z408 1),Z4148,Z6763,(R u1 Z408 1)⟩,⟨Z1324,(R Z4871 u38 38),(R Z7596 u98 98),Z1324⟩,⟨(R u113 Z2532 113),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R Z5987 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),Z4322,Z7050,(R u79 Z659 79)⟩,⟨Z1503,(R (R Z4974 u26 26) u76 76),Z7814,Z1503⟩,⟨(R u113 Z2743 113),(R (R Z5407 u86 86) u107 107),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R Z6192 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4538 u112 112),Z7180,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,(R (R Z5079 u38 38) u86 86),Z1901,Z1901⟩,⟨Z2976,(R (R Z5583 u26 26) u112 112),Z2976,Z2976⟩,⟨Z3760,Z6437,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z6490,(R u65 Z21 65)⟩,⟨Z917,Z4630,Z7229,Z917⟩,⟨Z1993,(R (R Z5113 u26 26) u124 124),Z1993,Z1993⟩,⟨(R u127 Z3057 127),(R Z5652 u124 124),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4036 u112 112),Z6669,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z4782 u84 84) u124 124),(R Z7413 u98 98),(R Z1153 u24 24)⟩,⟨Z2364,(R (R Z5224 u26 26) u84 84),Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R (R Z5833 u112 112) u124 124),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4206 u84 84),(R Z6807 u94 94),(R (R Z483 u26 26) u42 42)⟩,⟨Z1376,(R Z4903 u124 124),(R Z7651 u98 98),Z1376⟩,⟨(R u113 Z2571 113),(R (R Z5332 u26 26) u86 86),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3451,Z6102,Z3451,Z3451⟩⟩,⟨⟨(R Z720 u94 94),(R Z4402 u26 26),(R Z7096 u94 94),(R Z720 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5007 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2826 63),(R (R Z5477 u38 38) u112 112),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,Z6231,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3845,(R (R Z6526 u94 94) u118 118),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4708,(R Z7254 u98 98),(R Z967 u84 84)⟩,⟨Z2095,Z5145,Z2095,Z2095⟩,⟨(R u63 Z3128 63),Z5706,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4070 u76 76),(R Z6710 u118 118),(R (R u70 Z294 70) u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4814 u26 26),(R Z7445 u98 98),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5250 u84 84),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z5868 u124 124),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4258 u26 26) u86 86),(R Z6835 u94 94),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z4924 u76 76) u84 84),(R Z7702 u94 94),Z1404⟩,⟨(R u113 Z2632 113),(R (R Z5354 u38 38) u86 86),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z6130 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R Z4454 u112 112),(R Z7122 u94 94),(R u79 Z743 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5045 u76 76) u107 107) u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2870,(R Z5531 u26 26),Z2870,Z2870⟩,⟨Z3686,(R Z6286 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R Z6560 u98 98),(R u1 Z104 1)⟩,⟨Z1025,(R Z4738 u76 76),(R Z7305 u118 118),Z1025⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5179 u107 107) u112 112),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3183,(R Z5749 u112 112),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z341 79),(R Z4124 u84 84),Z6748,(R u79 Z341 79)⟩,⟨Z1268,(R Z4840 u38 38),Z7577,Z1268⟩,⟨(R u49 Z2517 49),(R (R Z5280 u38 38) u84 84),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3318,Z5961,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),(R Z4301 u86 86),Z6880,(R u15 Z622 15)⟩,⟨Z1470,(R (R Z4944 u76 76) u86 86),(R Z7745 u98 98),Z1470⟩,⟨(R u100 Z2679 100),(R (R (R Z5386 u38 38) u86 86) u112 112),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3531,Z6168,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z762 15),Z4502,(R Z7161 u118 118),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5064 u38 38) u84 84),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2932 49),(R Z5563 u26 26),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3724,Z6340,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z155,(R Z3982 u84 84),Z6600,Z155⟩,⟨Z1075,(R Z4759 u38 38),(R Z7349 u94 94),Z1075⟩,⟨Z2319,(R (R Z5197 u84 84) u86 86),Z2319,Z2319⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z5808 u38 38),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4168 u107 107),(R Z6769 u98 98),(R u1 Z426 1)⟩,⟨Z1334,(R Z4875 u38 38),(R Z7621 u118 118),Z1334⟩,⟨(R u113 Z2536 113),(R Z5304 u84 84),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z5996,Z3393,Z3393⟩⟩,⟨⟨Z677,(R Z4334 u38 38),Z7055,Z677⟩,⟨Z1510,(R (R Z4978 u26 26) u76 76),(R Z7849 u118 118),Z1510⟩,⟨Z2757,(R Z5411 u86 86),Z2757,Z2757⟩,⟨Z3579,Z6198,Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4548 u124 124),Z7187,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,(R (R Z5084 u86 86) u112 112),Z1912,Z1912⟩,⟨(R (R Z2990 u26 26) u42 42),Z5600,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3764,Z6446,Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37005 ok37005)
