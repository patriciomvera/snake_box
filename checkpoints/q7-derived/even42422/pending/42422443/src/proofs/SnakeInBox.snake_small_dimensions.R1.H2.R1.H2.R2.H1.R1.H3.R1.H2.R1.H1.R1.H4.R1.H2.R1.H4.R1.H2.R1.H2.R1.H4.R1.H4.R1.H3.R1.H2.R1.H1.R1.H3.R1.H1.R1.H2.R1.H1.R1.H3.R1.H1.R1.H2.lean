import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s23010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4832264216) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 122607895412792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134423) (lf 7248314416) (lf 14430134423) (lf 14430134423)) (lf 115457138689183988937637950)) (node (node (lf 13624369291) (lf 102265856147496) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864341) (lf 7305739390291907379208) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843297) (lf 936852083834486844) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 1677910035) (lf 1008901980485648430) (lf 1677910035) (lf 1677910035)) (node (lf 103916332482716) (lf 990893079265738764) (lf 103916332482716) (lf 103916332482716)) (lf 16846250187) (lf 3211625)) (node (node (lf 1564827) (lf 136354072559706) (lf 1564827) (lf 1564827)) (node (lf 7315628101) (lf 1044916484390289428) (lf 7315628101) (lf 7315628101)) (lf 16577880279) (lf 16644595832))) (node (node (node (lf 4630585349) (lf 119852807815192) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 1099000917913403462) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003542139035) (lf 8117396152626348228658) (lf 138003542139035) (lf 138003542139035)) (lf 2105473)) (node (node (lf 11745222795) (lf 9298122875837170237480) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 8560181037701221892104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 1098992666072973380) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 10330428900450345598984) (lf 16643981364) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 134148203773964) (lf 1663171) (lf 1663171)) (lf 17181819112) (lf 3219847)) (node (node (lf 15100813457) (lf 1004400582565707784) (lf 15100813457) (lf 15100813457)) (node (lf 5436416017) (lf 891803990382477350) (lf 5436416017) (lf 5436416017)) (lf 16712130745) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 10469572636) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 990866690986311688) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510321749) (lf 936849882932084792) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 114358941237384) (lf 119858310889516) (lf 114358941237384) (lf 114358941237384)) (node (lf 136351858475176) (lf 990873288056143884) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892455) (lf 936859780415881290) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 1286173) (lf 12482887738) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 1099005860212703244) (lf 57729796874311) (lf 57729796874311)) (lf 9224480056519836713138) (lf 548888)) (node (node (lf 88859811084653856798556166) (lf 122610311200780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043744303020015894674) (lf 828755793683021866) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8255135803) (lf 116557896908816))) (node (node (node (lf 79791760605869320014209028) (lf 6715389554328785485864) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 133603213631667) (lf 765686706665242632) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218709) (lf 945857084065988664) (lf 139103322218709) (lf 139103322218709)) (lf 3244315)) (node (node (lf 1220629) (lf 9298276000423524368428) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 103358119936012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13282196222757368004648) (lf 3359067)) (node (node (lf 990895282853224602) (lf 16912449608) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1053962173196812426) (lf 801722102096216084) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9298276040563618513108) (lf 13087653934)) (node (node (lf 57727112241161) (lf 105014501081126) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308438262509764628) (lf 909820590465564714) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 114852675792889672658288700) (lf 774711497837576216)))) (node (node (node (node (lf 1204357) (lf 1008906378532012056) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 122608834625604) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711868629) (lf 108858899480624) (lf 16711868629) (lf 16711868629)) (lf 2105567)) (node (node (lf 1946263563) (lf 116559507521576) (lf 1946263563) (lf 1946263563)) (node (lf 11363716799950966136852) (lf 846751501300236296) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 106390194929471084095471648) (lf 990900775847247940) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326251)) (node (node (lf 5838921751) (lf 9150593962542034059310) (lf 5838921751) (lf 5838921751)) (node (lf 138551150084252) (lf 103358656905228) (lf 138551150084252) (lf 138551150084252)) (lf 8389501029) (lf 3178861)) (node (node (lf 1564815) (lf 138555109113976) (lf 1564815) (lf 1564815)) (node (lf 12249124504285802479628) (lf 8117477200926966628372) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 16577650871) (lf 837748699420622864))) (node (node (node (lf 1122437) (lf 1008923970718318616) (lf 1122437) (lf 1122437)) (node (lf 59927477755949) (lf 120953527591004) (lf 59927477755949) (lf 59927477755949)) (node (lf 9224371956933029675162) (lf 909824986230325298) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050873)) (node (node (lf 26939175854093) (lf 11543150636) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772813353) (lf 8560226073697495678984) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925315) (lf 120953527566404) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 3959660571) (lf 1008923970718318644) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 1098987168514752524) (lf 1630279) (lf 1630279)) (lf 17181769936) (lf 3441021)) (node (node (lf 417827) (lf 122604674187272) (lf 417827) (lf 417827)) (node (lf 15034097808) (lf 7453313359374526644262) (lf 15034097808) (lf 15034097808)) (lf 136905641238713) (lf 7895990169053459496976))) (node (node (node (lf 1122313) (lf 119857237147676) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 666607516205088776) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510321693) (lf 101162318069816) (lf 6510321693) (lf 6510321693)) (lf 3408145)) (node (node (lf 1812111379) (lf 94563235069996) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 91262686642188) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 1044946171472969802) (lf 16040927463) (lf 16040927463)) (lf 3457359)) (node (node (lf 85837127537679366701088780) (lf 138550948364346) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535120437257) (lf 765693303735009300) (lf 44535120437257) (lf 44535120437257)) (lf 68727597867061) (lf 774711499381112872)) (node (node (lf 127005875314855) (lf 14966161420) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995625029) (lf 1098971775351783466) (lf 51132995625029) (lf 51132995625029)) (lf 16980598971) (lf 136349106503696))) (node (node (node (lf 79174032212100) (lf 774711500119310376) (lf 79174032212100) (lf 79174032212100)) (node (lf 133053390700723) (lf 765686710691774472) (lf 133053390700723) (lf 133053390700723)) (node (lf 1135030266232520916) (lf 9003002001051137835064) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3440925)) (node (node (lf 29138736029701) (lf 1135002771930906670) (lf 29138736029701) (lf 29138736029701)) (node (lf 33539064504349) (lf 114354578391052) (lf 33539064504349) (lf 33539064504349)) (lf 16712016103) (lf 3375457)) (node (node (lf 270359) (lf 15033172046) (lf 270359) (lf 270359)) (node (lf 6241738821) (lf 7453313349478921994260) (lf 6241738821) (lf 6241738821)) (lf 1135041812513980628) (lf 13087719478)) (node (node (lf 11342766217) (lf 1099000916034355242) (lf 11342766217) (lf 11342766217)) (node (lf 121510330785941) (lf 891813885987192880) (lf 121510330785941) (lf 121510330785941)) (lf 139105067245789) (lf 963862685005709336)))) (node (node (node (node (lf 1597575) (lf 639000) (lf 1597575) (lf 1597575)) (node (lf 1053944579064430763) (lf 122610311200836) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16644751572) (lf 111057922768944) (lf 16644751572) (lf 16644751572)) (lf 2056415)) (node (node (lf 3020136461) (lf 136350717116456) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407757334) (lf 891787497708224520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206689) (lf 936859778536783940) (lf 15101206689) (lf 15101206689)) (lf 3211569)) (node (node (lf 14429642887) (lf 12482723892) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 103361341259788) (lf 1564859) (lf 1564859)) (lf 7449731119) (lf 3309941)) (node (node (lf 2214830105) (lf 1008926169741606984) (lf 2214830105) (lf 2214830105)) (node (lf 1712209) (lf 9002956945263654748180) (lf 1712209) (lf 1712209)) (lf 13872528070710259515448) (lf 981863889643962384))) (node (node (node (lf 4764803079) (lf 7822194192156302082076) (lf 4764803079) (lf 4764803079)) (node (lf 12617883818) (lf 134155384815724) (lf 12617883818) (lf 12617883818)) (node (lf 53332555817045) (lf 1044932977064706098) (lf 53332555817045) (lf 53332555817045)) (lf 2105569)) (node (node (lf 26940249612301) (lf 100067101294636) (lf 26940249612301) (lf 26940249612301)) (node (lf 66524279136297) (lf 9003056017858387312648) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 134148204101700) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 10537361555) (lf 12214452278) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 111057922768908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16846332147) (lf 3383707)) (node (node (lf 11544100996) (lf 122607492284428) (lf 11544100996) (lf 11544100996)) (node (lf 102158438002440724053245970) (lf 846767996659007526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17249018041) (lf 79169669464080))) (node (node (node (lf 40133852209157) (lf 1008892084880998428) (lf 40133852209157) (lf 40133852209157)) (node (lf 1369121227842879528) (lf 8559955857719852957704) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 68725718556701) (lf 891813888537444408) (lf 68725718556701) (lf 68725718556701)) (lf 3293461)) (node (node (lf 10134659219) (lf 1008900880974069804) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 91266713174028) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 9003002015344788996178) (lf 16040911047) (lf 16040911047)) (lf 3391829)) (node (node (lf 85837127663781805736230924) (lf 9150593969139103825978) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12101532530700077023240) (lf 81368424251412) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 112434528969722038816768052) (lf 107213926858796)) (node (node (lf 1035923583082487942) (lf 1004406080929234964) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734814781461) (lf 8117396148228301717546) (lf 46734814781461) (lf 46734814781461)) (lf 16846250171) (lf 1116971880478736400))) (node (node (node (lf 92368641532036) (lf 8264916056523206393896) (lf 92368641532036) (lf 92368641532036)) (node (lf 33538930286643) (lf 936823494652854280) (lf 33538930286643) (lf 33538930286643)) (node (lf 1135030266232471708) (lf 909830483788464188) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3359007)) (node (node (lf 83418980840616371454885892) (lf 11677532206) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661785629) (lf 134148203610124) (lf 33538661785629) (lf 33538661785629)) (lf 16712016041) (lf 3490145)) (node (node (lf 86441664369572614215221262) (lf 123159530176596) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241738765) (lf 9002839851673342902292) (lf 6241738765) (lf 6241738765)) (lf 8121147479) (lf 1597512)) (node (node (lf 128104447402121) (lf 122609640030256) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443416725) (lf 103358656905264) (lf 16443416725) (lf 16443416725)) (lf 139104664395965) (lf 94563234840600)))) (node (node (node (node (lf 873778601320824964) (lf 15033171992) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1417261) (lf 7248535620) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357895706) (lf 127550597431344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958111)) (node (node (lf 5301985295) (lf 1008898681950765096) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669463) (lf 74774039003144) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 1098989367538040900) (lf 1892581) (lf 1892581)) (lf 3391797)) (node (node (lf 84626873552489231146975240) (lf 14227767348) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 581699) (lf 115454224400396) (lf 581699) (lf 581699)) (lf 16040943791) (lf 3424633)) (node (node (lf 6509830169) (lf 9150593986731289870426) (lf 6509830169) (lf 6509830169)) (node (lf 53331750412361) (lf 1044916484659019796) (lf 53331750412361) (lf 53331750412361)) (lf 136905775554793) (lf 702640710196887568))) (node (node (node (lf 11208302727) (lf 10469408796) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 828737101985054728) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241869909) (lf 846777892263657528) (lf 6241869909) (lf 6241869909)) (lf 3260675)) (node (node (lf 82209907429036952849072140) (lf 11543314476) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524279119897) (lf 828743699054886924) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564549) (lf 9003002008747719229510) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 12550627475) (lf 123157516910646) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 1098992666072973324) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880243) (lf 107212047581200)) (node (node (lf 15302230148) (lf 14965833740) (lf 15302230148) (lf 15302230148)) (node (lf 133605361361107) (lf 1044926379994939430) (lf 133605361361107) (lf 133605361361107)) (lf 8389615731) (lf 9150404794865009737744))) (node (node (node (lf 40134926082057) (lf 8265105201110486532124) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 747672309497905160) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709890977949) (lf 9002920936257845018680) (lf 123709890977949) (lf 123709890977949)) (lf 3424537)) (node (node (lf 14161207443) (lf 9298122878036193493036) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 93463052107788) (lf 102816351084699) (lf 102816351084699)) (lf 15503777959) (lf 3359063)) (node (node (lf 121508719763613) (lf 14362001480) (lf 121508719763613) (lf 121508719763613)) (node (lf 7181295691) (lf 81371108605972) (lf 7181295691) (lf 7181295691)) (lf 139104933028069) (lf 107213927022636)) (node (node (lf 31339370061863) (lf 122605479493652) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045589) (lf 1044928579018194986) (lf 64327672045589) (lf 64327672045589)) (lf 68727329366109) (lf 9298113855443775946768))) (node (node (node (lf 5033517067) (lf 783718698971414568) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 7305712368694143107080) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 8560181066288524214332) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 116558232961156) (lf 119858445107246) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399599773) (lf 891813885987192844) (lf 103916399599773) (lf 103916399599773)) (lf 7315742763) (lf 3195235)) (node (node (lf 1564833) (lf 123159664394326) (lf 1564833) (lf 1564833)) (node (lf 5436383245) (lf 909808493555908628) (lf 5436383245) (lf 5436383245)) (lf 16712130803) (lf 14631329882)) (node (node (lf 128105521160329) (lf 1099000916571226162) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672278) (lf 114354578554928) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1056891) (lf 1008901980485435416))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 5234917400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 1099000916973879352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16577650887) (lf 134148203774000) (lf 16577650887) (lf 16577650887)) (lf 2105595)) (node (node (lf 13624500363) (lf 837761894499958824) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299797) (lf 7453313342881852227592) (lf 64325524299797) (lf 64325524299797)) (node (lf 12987084341976450695248) (lf 990895279363031100) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162411)) (node (node (lf 1677910023) (lf 1008901980485697582) (lf 1677910023) (lf 1677910023)) (node (lf 138551150198956) (lf 1044936275599491084) (lf 138551150198956) (lf 138551150198956)) (lf 16846250155) (lf 3260777)) (node (node (lf 1826971) (lf 138553095848026) (lf 1826971) (lf 1826971)) (node (lf 6241689613) (lf 81371108769812) (lf 6241689613) (lf 6241689613)) (lf 16577880247) (lf 16913031292))) (node (node (node (lf 1409392645) (lf 123151745351704) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 114356457824336) (lf 59927477723179) (lf 59927477723179)) (node (lf 138003407855819) (lf 9002839868166017318962) (lf 138003407855819) (lf 138003407855819)) (lf 8658067577)) (node (node (lf 11745222791) (lf 9298275998224501112872) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 891787500258377736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 990907372917112900) (lf 1990887) (lf 1990887)) (lf 3522871)) (node (node (lf 10330428900450345582600) (lf 16912449588) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1728707) (lf 990900775847247884) (lf 1728707) (lf 1728707)) (lf 15973810384) (lf 3375485)) (node (node (lf 123156108116112) (lf 1004403881100640264) (lf 123156108116112) (lf 123156108116112)) (node (lf 6510223377) (lf 91266713255974) (lf 6510223377) (lf 6510223377)) (lf 141303956283625) (lf 94567664025616))) (node (node (node (lf 13355901063) (lf 10469621788) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 1044909887320064008) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057749) (lf 945857082321043512) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 114359947894926) (lf 123156845821996) (lf 114359947894926) (lf 114359947894926)) (node (lf 16644513974) (lf 1044916484389896204) (lf 16644513974) (lf 16644513974)) (node (lf 7047274567) (lf 8117513259410799607882) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 33537051025429) (lf 119859250413626) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535120453641) (lf 134148204101644) (lf 44535120453641) (lf 44535120453641)) (lf 2007157) (lf 1597464)) (node (node (lf 88859811120682653817520134) (lf 127558314950668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929188018558074372242) (lf 93463052156970) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599027) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 6862963506918730334248) (lf 92918464454791) (lf 92918464454791)) (node (lf 133602945163411) (lf 765686708007419912) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709890928797) (lf 9002956965054864048184) (lf 123709890928797) (lf 123709890928797)) (lf 3277083)) (node (node (lf 29139004465171) (lf 11677368366) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150619963546) (lf 4563795980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13282128667113555558440) (lf 3391835)) (node (node (lf 990895282651873428) (lf 14227767374) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5436432453) (lf 801722104780570644) (lf 5436432453) (lf 5436432453)) (lf 1135043461982863588) (lf 426019)) (node (node (lf 31339370061833) (lf 105014501408806) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832804051) (lf 1044928579286925354) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672121417788) (lf 11274616856)))) (node (node (node (node (lf 1597573) (lf 12482723864) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 111063492804676) (lf 102815948431499) (lf 102815948431499)) (node (lf 16711950551) (lf 936859778536783920) (lf 16711950551) (lf 16711950551)) (lf 2105535)) (node (node (lf 24740957921293) (lf 117659019165736) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 7305757404690416893960) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450596896) (lf 1044943972181000260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3359023)) (node (node (lf 12282159251) (lf 9298167915131978907694) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 891816085010481164) (lf 516155) (lf 516155)) (lf 8389500973) (lf 3285391)) (node (node (lf 1826959) (lf 123151745400904) (lf 1826959) (lf 1826959)) (node (lf 12249124504285802430476) (lf 909808495837659156) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 2039929) (lf 9663873040))) (node (node (node (lf 1220741) (lf 92369446043676) (lf 1220741) (lf 1220741)) (node (lf 59926672416781) (lf 122610311331932) (lf 59926672416781) (lf 59926672416781)) (node (lf 9224371956933029609626) (lf 936846584397201458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105597)) (node (node (lf 26939175854089) (lf 94562832252972) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772813337) (lf 8560280116893024223240) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990851) (lf 1098999263142838340) (lf 1990851) (lf 1990851)) (lf 3473723)) (node (node (lf 6107144219) (lf 1008926169741606964) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 936859778536783884) (lf 47834058006599) (lf 47834058006599)) (lf 1990771) (lf 3506557)) (node (node (lf 11611218053) (lf 1099000913752653832) (lf 11611218053) (lf 11611218053)) (node (lf 1728595) (lf 8117396146029278461990) (lf 1728595) (lf 1728595)) (lf 16712114361) (lf 8043564121643404345360))) (node (node (node (lf 13745036271623) (lf 123155772080156) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189365777) (lf 7305577260705321746440) (lf 26941189365777) (lf 26941189365777)) (node (lf 68725987057693) (lf 1098979471933341752) (lf 68725987057693) (lf 68725987057693)) (lf 3440913)) (node (node (lf 3422724115) (lf 1008900880974020652) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 846767993437601804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 1098989367538319434) (lf 16577798375) (lf 16577798375)) (lf 3490127)) (node (node (lf 85837127663781805736280084) (lf 1008908577555415098) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 765693305077186580) (lf 57729259970569) (lf 57729259970569)) (lf 66528305913909) (lf 11274616867)) (node (node (lf 100617059360903) (lf 134155384815628) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 801734196724121642) (lf 64327672045651) (lf 64327672045651)) (lf 16846315739) (lf 138548129792016))) (node (node (node (lf 756683911430455428) (lf 7822194198753371848744) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133053122240658) (lf 828737101985349640) (lf 133053122240658) (lf 133053122240658)) (node (lf 1008927827197329564) (lf 1044936275868319800) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3473693)) (node (node (lf 46732801155093) (lf 100067235512366) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 120952453464076) (lf 68723570860085) (lf 68723570860085)) (lf 15638257833) (lf 3408225)) (node (node (lf 221207) (lf 16643981390) (lf 221207) (lf 221207)) (node (lf 7315480645) (lf 7674674278363839266836) (lf 7315480645) (lf 7315480645)) (lf 1135043461982748884) (lf 13087752250)) (node (node (lf 15637749927) (lf 122607492284464) (lf 15637749927) (lf 15637749927)) (node (lf 134704470319253) (lf 936849882931986480) (lf 134704470319253) (lf 134704470319253)) (lf 139105067245757) (lf 1134999473395925016)))) (node (node (node (node (lf 1204363) (lf 14227767320) (lf 1204363) (lf 1204363)) (node (lf 1053937981860438154) (lf 127556167467076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16644833494) (lf 114356457701424) (lf 16644833494) (lf 16644833494)) (lf 2023663)) (node (node (lf 80999653353768227677749252) (lf 138549740404776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957927) (lf 936823494653018120) (lf 101717107957927) (lf 101717107957927)) (node (lf 9445746397716005126304) (lf 990902974870536260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244337)) (node (node (lf 14429905047) (lf 1008908577555300404) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 108856349327372) (lf 1564855) (lf 1564855)) (lf 1958123) (lf 3252619)) (node (node (lf 2214830097) (lf 1135030259721961544) (lf 2214830097) (lf 2214830097)) (node (lf 5436465225) (lf 8560280123490093989908) (lf 5436465225) (lf 5436465225)) (lf 13872496543863466164280) (lf 1116971880478343184))) (node (node (node (lf 4765048839) (lf 783712100559470620) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 666607512983797768) (lf 1433647) (lf 1433647)) (node (lf 6510321755) (lf 8560181060790966075442) (lf 6510321755) (lf 6510321755)) (lf 3162371)) (node (node (lf 44533509398541) (lf 819749695013699628) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279136281) (lf 1098953083654602760) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 7674755370644922777670) (lf 7852597349) (lf 7852597349)) (lf 3178821)) (node (node (lf 10537361547) (lf 116560447045686) (lf 10537361547) (lf 10537361547)) (node (lf 126458200121538) (lf 1098989367538040844) (lf 126458200121538) (lf 126458200121538)) (lf 16443662547) (lf 3408255)) (node (node (lf 15302230184) (lf 122607894986764) (lf 15302230184) (lf 15302230184)) (node (lf 120410953392339) (lf 891803990382641190) (lf 120410953392339) (lf 120410953392339)) (lf 16712016057) (lf 79170072117264))) (node (node (node (lf 22541666230281) (lf 1008892084881047580) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215841098488869093392) (lf 666607518889443336) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8389369885) (lf 7674755362948341383224) (lf 8389369885) (lf 8389369885)) (lf 3326229)) (node (node (lf 12013707411) (lf 1135001672419491884) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 1098969576328445964) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911015) (lf 1044956067077619804) (lf 16040911015) (lf 16040911015)) (lf 3424597)) (node (node (lf 103914386186389) (lf 9298167921729048674362) (lf 103914386186389) (lf 103914386186389)) (node (lf 12101532530700077006856) (lf 909808493555744788) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 139104933028083) (lf 11543085091)) (node (node (lf 1035927981128999046) (lf 122605479165972) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135158293) (lf 828755797172748330) (lf 64327135158293) (lf 64327135158293)) (lf 16846119099) (lf 1008885487811280912))) (node (node (node (lf 1138699) (lf 9150359772062875484200) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 1044909887320358920) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 990895278289092668) (lf 794719) (lf 794719)) (lf 3440927)) (node (node (lf 117108525670547) (lf 11677581358) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570810925) (lf 97861098684428) (lf 68723570810925) (lf 68723570810925)) (lf 1117020816129425576) (lf 3514795)) (node (node (lf 1319067) (lf 136353669906516) (lf 1319067) (lf 1319067)) (node (lf 7315480589) (lf 7453331363877431509012) (lf 7315480589) (lf 7315480589)) (lf 8121147447) (lf 1597518)) (node (node (lf 12416524425) (lf 134155384815664) (lf 12416524425) (lf 12416524425)) (node (lf 1098999269653364884) (lf 103361341259824) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153060609606975708) (lf 95661001654296)))) (node (node (node (node (lf 1089541) (lf 16643981336) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 14966161476) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510733439179) (lf 134148204101680) (lf 121510733439179) (lf 121510733439179)) (lf 1958079)) (node (node (lf 9731956875) (lf 1134999473396236328) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 1098953083654275080) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 990906273405468740) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 10330320810210796666888) (lf 14362001460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 614467) (lf 120952453627916) (lf 614467) (lf 614467)) (lf 16040911023) (lf 3449251)) (node (node (lf 6509830161) (lf 9298167939321234718810) (lf 6509830161) (lf 6509830161)) (node (lf 44535523123217) (lf 1098959680724369428) (lf 44535523123217) (lf 44535523123217)) (lf 16712130805) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 846751500762972168) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605909) (lf 9002857885863061717048) (lf 68725718605909) (lf 68725718605909)) (lf 3293443)) (node (node (lf 114908697059465) (lf 11543363628) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279021593) (lf 846758097832804364) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443580645) (lf 1044943972449714246) (lf 16443580645) (lf 16443580645)) (lf 3342663)) (node (node (lf 12550627467) (lf 136351656640566) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453701) (lf 1044956066809085964) (lf 44535120453701) (lf 44535120453701)) (lf 16846315731) (lf 13087408144)) (node (node (lf 1368103) (lf 114355585286156) (lf 1368103) (lf 1368103)) (node (lf 133605361377491) (lf 8560181054193896308774) (lf 133605361377491) (lf 133605361377491)) (lf 8389615723) (lf 102264245534736))) (node (node (node (lf 79791760605864921497911300) (lf 9298140883638609985564) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 7305658325498614562824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103053766869) (lf 936849884811231288) (lf 139103053766869) (lf 139103053766869)) (lf 3473689)) (node (node (lf 12013756563) (lf 9298140892434703007788) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 1044928579017981964) (lf 138001260109995) (lf 138001260109995)) (lf 1908841) (lf 3424599)) (node (node (lf 121508719730837) (lf 14630469704) (lf 121508719730837) (lf 121508719730837)) (node (lf 128657491845314) (lf 1098959680723877908) (lf 128657491845314) (lf 128657491845314)) (lf 139104933028053) (lf 107213927071788)) (node (node (lf 26940786663433) (lf 1099000914557960212) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135043605) (lf 93465736675370) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366077) (lf 85765396856856))) (node (node (node (lf 11476787339) (lf 819747494782468136) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 8560090965708674318344) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 891816087560699964) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 954848892909928580) (lf 123156980039726) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139100906021037) (lf 909828284765110284) (lf 139100906021037) (lf 139100906021037)) (lf 7181262891) (lf 3309923)) (node (node (lf 1826977) (lf 136353804124246) (lf 1826977) (lf 1826977)) (node (lf 7315628113) (lf 936830091722784788) (lf 7315628113) (lf 7315628113)) (lf 16712130791) (lf 15033172003)) (node (node (lf 1044936279962468488) (lf 122607895085112) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248573974) (lf 115454224400432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1056887) (lf 1116988373152940056))))) (node (node (node (node (node (lf 1106053) (lf 123151745187864) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 1099000917242314812) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798001593970114710) (lf 936857579513495600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591)) (node (node (lf 909820593553129611) (lf 11274879016) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11363464596172608782356) (lf 8560117987306438590472) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12986944728738600452128) (lf 1044938474891575356) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195179)) (node (node (lf 3691192343) (lf 1116988373153202222) (lf 3691192343) (lf 3691192343)) (node (lf 138551150198940) (lf 101162317971468) (lf 138551150198940) (lf 138551150198940)) (lf 15772246187) (lf 3309929)) (node (node (lf 1237135) (lf 136354475212896) (lf 1237135) (lf 1237135)) (node (lf 7315431437) (lf 1098959680724041748) (lf 7315431437) (lf 7315431437)) (lf 16577781975) (lf 774698303697911824))) (node (node (node (lf 4630618117) (lf 123151745400856) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 1099000918718709842) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675210) (lf 9002857882564526833714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067553)) (node (node (lf 783705509597364358) (lf 95669054717996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653868811560468630) (lf 9002902895471056437256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1098993765584617540) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 1269787) (lf 123151745351732) (lf 1269787) (lf 1269787)) (node (lf 5704851525) (lf 1044943972181000204) (lf 5704851525) (lf 5704851525)) (lf 17181819088) (lf 3391869)) (node (node (lf 319523) (lf 105012487815176) (lf 319523) (lf 319523)) (node (lf 53331750363153) (lf 801731997700866086) (lf 53331750363153) (lf 53331750363153)) (lf 17249018101) (lf 774698305577123856))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 74774038544392) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555767837) (lf 990893079265837112) (lf 53332555767837) (lf 53332555767837)) (lf 3178765)) (node (node (lf 936836693155233928) (lf 136350985551916) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136351858475176) (lf 81371108376588) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274535) (lf 990902975944425546) (lf 7047274535) (lf 7047274535)) (lf 3408207)) (node (node (lf 33537050976269) (lf 123157785346106) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259986953) (lf 747678905225494548) (lf 57729259986953) (lf 57729259986953)) (lf 68727597867109) (lf 13087506460)) (node (node (lf 100617059377319) (lf 12818677772) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206032956583854226) (lf 1044928579018031146) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980599019) (lf 119856431841296))) (node (node (node (lf 92918464454789) (lf 94569274638376) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213598867) (lf 7305676339897124077576) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103322218653) (lf 8560280143281303289912) (lf 139103322218653) (lf 139103322218653)) (lf 3375389)) (node (node (lf 29139004497941) (lf 954858784151732270) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227823600260169882) (lf 108856349163532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13282196222757367775272) (lf 3440987)) (node (node (lf 990895282853224596) (lf 14362001486) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 7315529803) (lf 6936804515414115024916) (lf 7315529803) (lf 7315529803)) (lf 1135043461982863572) (lf 548916)) (node (node (lf 57727649128457) (lf 1099000915765919782) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443416787) (lf 97861098684464) (lf 16443416787) (lf 16443416787)) (lf 114852565098911132447113276) (lf 92363808899096)))) (node (node (node (node (lf 1138823) (lf 102259413696536) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 114355585286212) (lf 129205167038635) (lf 129205167038635)) (node (lf 16711950549) (lf 990902974870536240) (lf 16711950549) (lf 16711950549)) (lf 2056439)) (node (node (lf 1946296333) (lf 119858042454056) (lf 1946296333) (lf 1946296333)) (node (lf 30239992635415) (lf 8560136001704948105224) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305041) (lf 108858899480644) (lf 15101305041) (lf 15101305041)) (lf 3457327)) (node (node (lf 14429642899) (lf 12214255668) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 909830483788398604) (lf 516151) (lf 516151)) (lf 13429788191944845590572) (lf 3482023)) (node (node (lf 8191210140627507527822) (lf 138546787237960) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 9002920916466635718676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528306077753) (lf 79169669234704))) (node (node (node (lf 1105927) (lf 774704901304713244) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 1098999268176199772) (lf 59927477723149) (lf 59927477723149)) (node (lf 9224371956382669815962) (lf 945853783786160178) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050849)) (node (node (lf 26939175837705) (lf 954857684640104492) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136309) (lf 990866692060708872) (lf 66524279136309) (lf 66524279136309)) (node (lf 1089999768121016514) (lf 127550597431364) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3506491)) (node (node (lf 6107389979) (lf 8264979114614571089974) (lf 6107389979) (lf 6107389979)) (node (lf 56630151028807) (lf 990902974870536204) (lf 56630151028807) (lf 56630151028807)) (lf 7852679251) (lf 3539325)) (node (node (lf 15369347241) (lf 122605478772748) (lf 15369347241) (lf 15369347241)) (node (lf 50033618231379) (lf 8560118003799113007142) (lf 50033618231379) (lf 50033618231379)) (lf 17249018089) (lf 819734300642934800))) (node (node (node (lf 40133852209159) (lf 136349911810076) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941189333009) (lf 7453151213295266594824) (lf 26941189333009) (lf 26941189333009)) (node (lf 8389369941) (lf 8117459206319666413624) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 5570207763) (lf 1116987273641525292) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 91264028819468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 990906274479308880) (lf 15638257863) (lf 15638257863)) (lf 3539279)) (node (node (lf 85837127663781805736280076) (lf 1008908577555464250) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874249) (lf 7453250299084138692628) (lf 57729796874249) (lf 57729796874249)) (lf 68727329169461) (lf 11274838056)) (node (node (lf 819750800968704134) (lf 1004393986301149204) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51132995624981) (lf 7453286339975785627690) (lf 51132995624981) (lf 51132995624981)) (lf 16846315707) (lf 79170072281104))) (node (node (node (lf 92368171745412) (lf 7895981175048344272936) (lf 92368171745412) (lf 92368171745412)) (node (lf 133053390676114) (lf 74771354484744) (lf 133053390676114) (lf 133053390676114)) (node (lf 1135030266232520860) (lf 1098979471933669432) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3490077)) (node (node (lf 46732801187861) (lf 102266258800686) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064438813) (lf 127550328537100) (lf 33539064438813) (lf 33539064438813)) (lf 16712016101) (lf 3440993)) (node (node (lf 221199) (lf 16912449614) (lf 221199) (lf 221199)) (node (lf 5033730061) (lf 8117396136133673811988) (lf 5033730061) (lf 5033730061)) (lf 2023543) (lf 589859)) (node (node (lf 101716168335497) (lf 12818350128) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443482325) (lf 1044936275599491120) (lf 16443482325) (lf 16443482325)) (lf 139105067049149) (lf 11543085080)))) (node (node (node (node (lf 1597579) (lf 14362001432) (lf 1597579) (lf 1597579)) (node (lf 1053944578930204810) (lf 127558314950724) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16644833492) (lf 1098993765584617520) (lf 16644833492) (lf 16644833492)) (lf 2023647)) (node (node (lf 3154255887) (lf 92364211814440) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 990866690986770440) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 1044946171204288580) (lf 843877) (lf 843877)) (lf 3162419)) (node (node (lf 13745439023113) (lf 589876) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 111055641018380) (lf 1564847) (lf 1564847)) (lf 1958119) (lf 3375481)) (node (node (lf 6509830173) (lf 1117015860944044110) (lf 6509830173) (lf 6509830173)) (node (lf 6510223439) (lf 990873289130475540) (lf 6510223439) (lf 6510223439)) (lf 13872528070710259417144) (lf 1134986279256260624))) (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 747672307484426248) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057755) (lf 846777889579302968) (lf 68725987057755) (lf 68725987057755)) (lf 3219847)) (node (node (lf 44533509398537) (lf 8264961094718503436332) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638497305) (lf 747678904554258444) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258181) (lf 8560226107782356140102) (lf 7047258181) (lf 7047258181)) (lf 3195205)) (node (node (lf 12550643867) (lf 117659958689846) (lf 12550643867) (lf 12550643867)) (node (lf 117661100425350) (lf 990906273405468684) (lf 117661100425350) (lf 117661100425350)) (lf 16443662515) (lf 3441023)) (node (node (lf 125355869667460) (lf 12818350092) (lf 125355869667460) (lf 125355869667460)) (node (lf 133605092925651) (lf 909818389160558630) (lf 133605092925651) (lf 133605092925651)) (lf 9445854497302812360888) (lf 954842291477315600))) (node (node (node (lf 40133852274697) (lf 9150539909450900865052) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369121227708629008) (lf 9002677715489687502856) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709890978005) (lf 8117477220718175928376) (lf 123709890978005) (lf 123709890978005)) (lf 3375385)) (node (node (lf 14161191059) (lf 9150539918246993887276) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 93461709930508) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781959) (lf 9003056064037875679324) (lf 16577781959) (lf 16577781959)) (lf 3490133)) (node (node (lf 121508719730843) (lf 639048) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 945837291111579668) (lf 1663051) (lf 1663051)) (lf 136905641320661) (lf 11543273516)) (node (node (lf 1035927981531652230) (lf 1004411578487455764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327672045637) (lf 846770195682263082) (lf 64327672045637) (lf 64327672045637)) (lf 9298289549712696230074) (lf 1116971880478785552))) (node (node (node (lf 2885787659) (lf 9297933724652820332584) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 74774038839304) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 1044938474622844988) (lf 778331) (lf 778331)) (lf 3490079)) (node (node (lf 85771907383428) (lf 116559910174766) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570810909) (lf 846777889042399244) (lf 68723570810909) (lf 68723570810909)) (lf 1925227) (lf 3539297)) (node (node (lf 1319063) (lf 138552693194836) (lf 1319063) (lf 1319063)) (node (lf 6241787973) (lf 9002857866071852417044) (lf 6241787973) (lf 6241787973)) (lf 7986896951) (lf 14228676692)) (node (node (lf 15637881001) (lf 1004406082942500914) (lf 15637881001) (lf 15637881001)) (node (lf 1761367) (lf 108856349327408) (lf 1761367) (lf 1761367)) (lf 1153060609606975676) (lf 11677319192)))) (node (node (node (node (lf 872488965) (lf 16912449560) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 134155384815684) (lf 26941055131661) (lf 26941055131661)) (node (lf 138003542139083) (lf 6936804531906789441586) (lf 138003542139083) (lf 138003542139083)) (lf 1827007)) (node (node (lf 9731956871) (lf 9150539916047970631720) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 7674737322161552801800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 1044949469739221060) (lf 1990885) (lf 1990885)) (lf 3506485)) (node (node (lf 10330428900450345598996) (lf 14630469684) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 680003) (lf 127550328700940) (lf 680003) (lf 680003)) (lf 16040927441) (lf 3506553)) (node (node (lf 10805813393) (lf 122604673400840) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412305) (lf 828753594659766310) (lf 53331750412305) (lf 53331750412305)) (lf 16712130793) (lf 9150287701274697891856))) (node (node (node (lf 11208351879) (lf 8264961085922410414108) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 74771354189832) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389369947) (lf 891813885987291192) (lf 8389369947) (lf 8389369947)) (lf 3350935)) (node (node (lf 114909770817673) (lf 116559775957036) (lf 114909770817673) (lf 114909770817673)) (node (lf 136901614297257) (lf 81368424022028) (lf 136901614297257) (lf 136901614297257)) (node (lf 1908965) (lf 9003056051943247773766) (lf 1908965) (lf 1908965)) (lf 3424585)) (node (node (lf 14698373275) (lf 138550679928886) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 120953527566348) (lf 57729259987013) (lf 57729259987013)) (lf 16846315699) (lf 107213926793240)) (node (node (lf 30239724216359) (lf 120959097602060) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092909203) (lf 1044926380263669798) (lf 133605092909203) (lf 133605092909203)) (lf 8389615707) (lf 9664266256))) (node (node (node (lf 79791760605869319544422404) (lf 6420241649148895789096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92487031319405306755432466) (lf 7674593206973476683784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733455517) (lf 9002947957855609290808) (lf 121510733455517) (lf 121510733455517)) (lf 3490073)) (node (node (lf 14161240211) (lf 9150593961442522431532) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 93465736462348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 66527500509225) (lf 3473751)) (node (node (lf 846764701413228692) (lf 15033172040) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 119860392116362) (lf 6789203541226405904404) (lf 119860392116362) (lf 119860392116362)) (lf 136905641205973) (lf 963877534184423468)) (node (node (lf 57727649128487) (lf 1004400584578973734) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544200348022960848916) (lf 8560181056392919564330) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 114852675792889672658419804) (lf 10469212184))) (node (node (node (lf 13624270987) (lf 11274715176) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 6936804508817045258248) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827035) (lf 8117477222917199183932) (lf 1827035) (lf 1827035)) (lf 3227943)) (node (node (lf 116558702747780) (lf 136351119769646) (lf 116558702747780) (lf 116558702747780)) (node (lf 139100906021021) (lf 936849882931986444) (lf 139100906021021) (lf 139100906021021)) (lf 16040943819) (lf 3342691)) (node (node (lf 1269911) (lf 138552827412566) (lf 1269911) (lf 1269911)) (node (lf 6241787917) (lf 945837291111743508) (lf 6241787917) (lf 6241787917)) (lf 16712130775) (lf 15033172035)) (node (node (lf 1400875) (lf 1004411580903374904) (lf 1400875) (lf 1400875)) (node (lf 14430134471) (lf 120952453627952) (lf 14430134471) (lf 14430134471)) (lf 1007735) (lf 1135002771930857496))))) (node (node (node (node (node (lf 1138821) (lf 12214255640) (lf 1138821) (lf 1138821)) (node (lf 96218878664843) (lf 108864469516356) (lf 96218878664843) (lf 96218878664843)) (node (lf 15101255893) (lf 1044943972181000240) (lf 15101255893) (lf 15101255893)) (lf 2105583)) (node (node (lf 1140957195) (lf 11274928168) (lf 1140957195) (lf 1140957195)) (node (lf 11363716799950966136882) (lf 828737105475076104) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12987084341976450695200) (lf 936857579513495620) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309867)) (node (node (lf 5838675991) (lf 9150539919346505515054) (lf 5838675991) (lf 5838675991)) (node (lf 1135011022429847708) (lf 1098979471933243404) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1126030764498567338) (lf 3342697)) (node (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 7315628045) (lf 8560181044298291658772) (lf 7315628045) (lf 7315628045)) (lf 16577781943) (lf 783705503086870544))) (node (node (node (lf 4630683653) (lf 1117009263874179096) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350157) (lf 120959097733212) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191345281055680184474) (lf 891810587452407858) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034785)) (node (node (lf 1187857) (lf 9297942734051098345516) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 909801898767892488) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 1044956066809086020) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 1946378259) (lf 123151745400884) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 108858899480588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140753462165712) (lf 3416479)) (node (node (lf 352291) (lf 122604673859592) (lf 352291) (lf 352291)) (node (lf 15101206673) (lf 828753595465138214) (lf 15101206673) (lf 15101206673)) (lf 16712114409) (lf 95667175669776))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 1098953083653816328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402717) (lf 1044936275599589432) (lf 8389402717) (lf 8389402717)) (lf 3375377)) (node (node (lf 114359947894920) (lf 138550008840236) (lf 114359947894920) (lf 114359947894920)) (node (lf 16644513960) (lf 1098959680723648524) (lf 16644513960) (lf 16644513960)) (node (lf 6912794663) (lf 9003002010946742485066) (lf 6912794663) (lf 6912794663)) (lf 3440975)) (node (node (lf 85835946946058649289785356) (lf 136351925076026) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729796874309) (lf 747678909252026388) (lf 57729796874309) (lf 57729796874309)) (lf 68727597867093) (lf 774711497837576227)) (node (node (lf 100616656707719) (lf 7248535564) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 93465736511530) (lf 1744981) (lf 1744981)) (lf 16980599003) (lf 123154966773776))) (node (node (node (lf 756683911430455428) (lf 774711499716657192) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102266796662930) (lf 8560054936911655288840) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103053717661) (lf 990893080339775544) (lf 139103053717661) (lf 139103053717661)) (lf 3391773)) (node (node (lf 46731190542357) (lf 1008901980485484590) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 111055640854540) (lf 1548349) (lf 1548349)) (lf 13282196222757233557544) (lf 3318163)) (node (node (lf 270363) (lf 14630469710) (lf 270363) (lf 270363)) (node (lf 5436432397) (lf 828743699860488212) (lf 5436432397) (lf 5436432397)) (lf 1117027414004498644) (lf 1597492)) (node (node (lf 12416524455) (lf 105014769516586) (lf 12416524455) (lf 12416524455)) (node (lf 14295916693) (lf 101159633616944) (lf 14295916693) (lf 14295916693)) (lf 114852675792886373586534460) (lf 92364211552280)))) (node (node (node (node (lf 1204359) (lf 589848) (lf 1204359) (lf 1204359)) (node (lf 837765199746654346) (lf 120952655151172) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15034138836) (lf 1044946171204288560) (lf 15034138836) (lf 15034138836)) (lf 2056431)) (node (node (lf 3020038157) (lf 123156577386536) (lf 3020038157) (lf 3020038157)) (node (lf 93696104730989123407855638) (lf 846751503984590856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890896033) (lf 1098987168514752580) (lf 123709890896033) (lf 123709890896033)) (lf 3178801)) (node (node (lf 12282159239) (lf 1008906378532012084) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1044938474622779404) (lf 516143) (lf 516143)) (lf 1957999) (lf 3277173)) (node (node (lf 1318945) (lf 1008922871206674504) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 8117513229723985657876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13872528070710259515496) (lf 79170071887888))) (node (node (node (lf 2617319431) (lf 94568469331996) (lf 2617319431) (lf 2617319431)) (node (lf 12684992683) (lf 127558314983528) (lf 12684992683) (lf 12684992683)) (node (lf 1810525) (lf 990889780730953778) (lf 1810525) (lf 1810525)) (lf 2105593)) (node (node (lf 44531361882121) (lf 1135001672419278892) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772715033) (lf 1044909887589253128) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876069) (lf 1099005860212703300) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 85232590957988797898440714) (lf 12214403126) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 43435608825863) (lf 1044946171204288524) (lf 43435608825863) (lf 43435608825863)) (lf 16577896691) (lf 3359103)) (node (node (lf 15369347205) (lf 105014500835340) (lf 15369347205) (lf 15369347205)) (node (lf 50033618214931) (lf 828753598149492774) (lf 50033618214931) (lf 50033618214931)) (lf 141303956185273) (lf 9664102416))) (node (node (node (lf 13745036271621) (lf 138548935098396) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055115281) (lf 8117233999950018412552) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241820701) (lf 8560181064089500958776) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 5570453523) (lf 1135001672419442732) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 1044926379994693644) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257831) (lf 1098992666073202768) (lf 15638257831) (lf 15638257831)) (lf 3162451)) (node (node (lf 85837127663780156267462668) (lf 8265105217603160948794) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12101424440460528091144) (lf 828743699055116308) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 112434676557187077582389332) (lf 878297596391964716)) (node (node (lf 1035927981531660455) (lf 1004403881905946644) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327135158341) (lf 828755794488393770) (lf 64327135158341) (lf 64327135158341)) (lf 16846250203) (lf 1008885487811231760))) (node (node (node (lf 92368641532038) (lf 8043555127638289121320) (lf 92368641532038) (lf 92368641532038)) (node (lf 1089973376620322962) (lf 891787497708060680) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1135028616763703452) (lf 891816085010546748) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3522845)) (node (node (lf 83418980840614172431630340) (lf 8264979110216524578862) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860061) (lf 7248150540) (lf 68723570860061) (lf 68723570860061)) (lf 15638241449) (lf 3473761)) (node (node (lf 188431) (lf 119860995244116) (lf 188431) (lf 188431)) (node (lf 7315628107) (lf 828743702544842772) (lf 7315628107) (lf 7315628107)) (lf 8121147507) (lf 589891)) (node (node (lf 128105521160359) (lf 14965833776) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832803989) (lf 101162317971504) (lf 14832803989) (lf 14832803989)) (lf 141304224522429) (lf 94562832187416)))) (node (node (node (node (lf 1597587) (lf 14630469656) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422538) (lf 12818677828) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 104576584825608357357961242) (lf 120953527566384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023615)) (node (node (lf 5301739535) (lf 981877083783888936) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 1044909887320522760) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 111057922768964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326259)) (node (node (lf 31337759285257) (lf 639028) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 114354578554892) (lf 565315) (lf 565315)) (lf 1958063) (lf 3408249)) (node (node (lf 2214797329) (lf 1135030259721961550) (lf 2214797329) (lf 2214797329)) (node (lf 5436465169) (lf 9003001981259928535060) (lf 5436465169) (lf 5436465169)) (lf 13872528070710125199416) (lf 6420169578360718196752))) (node (node (node (lf 10134560903) (lf 8264925057125391384604) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 74770012012552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332555816989) (lf 7305757431078695960632) (lf 53332555816989) (lf 53332555816989)) (lf 3227907)) (node (node (lf 82209907356971112272592904) (lf 102266124582956) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279119913) (lf 81367081844748) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 8560280150977884684358) (lf 7852630117) (lf 7852630117)) (lf 3293509)) (node (node (lf 14698127515) (lf 119858981978166) (lf 14698127515) (lf 14698127515)) (node (lf 126457193447558) (lf 114356457701388) (lf 126457193447558) (lf 126457193447558)) (lf 16577880275) (lf 3506559)) (node (node (lf 15302197380) (lf 6375899148) (lf 15302197380) (lf 15302197380)) (node (lf 118211795902611) (lf 936839987327434790) (lf 118211795902611) (lf 118211795902611)) (lf 2056315) (lf 100065222246416))) (node (node (node (lf 40134926016521) (lf 9298113862040845713436) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 6789149491433807593480) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 909828287046959160) (lf 139103322218715) (lf 139103322218715)) (lf 3408153)) (node (node (lf 12013723795) (lf 9298113870836938735660) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 846770192460890124) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781927) (lf 1099005860212736104) (lf 16577781927) (lf 16577781927)) (lf 3539285)) (node (node (lf 103914654638229) (lf 14227767368) (lf 103914654638229) (lf 103914654638229)) (node (lf 6107553867) (lf 990873288056373268) (lf 6107553867) (lf 6107553867)) (lf 139104664576213) (lf 13087637548)) (node (node (lf 1384489) (lf 1004418175557320724) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 891806189405896746) (lf 51132995510293) (lf 51132995510293)) (lf 2072701) (lf 9150539902853831098384))) (node (node (node (lf 5033385995) (lf 95668786282536) (lf 5033385995) (lf 5033385995)) (node (lf 33538661834773) (lf 801715505026449416) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 103361341325372) (lf 778327) (lf 778327)) (lf 3522847)) (node (node (lf 116558702747794) (lf 117659421818926) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723570745373) (lf 101159633616908) (lf 68723570745373) (lf 68723570745373)) (lf 7315742795) (lf 3162467)) (node (node (lf 1319055) (lf 119861129461846) (lf 1319055) (lf 1319055)) (node (lf 7315529797) (lf 891794094777991188) (lf 7315529797) (lf 7315529797)) (lf 7986667575) (lf 14362894422)) (node (node (lf 15637749897) (lf 122607492431922) (lf 15637749897) (lf 15637749897)) (node (lf 12617996332616565440534) (lf 111055641018416) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1153060609606779068) (lf 95662343831576)))) (node (node (node (node (lf 1409359877) (lf 5235081240) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 1004418178912763974) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510733373595) (lf 828760192534904882) (lf 121510733373595) (lf 121510733373595)) (lf 9445859000902036996286)) (node (node (lf 11745239183) (lf 9298113868637915480104) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 8117459179931387346952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 114356457701444) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 10330428896601853558792) (lf 15033172020) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 7248314380) (lf 1630403) (lf 1630403)) (lf 17248886993) (lf 3187075)) (node (node (lf 15100813469) (lf 1004384089891045384) (lf 15100813469) (lf 15100813469)) (node (lf 6510223433) (lf 91264028901414) (lf 6510223433) (lf 6510223433)) (lf 136905775456441) (lf 6346436645261274316816))) (node (node (node (lf 13355835527) (lf 102265050841116) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 891787497707765768) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605853) (lf 909828284765208632) (lf 68725718605853) (lf 68725718605853)) (lf 3211529)) (node (node (lf 87970662170760) (lf 117659287601196) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416630952) (lf 909808493555515404) (lf 12416630952) (lf 12416630952)) (node (lf 2007269) (lf 8117504252211544850506) (lf 2007269) (lf 2007269)) (lf 3457353)) (node (node (lf 8043618171440365453450) (lf 12482838586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 127550597431308) (lf 40136939708425) (lf 40136939708425)) (lf 16309182643) (lf 286744)) (node (node (lf 56628540203047) (lf 120952655151116) (lf 56628540203047) (lf 56628540203047)) (node (lf 8929206034056162730178) (lf 1098969576329019430) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8389615675) (lf 9664315408))) (node (node (node (lf 79791760605869320014209030) (lf 774711498374479912) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816619585683) (lf 747672312182259720) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766813) (lf 8117513249515194957880) (lf 139103053766813) (lf 139103053766813)) (lf 3522841)) (node (node (lf 14161436819) (lf 9298167914032467279916) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 101158828245004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13282196222757368004680) (lf 3490135)) (node (node (lf 990879889489084564) (lf 16643981384) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128656485138570) (lf 6936777493816350752788) (lf 128656485138570) (lf 128656485138570)) (lf 139104664461525) (lf 1135014320024813612)) (node (node (lf 31338833174537) (lf 1004406082137194534) (lf 31338833174537) (lf 31338833174537)) (node (lf 12544308438262509879316) (lf 891806191956049962) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 114852675792889672658419772) (lf 1116978477548142616))) (node (node (node (lf 11476885643) (lf 100066832859176) (lf 11476885643) (lf 11476885643)) (node (lf 64325524332597) (lf 828737102790721544) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827031) (lf 909830486070214716) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 1237015) (lf 138550143057966) (lf 1237015) (lf 1237015)) (node (lf 139100905906333) (lf 945857082320945164) (lf 139100905906333) (lf 139100905906333)) (lf 16040943787) (lf 3178857)) (node (node (lf 1269903) (lf 123159932829786) (lf 1269903) (lf 1269903)) (node (lf 7315529741) (lf 990873288056537108) (lf 7315529741) (lf 7315529741)) (lf 16712130743) (lf 15033983072)) (node (node (lf 32438747504683) (lf 1004418177973239864) (lf 32438747504683) (lf 32438747504683)) (node (lf 16577650899) (lf 127550328700976) (lf 16577650899) (lf 16577650899)) (lf 974959) (lf 426008))))))
set_option maxRecDepth 524288 in
private def p23010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe37380028d931c3436446bf8e1a1afa346c70d0d191b4e38d86d28d371c6c34d46db8e361b6a35ec71b0d791c2e39387248dc71c9c37146d18e4e1b42360c7270d811a9e39386a68d331c9c34c46f78e621bda330c7310cc11b8639886e08db31cc436c46c38e621b0a352c7310d491a7e398869e8c771c2c31d46fd8e161c3a097c713025d1a4e38986928d231c8434846778e3e19da319c71f0c651b3e38f86ce8c031ccc30046fb8e6e180237cc7350c011bde3978600892f1be424b46778dee125a33ac6fd092d19ce37d849682e319d40b846718cee05c2331c67302e119863388170825f1984097463b8cc604ba001c63b000518e631c80028c6f18dc00146338c66000a333c19508e6122437587270cce04a40a587250b7e178437487310d4a09ec165c30b05950b3618582cc882f11d420b43f988ee0fe21fbc47707ed0fee23b83fa871f11e41c74d7f88e6121a241c4730905121623984849ac707a46b14d5b8622356a033c1e900cd352e1888d4a80f313ec03c4d1d86423472687c30b1a1d341e18c8d06999b11f466640fd862a03f2675c45f19d5090e18a8242884b11f4212435d86420d721adc32106b50a7e189829e85470c4c15142a586260a921dfc323077d0b9618882e485bf0c4416f42dd86220b721e0c3230781101623f8404853b0c4c14e42a186260a8219cc31f06710cde18f833686670c7c1994335863e0cd21afc32106bd0d861908360878b0c8c1e2442d88fa10b2214c47d0851109e23e8426885711f42154ce586423392249c47b092535b618f8d6c9afb12fc6904cfd862633f26bdc0c5007a07426bcc11d1aef1bb432cc71b0cb135d625185628dbf1bcc36f46a18e361a826b9c03d031935c628b8520839b07340e78005093206da388c551064e1adc3884d6f87de01c2328c6510e2135b602284d9067135ae05180a100310c9e18b83269ad3002c24f81b499bb04ec66e4d67901e24bc157888487870c8c1e14d65862a027c07e4d638052353c24c81b499470f4c6514d618c4e11146a98d5f832a1bd40a5866f8d6219ba6aec12d0b820eb420b4d5b8b920b7a245c4730915356626784f29aaf145428984ac9aab1bb438cc71b0e31354e2398195088a121a158c2b10fc60acc43f42b185760ac44034b3386d60e145994cd1972e32ac1e88cd09aa3181430685f2878714fc1e14c159aa2206a601c62b0be92d6e6018b5b07a230521e1c0df07850b8618882e080cf00a401c80668d131abc3444d5191220abc49d4d4f8072074a26bc4d709a6187a6a6c20505bd096e0d4825a9a9717241704d0b8c56342a6a4c3230785351e38286418dce19026a2c31f099a0cda6a1c4cf039d0b8e18882e29a8304d40b04d3f8a0a020c10a4d378c4615242f04add833a030a123c315048d2b5e25f81b8840701d427c80931a6e080a111c22304362b5c10f8b108437336410d8adc84472b54570822315dd2f561138bd48a37146c28c84ac8407069c03a8202965b2cb469c8b1b06d62cf269ccb2d1a720da458f4d3d869612d41934d3b83ce0a840ea4d3986de2cb65988b2d07022c5269bc6830c8902be69b8a6b015e2b7a69bc0b3016a28e269acce91a6a243415989209a6b33a43ff4d33805603d2567c1e503b62b3a698ca5f14ea07745574d2f973e07845ff4d2d862214c429a82e49a570dc41b68ca880f3069c03c82028d6f1b9c35b4d29897e158a328c6e70ca1349e2f88d2587da1592329c6af0ca5348e25084a30ba91a56076814a8b5f170c314861e8b3f167c2d7861e818f1c7c34a40c1818e05dc0604d21805606da147c30d051d18fe31f86b49a3f12f40da4263803233b413182a09a3b04dc099835c9a3711fc088801902620632345c7310d15346623984890292345e3758c0b8e4e199a2e1c5c50b8612b2595cc1306d6302a58bcb2b193e2c5c6484b2b96560db41b58b36965733041c28b2a9a2b14041ad85cb0959344e2e3845f0bed34460958418962f0dcc1b58b16999b172c1dc84289937326c64f8383166d326e1c08387162d2cd659a8ccd070a326a378c6f30de1343e2e0812d0595343618885d11a17144c30f4d0988fa0c442e9861e82cb14fc06f826a82c7058c0b981649a0f131c01983308c7f1c8431f4d058a2e1492681c62b0be5340636c87310ca933fe16a818c99fb162408982a099f716642d1861e99f3041c2b881210b2a33de32e86f30e391c061f8807081fb145c12340f7897a06ca038c0fd001203da037c071000a01ba2d6c59d0b5a187a294c3210e010a5e26781ef052e01040e945238a46181c29447018a0a020c1af46798e0219e2122c31504891a0625e84bf195d18f631e86808d731b9c35c47018e3e1bfa341c71f0d0518d631a87008cf71c8433d4cf5897a32b2120c315048133ce38f867899e31bbc326c70d0c9933be0ce815e82230434088801899db043c085801899d7171c09b84288e471a9439887228ad7018c03280188acb15ac24e856499d333a415c82ad100d33a649d82ab10352f56115821d17a9339e0ba817d02c13396099813706c1315e6728c57070a30fa672c37306da3122671c17702fe0582631c3d50792318a670c2930585337e251826103a93376305860304160b8a3e9c60b0c0604d417043a1873e0e841c987d299b700f4020818c99b308b4114822315a9) (ReplayFast.packedGroup 6 0x38ca349c49b09320cdc006835e8cfb070412986930cf91a5e1cf8db887430e8437d425b8b56159a0d4c1a90d2e19d2063c0c704b5193e319864e91d308d44744e758b660b12128c23504a139ce02d8e719a8e138a4d7c4c309c513ee4d78313062a13ec7354e6f925e0acc4af4689867e245231fc021064e18fc02d44fb83d6350a03cc4fb0d1201e2736c3e30855022604486329cd7186c30585209cd30acc4584e67800a06e24f0c31106260c5410889e1041d399636486dc9cc7041c7178e5799ee047243dce5710f535262c6892087d714cc06a83eb1a913986002800f01f10176018811700b91f3e2828083042d0e8623c809902e1072e0e583a113160e5c3e749e389b201140ea49e1894200340ea4651891a103a2a8c7c9049623f2077c0ef0ca215424d7c9e313c20e144d74e5f802603e272ec5b30585396e25d856685230d1426180310521396626683389caf21f415787fe9cab00a4729c4bf036d394600481b69c9f0c2c2df86f69c9b2454175893e877b128c19b83bd080914f631784f10a4114e629e85389c9716fc2f14e49891a0ea2723c08d03260532249c63103420e9c2494e458ae2163a6e6c0991b99390e30286130a4139062b8810707f538fe21a85bd0c4a06546e182f51c1138f60cd80971c22122a71dc13d0ba610a2705c6251c1538e60cc8055074a35da71bc09b013a006265fc43306ae0e5465f4de583360e746f24dbf85ee07fc6df4d93889605321fcc1070ae20fe2354c6a10d51301e603833f17fd342e68585e68deb0bbc6c946a3891638d435186f49b03065409584371b0235fa716c2b31c5938d615981050ae60972719c113080934462de8d109c6306640904e2f8ae21642716c1051c4d037659686f319260e1466240d981ba03640c64e2b8766104a42dc447089210cc42d4857888e112422088569c53001c006806c9c4f189c6dbc1991b6d389627785229c470c4409a818c9c4311642494e1f826a0b8a70ec6030a49380e3e4839d12d51f360848e028cc7084c03d80c283970e541d1839f0f99046609a8d4a8147028c0e58246815704a418581930156051c05480ad0cc6196408c40ab8cd2199432c86610156046270dc02f0385386602a81209c2f140c10a4e1581ca06440a54e138b7a178a708c38d1c1f1b243774131826203cc0af4d0f84b2343a706c0d304cd382e6bf8e099a161782482c097012a2412688c6251a21381e685830c9c0b0c8c19084269c0715dc1474e01801e03d2695cd2b028d36ee6dd86c69bff19c4366426384c612b26fec6050c0e368a6fdc72d0299364e09485bf1b2605326dac1231b6a02da333c44b0ccd37e618586a50cc20b2c07f82570541125e31a84969b47071412381850545038e0718da29bef01240dd84db03f537d62e8820d05c5372e1888dca9be7342c6bf4df1981605326f7c0d301f12cae5958bf89bdb126c25385669bd712fc0d94de9836206cc0038de78936084a6edc20b1bb5379604b80b89bc707dc2914d898c5a36226f0c62b1a09377e3078d969bbb1b64374848a9bb7097c00c4dd9897a13ca099c131026615aa166c1290599375e098813300310b3617782cc8dc71b8c3624d77891635dc0914dd595d62b8c1b48ae69ba70db46004dd18b02187a6e7c3571b9b14441c64dcb8b9a0b8429cc5390c3d080628882009b9300ac0dc4dc1826a3702606cc0d07060dc45fb4c0d97fa0db46064dc78ba20b8a6e2c5c708ae17da6cec2ef1b39370e2258625061937061028d970c1e0b8a6dfc129059b16fc16646bf8d7e1bba6dec1c50546061407e4dbb8db60fea378c72b0de2120a6dcc19b00aa36de2458d770241146612082470a3208526dac6590c9536ce094814d1b63302c37584849b5f1a2c3234dad864a0d5c64845c18b8236ae1ab84189b5333b41514da781320e3a6d2c5d30859368e093814a9b4310b421583b308e1367e195857702120fea6cec129089606543758c0b011a05326cdc00904d509962e682649b3302740624265827209941724d97840a09126cac6690cb204726c9c5e30e5b19bc3964d9184be0a7256ec09f15b9363e01c81d09b1b1894223850b1a2334441864d8b899e07426c4c19f08ca124a6c3c1370855361609e83009b0700a40db4d819a2e05326aec09f1a29353625d84f29a7b04a40a64d3b86ee2b8a69cc029182934ae605865699670e4c1ab832b196501ae01a806a9a33027c1028d158a2e0912688c5e31a171c2c37546898d1219d264dc02b182b12f40db4bc597de2f9c1c28ade806b00d401b818c966b000c339471189721c4239bc5bd06611cd601481b08e67112c6bf4731879e2d42397ca3714ea0894530472795da30641128bc48e4b145c121472181be14fc136471f9a760742131c31304c51c6e0ca8d18840708941014713885e34e210dc2270435121e31384868e1f326c59a470d88ea3572379c3731a551b9e0108d3c8dab171468546b1862a3532244c2b118290cc623a8d10846f0c8468a4201861e08da0d3c1a704010c36239848885230c64198425d861a0a420e1c1a5038507060d281c084730c3c11c41a9835209721d8c31d0761106623a8418871b11e41c646718d6219c2351c6b10d45197e358865e82e31bcc0b846cb8de61b52336c6f30cd91abe37986ca8cbb1bcc32e46438d5e190a34bc6af0d2d)) (q (ReplayFast.packedGroup 6 0x19c6366812b0ce1357e6af830c8c87345c6bf429180620a44321805a9e8b177c2fe85909e871ae473e4f4181ca1f7a79dc64d016d36ee6dd838e9a03041c69e8d01024134f60838f3a8e3705ac38d42ed832a0bb469e4f3f857221f279ec6270d453cee195857107f51a8e0cc86a29a570644695811c9e730c9422780e716fd3cde072814e9e6b04bc0c64f338062351c4d742d98c36186430982a505b20632499cd771b6e0414083890d126a03ac20489328b2b15cc15985949e6311342f340db81b60632797ccf702413bf677e8c6a9e5b14a4795cc57160a2bdc1b58afa9e533ca461f8c4906de3112794cf2918ae2c12794c385165938ae71584149e4f189c0908cf70b213c9608982a29e470cfc5934f218a8e165a65dcb3f148a0d145934cad955e32b419f8cba9e3f183c30382fd0bed33c60cd848b19e202da73ec4c71cf937ee06d82d09907101c45e4c81825637ec709416799061234640414f829e059c0a841698c4e35da091c5970e3a197408fc12302d2047a78ec16b029539fe2258dc31a2e05425d6c6250ccd1ee620a841307c6101209cc1390ad51eb63f1887f055621f23c9c7930f160acc15c87ac8f271ee449082ab0f252ac6583822b18d92a960228a9c94af2a9454281dd14ad2a960f281db17592a6e6358a870696312201bc0370809235e0f987348cf301140e841c1898a070433c84e28c6f183c30388d68a33152473f848a82e31524717412f82fe146412040e9954a2ac419e8a9a80971524311809708f2065c2c8871d0e2a197435781711c9e1bdc08e8121071a032403b85bd01ca03a4025812f0c6d0b46168826c9e37121475f8f1a8d4306642b981050c4e122c37686590d421c64147811d04f6164278dc6ed0dd61964605811d02d604140a5883a9e33188c2a485909e2f00e401b82a49e2b189c789c19909153c4621785f29e1f01644324f0d8d5e1c72683c1051b6d1ae633f86b91a0d3c2e24685f29e133aec1844f07808a0cda665c00719953c164348f0510cd1afe35f848a8a330b5403f85189e0b0cac4364f0390ca016445c4f018c4e3bb277ecefd188d3bfe15d88649dfb0e145814efb832a3bb277ccd7909153bde19583fa9deb04740b581469de7061405f4c8d868a0d2c6464d479a8e016a46bc4610be5235645688d70a922352778c43d198b0d5c6624eef9152153445e4d3183ca34c2776ce9709153bae4628ee991520ae43f6483181d620c2773c3ed08293a36746848a9dcb15cc2ca4e8d8dda15cc7464ee3827a10b2770c03b1a893b7e6aa848a9dbb231443282bb0fd93b6e2a488a89db3238c17988fe9daf22a476ac8b705d6231a586cb0d06d62c22588cb1118ed193e32780f099970034034417382e605fc05f4c7f9962332c1b68b4296232c441b68c7e9da706740ae4ed1820e36da767c03b066d3b3601581b09d97027c75bc19d017d0c6e03f821280f30c6c03c4d77833235da70ec60f1c393a063118e809a2310d46884e3d873a38f26c9c1951b25199e1758666886f10dc75b4dcf8132373a6e0c2f91b81170609685c0890f11cc24341a7844a069a548c10f152131c62c48c709b7307846dc4e21833e38826e1c1951b851b9e18b86e6996b00a465a4ceb88fa33aa764c17302fe030a763c3031d8b0c2409a82e49d87002c6ab41a780ea13e40d340fb8056056c07d4ec18992132c30f4d3988ba34e2147c573051d38ce1868e0f071d34e61d98c9c996b07dc68f4c9d826e10a2645c059055e38c2643c6130c1e15046ab433580860cd2554c17d02ea057a1dec00f021a0ef2550c4fd06c12a762688336952700fc0c64a91838e0a8a1a6c969073625721a3c19d013a06321a0c34d06822a841a28a9c86830d341a38a9306822a5a1a6ca9115420d3454e4a91868e2a421a6caa1069a321a54eca9d19392a861a4834b067e32d254ec34d0686322a1a3c34715520cf454e4347868e0cec5504bbb86960cfc5dd4c7d83ee34e2639c53904d931c61f28e3290ab21541c0836b18f92156639836f18e11f7e3ef80eb10a93afe75f8ec1123203944094ec181da039c3ff4ebf8fba20e407588449d7b1414041845f06c13aee303860f0be53ae60d083a70185125e1a9834f0986125a75bc12b1d653ad60ca814a9d6706540a64ddd8c4e38ba1fcc627033237741fc4eb18a6a158a757c22f04893ab63138d8084b712fc12d405d803e01726a4c2811a913aae007826a9d4700a475146bb89b63a72321c6430d753aa60ad807089c309ac1724497892e1382753c2350cf90fa600980fa8383131401781e103810f061f483c09d4b0cf41934dff9bfe0e32751c03900d93a8625f8e9f805206e250ac58f0e321be24e1c9c314293a7630c86090a413a6e23d847f081d3a660cc86271afe3a5e6aa85949d2b0aec67c4e93894609aa748c2e5060939ee0418e7a9d1f14d41364e8d8e321652745c2a5058528be23d847f0825080604c82009387270c1c28a2e9d130bfc2fb43c188fe11f41e04e8781a634ca742c15d08d50f0606a83c09bab162c2094c0d8c4a179a5a9cc0d1ba92d4655b8b5306da2d42741c4470b2235546bf4e8188e6110c2a384871cff35542c84e7d80660702212c5c7084939ee28283609cf310542be862f0c3d39de234813708e1386e09b842c8afb10542be840e9b73131470d46fb8b12) (q (ReplayFast.packedGroup 6 0x1c742de86df12fe34f469c89789e433c1428b88fa9e0b0e44197860f0a1e18940cc850b088e0c3437486eb0d861c2c7828f2112be25ac04c8dcd1b9e38cc1aa8981065625ec4908f3785e6179c725854d128e3cdc4b94f21865e3c141c886250332111c18686eb0e161b0437486c30dda1b6c3078f5f1e42142c48b8d3d1b9a373c48d8355123a3d1411382f71ef220e469c89189e8b3cc4725891912223cde1d98ee29e433d7c48a4f05865e145c47e83910c4a0664223830d0dd61c2c28b87fb9ebe238a378c4470c4a1fec3788f5e9ddf024479b4eb58a923d12158c32f0a2e0ac46ddc7e304921fd2158c391065e145c30782b1119236ec12488fb0332189428580590bae3b64471865f1a220ad475a854d11f2177441a88f5020e34e447b4dbb9b76223a741c345067e33d26ddc1990c4a143c43b888710fa0264285844705e638cc32f832b0a9a222c20488888aef0cac2bb8dba9ccb39941c74cd387c610b2635c0911a150ac628e8391065e145c15888d19122092447e42b19192143c309862305620aec26e824900b223ec4798e270332142c223816f01fe38cc7a78cd2856323243118c6b11a20ac2635ce831192188c43b8887111e02640cc850b088e38cc635833d18913bb679f888f10fa0bcc76dc5491ea93a0e4648623058a234643b8887111e02640cc84471afe38cc37483290d86373c446832b0b76222a464c885049223c242fc4130b7735ec20a432f8c9616ec1d3832e837f06fc3f745bb8b760cbe19788c509da148a2ddc32f0a2e14742dd885f0fd921ae1d586fa90bf181c30988c510be0a9c15e88b911860e44312819909161ba436186ed0db6143c45d88a5115222c404c8d9f071e22fc7b98409117916ee3f6851d065e231430386130b76217e25f85b48b77145c45c851d07220a9c16385bb00b2230c3128db7020e12fc0d8800500522a7407488bf08123bba3f8cbbb177117763128db68b77143c42e88690bba02643f884090b751fc642e886910e23c1404c8625033238ca2eec44710e116ee438885f10d618940cc8f731c650cbe3258f2109de0cbc2b7c3a70a4506fe1c987f0835316ec0df81a889f323241cf839311a10cbe79084ef0a463ba476d85170c960e4445c8f2103ae029c257850f0c461fb445d88a50ea61d5412a88c31dda026434781990916111c1458e3319e63a0c37486eb065e0cb42fe856f0d161c2c0e186770bba13e411c4eed8c461fb445d88a511863bb445848c991960e544644eed8332111c04c8e2d0ae638cc1a28eec9e433c847b7c4bd0a453c8632583a71e413d8e45d8393117122b62a4854711593c8631188650fda230c45d82bb03323c0c45c8d0109ba0e6445f848b1c5a389c77686ed0dd222c40b585fd0d7a1c6437083511e420ca445e86fb07560ecc4608435082d3d5631184470332382c2fe8e829af70ecc37d4c938c46197a606cd8f1af5197e22381991819192e7aa84ef1ede192c649865f0c1e181c3e58f770f91197e649865f0c963dbc3e4850b081a1ebc3de87c10a9a0c947b14c939ef6192c7aa84ef1ede1f2c64985229ef73d54325878b0cbe13bc3de850b097e1ebc15c854918da3d8c66b81f306962aca7b3c48d19513d8e25f8cb09e63188c2a38f309b0b024417b80e71ec5324e30786071ecd197e3d1864b9ede145c32f824b0fea3614471464991e2015405b864b0c921b6c3608d3d11ee324c7bcc44d064a0e2a6c2c517011e23cc1cb8097032e183c303850f1ef223fc4788055016e191c361838d06aa0d5c47c84571b0e10ac6c285f69ef3145c04788f3072e025c0cb8f7911fa103447888f500aa03ac2a6844d064a02dc1f086d10c913de60cb82b90a9223c402a8d011eea23dc649c40711e9320e54a8ccb06be320a32fcf5509de3dbc3f6865f1151320e6548b2d06e6324a32fc1970c1e181c64188c511720154206865f118e3dde2ac8f0b0a45197e45e832501d63bbc22683e10dae102c32f88bf020e046a641c517117622940cb82b911723dac64188c706e222f432dc55f0c6d0dc602a82b9072e025c0cb80eb0a960c9408f86550cae196c36186d10c9a37341f08371016d320e02a82b90a92320c7bac0eb089a0c9408f83e10da2195a340c3950f7d05a6075819905723d742a581690dd21b0c340838e9ee70664312848b0dda1b4c07584430a9a35dc19f83e09ee3092c4714f6f9eaa13bc6954f6d81d60f7a6c3c45f1b0d3dae45c88bf1ed301546804f67897e3c2a72bce570b213d9604880e51ec536d604884490e3534ae1d4852282db36d417880e502da05bc6954f638a16114c7b0c14f0e5a179a685c0e51a153d7e31382f30a16152422385e69e8f0ae43138f468d030cfc1a286809b6b065c04580e51b693d76313848a9eb7111c7038d369eb335e42424e7f81ca065c17a8e7f1eaf02b475a471b81ca0ae4313871b1df13d5628b8f539ea63d543d182490f4d3d563d08f539ea6093c12688a49ea7219412588769ea3044c1524f4f86521ee20b4c39902d13ad607282f51b86112c37686eb0cb2302c08d816b1d693d3622482f101ca3d2e0488db102a13d262158df3885a0f8c2384d0b85ea39fa606cdf3181920c631385490896370c17a8d0a905b3d24418882c9e93039407388ac9e8f0bc4366c19909161bac60580e51df235dc0b580ad028d) (ReplayFast.packedGroup 6 0xbf41ad88170422202c13488da91b3204c22087dd1d7e06547a546778a2e05a43fa42b182d20ac440e43dd8fda05a6325860f0c0e05a446c84ef0a460e441d383dd0cee25bc2af85f50be60b9c217845b08ce25944b4897f1096373c0c88b4d812204ac6f886c492cb10bc0cc848508ce116c21782e70dd21bac3618c0b169a373c4b28842969b0b9c4248eef123925be1ee86770c9605a446c84ef0a460e9c28b849b0c1e181c309896f12e225ec2fa85f305ce10bc20a85b5123e3aa415382bd01d624e40828b4d08be212c0c88d951ddd2d364b4835b08d625fc17e8357042225140ff8b4c92df35ec1ee86770c9605a446c84ef0a460e9c1c8860f0c0e184c0cc897b0bea17cc173842f090a1ba437586c3181610542da8ea912de0a9c15e83251e36117c67a80eb122e373c48e496f885e258c48c8dcf1dde25bc22f88449af70f7433b864b02d223642778523074e0e44307860712ae25544ae8441033212144bd86e90dd617d43618c0b05ce37346e7835512b6361c42080e70122053a33bc3dd0c9605a446c84ef0a460e9c1c885170c1e181c33b855f0bea17cc173842f08b6119c47d88f9106a066421bc437090919de325816911b213bc29183a70cee25ee2ac84148cef145c32588d909de148c47a83a711f611040cc83910c0e184c20a85b511c60a9c15e80eb12f623aa21bc6eb0122302c21b43dd8c9605a446c84ef0a460e9c1c881d7014e145c45284af0c1e181c45c88bb04aa230c347819907ba22f42af85f3085e116c790848487bb06643aa87530c1e143c2208325090a1bb437486d30d86373c6d38dcd11820cb41aa83591b0e19dc41780e707ba14b41f04bcd80f6084a46cc64b179a23646bd8249110e145c46481690bbe0e640cc82490c1e181c6c688890abe17cc217845b090a39b44464d8d873206641248441064a121437486eb0d86302c3608dcf1b9a22341aa8d871056039c048838b0452053a6bdc1690c96126c45c8d7b09260e9c32d845706b63d8c45d88bd1b5a23026bdc8b9118622ec1cc88d91b1a13b40b4860f0c0e12ec2f9842f118a3bfc6bd845b1e09363646c81690c1e181c29183911b1a157c2f9842f08b6230c0cc848511763c8673688c09e0b2314781c8c3117623040cc8e839eba39b67078dce9b1b05a429183910c1e181c30984150ab217cc2da842f054e35ee46188bd1e06066424286ed0cb2047c07588a891b3192c46c8bcd874e3dba46cc51702d22364464849b0c1e181c2ef8bcd097613b428e85f3082a116c1ad839f162d2f3628b816911b223242ef81990c1e181c28786130a460e445e685590be616d421782a7090a21dc47986ed0dd2016432c86c31c62047c0b78107071a23dc1aa8357081223e46c38ebe979b145c0b488d90a460e442ef81990c1e181c4688f5d0dd6302c20a855f0bea17cc173845b08ce23e441a8965812210da46cc517114905a6158864b0a2e181c3098bcd09de148c1c883a712ca25b44c38961013206640b4892311b225d422080eb097e16d415382bd1eb2041449e48d98c0e143c309855d11b105a6325851705622f342778523074e0e444b28987033225b404c89610a1e26247ae86ed0dd21b6c3618d3d1b9e369c4be89830652248c15c86a102d224f46bd897492cb145c47f48d98b6a0af4204893d12ca25f2469c8cf11a60e4c46c8414979b231c47f8249112526361cf8395131923862e088df8dc6373a46dc1ff04b20d5c5e648d98c1e143c30988e111be234c313819909161bb437486db0d8634f46e78da71b9a236446d832906aa0ecc216817d0809322e0828c8a99eb2e0c1158abc996706644bdc1051eb115de04c8109821215da158c4bd05610e86311830f1082256c4ac8955032211d42de812b020e15c41d04907880e1154199835b11e623c447b8cb311f10ac6325856f0561239647289070a9a24824b2c1050aed23962a4854711c924ce7128dba8d971c2c362465f872a0e7c40f45df91f6092444742b185623dba24bc395073e25521fdcf3712f50cbe1ca8e3285630cbc28b83910562206431283fb0fea203c40887ff0a16111c17984830a1e1ba437586c30e16369c24b832b1026102440a43fb85620e4419786251036111c24186eb0e163d7c3ff42b1856214741c8832f0a2e181c28786130bbe0fec47d895d12d2247c285809905e61b2c2fc8933089a0c94075854d0cbe1792365c91f0c0e143c30986cb126725c42ae84090b6a25e415e81070aee24e2365c44d064a03ac2a684970cbf0f84365872a892f11342a685e687f7162c0eb84af0a1e18940cc865f0a16111c18686ed0dd21bac35e86c30d820fec48b87630eca24546e68da706b20cac48d840912320c947bc82271b1a16e424b834519e90fee3128199088e0c34375870b0dd21b0c37686db0a16183c303850f0c260bcc6c68d110bce392c2fe85430a9a16d415382bd1cda24cc6d3893112c6041420483fb12c924ce74189329cdb25544ad893f12ae373409e83551b3f39b4216465f8332189428b88f109161bb436d88e30a16189428b86070c260bcc32f88f30a8615342da88f5057a10244758d9f11ed177e78289851e0a247c782832f1e42257428589690c460e4430782f30a923d9442584150bbe1ca439586db0d5e34f46e789790dbf34e44bf45df8a920ae43118eb50bbe)))) (q (q (ReplayFast.packedGroup 6 0x25943de88af1e3e14d429984110f821eec2ad872d064a07fc1618bce886318dc07282f1028201c43e0854b0122113c55d8ac11a4e2b1a20cc1690236092c39d8d570f7e02647a981d70f5e1efc28787b10f36106445787c088330ae40cc86270a9603ac5b487c31ef21f1421884870dda1ba432c86d30e321b0c370811d023e0f842c8859302d600842fe834b052210641b1838e8f630ae431382f101ca3d123cec79d0fae1f5466687d08f331e643da87b3199a1ec267acec3037124ce07281910c4615244994541877615020a5c5bd087e04ac0a54c9f81ca164438b869905110f762a4862707b92f5622586271d5a08ac70940b5820a15cc0cc85490d4202d479346438896190c6c944458c4e111256dc21f15b5156e27f8210888b0664222855b01ce354c6bc822716e71bac0b58c0b02912da60838571057237da3afc44d064a327a3adc2f30f5d1d662a3891882db151c6c2408b80aa022c0b6474f8c46064407385471265165e2cb84048e7b155c20a46af97aa088a2adcd7902d6156a2b7c45d1cd1156e0738d6087ef0acc35141a99eba15c474b411b8352046c20688c302d206a43ae811b09e2145428985170c0e143c309856f0b6a10242aa855b0e9e1cf43ad83f70eb21d7c0cc8625114d15be28785170eba06a408d82bd08121aba08dc1a90eba13c45b4811b0ade2dcc2074ccd87262dea5b9c40b1185046e5b485170352143c3f688bd118622e420588bf114a22ec3d1839b032e015408d4b6982d206a43ae87ed0a2614545b98481081e2e3445e8d9516d12e363098a9119fa044c54e8d7b08092dce3f682a7057a22f45b4c199117622c445488b9020a03ac1cc84411eb11d760b481b28eb31d64256474f8eba355a1fbc74f1aad0d3e0958dfe82370cac0838da70d8e196435e86db02360d3c1e883f6914f0e6419588a709151abe45d88b907321aba453ce0f1b4d1bde04c839902111abe45288bb117e15dc458467783360e7424541a98fda231445381a90cee101c2318ee909261e8c0cb8f6b117519de77488a703521bdc1d3849308ca148c26d851708b219dc2c9871d0d5e229445d87511ec63732396c61302261bec78382a48353229c0d48ee9105e05a439687571aae18de2ab86368e5b231c3118191115203942a48f4e835320bc41680711dd206a445385130e5a0b0c37b849308ae0d6c5b4875191760d5c460472d80e206a4453851702d21bdc416849308ae22f4289835b0c1e1d5c45d88a91182355c2a583571daa2e3467a8b728def22f428b88a5117622a43d18371117106a628a85130a2e05a43078ee9061201c441685650cee2dd45b88ed705860c6c3a88ea90ebd049e2b98105061e188c0c8869f0cc21bdc71a828f024e06a20a5c14b0e5a34da499c1050ae6395a453c7ed118a229c46148d388b63332453c8d3114e3ba428b8169114a1d5c4548d57117636ac45e8f0319d624ca6d5c6270332152c0758e63117e3de446084311afe1bb437486590e321b8408e859102d617f46d54f79877633aa7bbc3951b9d3c6e0da802901813c0e45d83b9126724cc78148d39dd23c6c4694f6f8aae17d278dcee90c4e145c0b4860f0eae22a441785131aae03947a28ed585ce0ba418d88b6914f230c77488a711a722ec45488b112661a82453c5171daa234c4534ed59e36145c0b488a91ede3b5476d4f6f9ede0b9c76d4f7385420a7c08781d09e37231c0cc8f1a8637098416f831b05c13c6e31388a91e4220ba6d8c1990c1e181c1c885f3085e36c478d4f658c4a03947b240c5830a03127b4c18501853556307861304c23da4152475f8ebe12b2351c1991eba35543514f6f8a26183c09a8e1f05c2084c1308f6e8d47189c3514f6f802a355a7b3c623032a3c825bdc0e7064a3ce42468b7a993f3d9c64f469582520ba434a4f6982fa0b92457c60f0c0e119c456c5570be519de4568677115d3d962258f1c9e9f101c73188be9e9735542c94f4588923c7279bc60f0c0e17d2790c2f51e413c760c88d7f0dda1bac32c8c0b1e3a0472790c44b0a920f761ee8d7e9e370664072814b02d63d62785c12508593c1671b818c9dff0cdc37d4eef98ba12346344b6b96da12345b54ee5832e3da26f8c1131be21bea754c2f5105d39a61dc8c9c9c0f03b40468ac68ea31d442564df781d6152c72b4df18a7e0a926d6c323063e10126cac8b1055622a26c6ce69118935ee191853f0959150613385408d471a8c7168df71dc91cf639e84ac8eb71d6c2564d798332039c6bc8d528b2f0ed420a45938b2e17ec2c94cf58be21592472c8e511fd2d36478824b0f7925ee47a8249111125be3e3824b11f52596303860f1e150fee312844711aa142c307850f0dd21bac361870b1b9a369c6e7835506560fec4c048d58c4a2352499c3991171236e4648399110d03ee06983ef01f52366313819b11fe111c7038f5e91ab111c241489f8a96152444f46778a962352325c4470abf189c2a4848307bb1bb437587190e161644158c5fd1a6d05a628b860f0c0e05a41ee82b10c96196c2af85f50be60b9c217845b08ce206432f87f510221f7440b8dcf032a2d3221bc195086d192e32583dd02d2145c33b83a7126519de15883dd02d2145c24e849b0c1e181c3098dbb103213bc29183910cee20444bd85f50be60b9c20a85b5057a1ffc40388d908be) (q (ReplayFast.packedGroup 6 0x1d0c3fa88110ffe1f746ab82f1032a0244224830d0dd21bac3618c0b1b9e3acc0a78817024a234c75f408b8a2e144c0458169049206742c8851d037237240038065042605cc243815e8493145c08d80e702d2022c28985571032197c40d85150a1e05b41538d35171a09243f986f10ff90ee61c988108493189c40887dd101e20540ca88a682db1ffc40e8f670fb9049e1958e651ded039e08d851701ce23441dc80e702d2049c3c08d57115e0ee409382490115049e073892101160ee408d816d12d626244af86810662049c1fd89848bbf022c0b48557874e16421dcc0e70236145c46880e712420ee408d808b0c86177a133c2670aae321c1f18eba8c8710c44268127130a06447a645df81ce248408d808b02d221344c48191024e16441d38c6b13090ee6073811b0a2e0ee432188d08773198c045412792d60e4c4af40e7824e039c1dc8169115e33d21dcc08b024e039c124c4410829039e04586f50722049c0738431023605b41248517077220ac2ef887d032236d21dcc51d0116144c28b81690c1e181c0dc8005000e019476181730426155c2fa830107720b9237ac08b024e039c218811b02da092428b86431056177c0c888db0122112438d887c8d5b125c4b4839312b9111616181ed0df6044c6bd82a4876b145441c87450742212c15c86a11aae20ec1da8efe81cf049c08d816d0492022c28b868112f620ac44380e70bbe3cfc22240e781ce0644124849308ae10bc446809102560d5c0a486650d8637341c988c88d03022c3218663874e10521a7c1a10a2a184c75c8ec90182061404d8ecf069d192642183951095190e0b4808b0b2306e403280c08743210c1c98840869f10141918590824f05b404581690c1e049c1a783a10f0625b44278d57066215bc4c38983033226347414637892e1dfa2c8c61b0c32184c6ab8111077a3c121d0c08b069e05a408d81270742067428985170b2218dc1088213026a350400a815f059e0fc41f38c868c6f1abc18181351b92057a2c8c08b069e046c0b68249024e0e8419881671dda147428981690116067428b84870422084c09a801507de1514167815c8a8b0fb41f18c86890f046c357808b0a2e05a4307815506060b940dc800500ca3b0c1dcccdf03f6098416143a18a260e84425883905e60ae476d43a190860e9c2498455108221241ad850b06ae0e4c660434f81161054176c3a702cf148c63e80c0824f05b40458127092610bc1768455080e064408d830f0a1e121c0b3896d12fa25844c1847901320e4c1ab8107069d059e0c881410236143c31183a10122142c640896707260c240b3431b81ca052a176c1410236121c176897501ce25d449183090aca01c42a58b7485db046c24381410612159475f807116ea15243ac412783220504289811b02d2183c20a8127130e1dfc31184531aae024428586f5128a0bb41dc813d085a14a418482e285db25a4236897f06b63312093c11b0322049c4b683950122112438d8922824f189c23981690236145c0b6848703220504289860f0a1e0bb42258d7f0dd21bac3858bd50c6e355c29585911eca1d941848763122e24447aa809906361514093890c8b23183c31b8d570a260ae42c8463786460c843bc8ee30ed516461848d3506362442243c2f108a30bdc4914439872a1212198c463092505b628b88fd02da022c28b8331106a10e447d844188ca124a21cc1690ec2355c21c88af11e910e60cc88f3072a3d7437687190da6196422088e3057203ac2a5811f0b260f841a588f08863118424943318322046c4798091086223ec249842f08c2115c47a88f901ce04ac1ab81490cca1b8419885f90bfa238c15c82f10a96327a218c09111e606441ca84490e36238a0b6c51702da23f21c4c1751ed105b628b88ff0a2605b404585170236181c1c488f311f620d40d083a70a163884331835b11f20d5c5f0821d16610e260b68517023610c40cc811b02d2183c3b088f3106a355c1ca84470a1615bc7ae88f90dd60d5c68886c1044e0e22218c8e50a163b64649416d8a2614540458517023610c447d88ff09260e9c48388f50c4605b2218c51711fe189c0c8811b02d2183c17b844b1afe1bac360870b17aa23e43b088f31aae0e542858091071210e4321835507723c2a045c5170236022c20c42ed889636fc21886ad045619b417644198f16092c3fa408b8a2e022c20c443185ee36fc3918e4a8833046c0b485510832092c21887c70e76355c3e587bf0a26183c28587bd072611443cd84870ebe1f02243c7bf0ade118c3e2835b1de11146285809108a62cf42468b36886305a408d824b0e76355c30781990f961efc340850b1eba1ba437586c30e16373c6e687c506aa10c43cd856f0eb63cc43e044318a16111c31182f70122190c7988125167a334c3e044198f4e046c2a88419086223ea21cc8ff11ca23d407384511ec110c6479809711fe065c1cb850b011e192220cc11b0aa223cc1ce88d911c5022e28b811b02d2154420c8431011625bc47186270a1e23cc71e8355073a183c7a388351b0e0d5c47c408b91c61d846ab86130c36186436a808b106a11946c4896511e222bc299805511ea33ac19288f90872320a045c8f3072e0ae404588f08863106428b87a68833046c28b855102d2092c20c87c70f5e1cec6ab8515057210c43cd84651b12) (ReplayFast.packedGroup 6 0x2243078cc1198a234437a87330dde19343758c0b0dd2112c3138c231e420c3c04a8917073a38f41aa81151e3a3afc0468e470de204946cf4143922a02340b7411588e6023405b8b730286045433041458c4e05bc0a28e388d470b0c351890c8e9f143c26d84ef0e9e1f6408985968deb189c6418923109e039471c86f4998b2344490881b109a26247018f571a1533063e387630f361f2c3e48f670f5d31ae02a811e8f2b041c7978e2e8f230fbc20a47338c461cca3c4c2e905d6213a3c3c7950f0e1e3c3c8878910ab10f44704729922e2454772891a8e2f152431182890d361a64394871710aa3ad2383c96d11fe0e5c63546538ca61c1a481c097012a240a65cc843106a065c420805506e234044228407108d32de22989868637261c48f86230a920bd4072831b02a2398c33689790e56368469b813d0b7e251232dc4610cb604346ab4cab891a148a64fcca1091a32aa158c2b11e31324e0c8879a8e2b1c5478c4c83903a0ae44914c81907236744884c6b92da373c4c14c3b8d86038c49189110652393c37d8571123524de0898ced0eee1d946ee493191d624c46e789369847189c41a88ff1e42238a60ec54905d63d525f0c7a70f7e373c3e249738c36186446c8d7303a90f7e0cc8625088e23f44b5830d0dda1ba436986c31b9e260409b842d08560eac22e897301d615341ef4b73833212145b98f588353189c0d4465f92be197c4074b6981be0f12456c4570be51f6648f891511c6246c48b86270336229a3b1c7af0f920ae43c5474f922e247c4868627073a066c74644c9899213bc2898b8c8e5b15242a587d88d7f189c1cc8efa8cfb1edc3e587c10e9e1e6a1d2c19101ca3bd20b7c62700aa0e9434b816f19e1197e15c8914869f0b0c30988af19da0984371410d8c1e181c4564089811204341a7865f06610d3e1a7808b021a02240318a9d08261d8c0ce8063153a144c03280bb035a165c0be861b0c1e10543898d39045e0d6c04287431a350d3e045810d01120d3c33e81130d7d0d3e032867d069e018c54e872d0ec738941c485968e5b06740318a9d00ca012405d81ad0b2e05f420a85130c36183c69c835b0e2608bc0428d1b0e5a1e02389c16107de057233ec41306630cc4208465f80ca0d3e1d38e25069d04360868089074e378a1dac65f10460e4c4124127813215c4093416d813208e2086c089021a018c54e85130a2a05b4133c1ad011505b62098613088a2e32086cd35076a20640458089076a018c54e816d035a104c20a87630ab604343a18266876b34d4389808900921cb404580890e2619f4291804900c60e440d68d57153a184c5b48413082a1d641de83b501fe099c7138939130e24cc48f4bd58c46261a5b4c60f046214a40f98413082a1d64200855b02fa10b42368f288e5b1ab43b48e2d0efd1c4e044808b1a6a1e0433e85230e260b9c0d68d571242148c4c2884d0e5a1cf46d84713846214a40f989210722261449d884d033204140728c570e263d6233ec063153a147427783890ec50b4630d86190c260a940c680d705a1036e019867c81af186c30c80d701b52d96307860705fe17dc2fa84670acd1afe30986be931b183c30384651d1125ee12c8c1e827304ec09c49078c1e181c2fa85f708c2159a35fc1f30d7d163e46887dd103a1f5c2a4844b0b1e17f470541ed854207b415248e580fe22ba46dcee70bed1afe0f482a286a31afc1a847df854e1ed212dc60f0c0e17d42fb83ed04b51f563ea87de91b3010407348d385723d9a468c19503321f720f7c1ef1d1522be27f8216911b1344199484982ea3bca04ec09d021e011a413ce8b03f509de13b8c228ffb30ec5b2827b18391fce01f80be8faf1ffc3ee82f510391f567a080ed104d1f4630786071edd0c6e48f89871096206418d897e8f6b34d43d982639522098a3d9c7670f020ae43a147b18ee20e4c3b947658ece1e042a4878287730ee440747638b2e104a062c1750189165e30984050b2e0c8c6ab416d82da206a3adc8190322212a396c921109a3d944c446e38586063e0f382a48113022c06083a702e6029c30984130eb602fc0c78175033a36b420a841301161474289851503ae183c3ac8329153a0ff40228005005a003400781fb035a198c15382c3095a10b4396826104ae14d410b823105ce022407a83f2811311b421783910116086428782550d1e1b8c044881b124236c442646e392d223ec4a2897f1b4e1b8c2e04089885e0e44287862709061bb4374869b0d86038c14280890ebf20d46d3884281130e44313842f09061bac605846d0ebe008c04440e3922e369c47140899b62038c39f874101111d7e313814f1b021bc407288168eb3104c30985970eb11d6e20985150c26061401f8597080a0c8c3acc1ad1aad1c8e11882e1042d1a0606986808deb21044b08f6712b91bc648f891d1d5a20e2340c6811c6d099e6ab82fb04cd1a06255826a81cf186c30786190c0e039a331c4fd06bd190e6558cd5067a32e22efccb7067e329a2c8c5351a51156e307860718060fb42fb423f8c36186411e823f1e69155e30d86190ab62f3467f403f807e0cda243c4ff04250fee03f818c84930d6c59940e789ae0752045c0e70a2e046c0458dba81230c94409408b8a2e039c40d808b0bbe2064048816903723b0c45784148123046c32f862702d2))) (q (ReplayFast.packedGroup 6 0x4540a1808901ca051403880e502a2255c49f854b011a113c1748e07158217c455d415181ca0ae40cb860f0c0e31ac32b865d18161a6438e81ef05ce05442f9854305110546217808d02a107be3078607180617dc2a1859309b632aa0a2c65b0642004400b877100d203d402a8a4d14a60dac52441438ece196c03881430cbe245c48c839b16f620e208ac0790a2602ac0938781109a248432d80e500e202345628abd07020dac5608abf08ae0d6a059c0ab024e022c03c85150a26183c303861305f606b42fb8231120e1f4421781ab041612ac038834f0f6a04540a180b307423afc5b540b381ca2ae40598b6a8287163c41c411580e2213449087d5011a2ae2055c12700f2145428980ab103620443ee8743022a202c1338129095a1ffc174860f0c0e206431386770e7a1bac2f98c0b085e391a08ac0ab0e8607ba055c1270a2a144c287823904ce02ac15382b91a6a2e343ec40ab84ce08e409381970a1e02ac324884b108621047ae86271dca1ba434b88470d8603fc166875e8157049c11c814504ce050c08a82e70a1e03941318945120625a44ae834d08f23b9463580ab12f2195407f86c3071e0b36194859684c7039431386cd1c720e744aa4115811601e428a85130c1e300c11888af002a04520a1c8390286247a0a2c08b00f21454289861305f606b411881ab04161f7c11c808b00f20bec093819704c60514324884b0e8a1a840d1883a828b01e409381970472098c0f7877f092e189c36681450ee107be0f7808a84c7022c303860f05f617dc2178c030a86022448f86271afe1bb438c82498b26136c6954239824e022c3098781130a2134482823904920a9c69a8a91153a1934209424992420394239819712be251c02a8e3905d202ac094811f0bf203fc082865512761a946fc82cb04ae1b8a11cc08b0f0207be03c85150a26183c17d81ad022a300a093c0890f16049c0f78089011601e43b187af04c61e6c28980e504721ef439d865b00e21f042a58f390be2115c5c28249173508e630786070bee08c423087cf00e208e40fa8caa84c7049c03c80890f02196c038879c824f02243c580890f36022403c87630f5e1f2428a85130c1e181c072826305ce099c3e381270c4e3c4478e42638112022c28a85130c1e06b40938c0283df022404580790ec6183c30382fb035a17dc11881ef120e118429484ab00e2052c3c586070c1e17dc23087990f3608e60728c57157107be04580790c1e0bec60181ad0112145428981278e76045639e84ac80f3098c08a85150a26022c40d874300f20c140d684ad0462207440585bf0616204404b84790c461f74287861303fa22bc166800d0d561a9c54e868d0c0215c42b987f5102a201c11c81bb1be101e6133811504c6206c40e86230e86204403c85150a26143c25681270a46136c1d282610fea203c3ff839b0a9207bc40a832b063639120f7c6130992044c0f743a59036207431188110a1e0b0c69a87f5101e1ffc1cd854918ba11142b284071029049e13381150e86145428984ad1022206c287861307220e94130844b054e197c5c682a10fea205407f812688970e4408a881b103a188c408850f0fea203c3ff8549088a20540898cfd0c261b8a222c32b063638ba1d2c11504c61f7440d881d058634d43ff8549011a114c5838d251601098e04481150f15068e28a85130116184c118814b035606b4105826282971454289808b046206ac0d6820b069e12b208ac115011201e43cd884d10720ae465c411584ce112c1d285150a26143c08a830502960a9c3d982b91a6a197c256891704c233f41cd891b1a7a0cac36e86c901c5052e08a82e700f2112c1d284450b1e152407282890d3a19b432e81a2822b022428a807904ce112c1d2808b088a144c30982310356045415382b91a6a197c3da8917171a01541058ccb12362234488832b05de2a2a08ac623032214a42c7854901ca0bd438b8e630296045422a840712ed163e48b89150e520e6c203807116f62462222c08b00f20e9422585150a2606b449180e5190623fc4b6850f0c26258402a839b1dca047c4be8655080e1b0c038856512ea369c2a5832916e2111452a444b874a064403c85150a2602243b1844b0b72188c133873b0f5e12b42a480e50296398c3e287c30776101c33e85650b1e321c13083048b7302243e5458f8e5a0452225c7cb05ea1eba1d2c3a5131225ac1cb892101ca0bd44828191011a114c0a8895f0cd6015479d43a581121f2218dcf0d1b4d012e15c8571020e012a0d1c3a5015a047a08ac0710aca2dd205ac7210df501e603c88190112183c6608079130a2f5448f89870a92065c15c884b01ca398c4bc81a30c3618644998939022632dc046831b0cc6020403e818c80f3183c0458089198208640eb850f11a2331431380b5103a20443ee87ff0fea1d0439f87d7012e0e7422585491062199c6e18e331c7e202c37686e90dd6205c38c868b0d861c2c09e838d0bc20d542dc8115055a163c27b84c3096219d403c863d0472070e01981c2822b37746d08814816b143c044808b1982331431386f5022a1d1441a8843107202541ce86770572152405a86ed0dd220ec38c86c31c5e0e3c42383290c9b044c3ac41158c1e0224660850f198a1bd431388d10e66045415c8917190238f41aa8357123a04f47a441158a1e) (q (ReplayFast.packedGroup 6 0x7dc39ec02900d91ce600e805a8e67360c24c8d8e8e630c4c2bf861e8e5b065c0298e9489b3027c07e8045808a1362394c4ed09d212b238bccdb03a91c1e5eb8bd9068a298a37acb3b16460cf458d44d989b20cda379c51701fa1bcc121453b8942126c27942698a7209a21b4cb9517060da45c540a18a5202841af45378a7614dc30f40a181420912379c0a104291bc60fa80f68ddf14c4297861e8dc7123468246df897e15a236ec5c905c91b363178d048d971894221854d0b7e3824241457b8c620e9c68245798af615e425646538c62149a078c65301e11b260cb8e1880c318a42f9405f8c561492000c0610002017a362c4d50c3d1aae44f86aa8d5b39344b043eb99d6171c1f585f28d57248444e854d11451a9e29983be8d47245417989608d3314041ad46978c1e180c290468d8c1e180c33e85208b8713b427485c28cfb13ac27785c2806300c425881e509860d147394679819a032c61646779cee3b4c238467597fe2bb41b68c0e8cd7189c5ea4667832e324a32dc5891be119362888da6877b16041de456f8b9615ba324c5c71b0d18f62c48f248c03136433c458f97da2f9c19e8be8806f00ec01b4365962e163c1bb837f06ca2c522dcc5b90c020ddc1bf8af68c032bf41c28c408b73316c62483791609165e004800f00d9163e2c7836706f2325a2c7cb1f06c62cc228cc4d11d9d132601c83a08687183c309840502fa10a20e5c34303962d6a24bc51d0181112e04f80be888b134c0e74439820e24d2215ca6b17da07845ce43df83323d621e9ca3906962bda1ddcbed17ce0d2c53543b9947e0cf452143b586960cfc65e43ab80662cd21d2c1db175e2e9c1b58ba88743134c0e8434396b60f4c1ed8bfa85970b2c5fc834314d90b2e1658343067629ba165c2cb14e10d0e1a1834917e90dc61b88a7314de0cf45364371980e0d141a58bf4869f08f4243434d804e0f6c388431b806200bc5d042cd8a7e2da2165c33f18090a3e5f38be9067e29aa144c36506ee2fda110c22119b22f1a133cd8d0fd9098e7078dcc849302641c6423991a21d6a0f7cb8f079e2dfa0e5c73116a9068e19f8b2482d7127413640db898e036a0a8c36d18a5052e17f8d12828b15cc15681438c4e1462093c6271dbe377208cc4fd06b5045630d861909fe085c472807b03190436147816b0595024622d85f28113151c2218e0a80f3022c03c80890e86204440d8091131a207428a85130ffe1fd41dc810d1016099c17585bf095a045440b843d1b9e1b2c69b4089823201e4048808b131a02240938321063e002c24f801109561ec43b28771162e01a42b180550a3a03a2093c079011602444c68119024e050c28a85130112099c256811506b605141cb8b171c92037659680dd0de60e1c1c18c96828b245c4aa89670572152402a843d1eea03742318962821b022c08680788287248c4b688ff19062584772837112fa101c4ba41278122022c08c8079131a14542898781131225ac1cb88fd024e099c4a384ad022a21544c04127811601e43c0810d85f204340d18d348233022408c878f0e72022c03c8091131a145428987630f1a04341c9878704ce04542564119811601e404487c9012226343e586230e761efc3d385150a26143c30987630f5e1ef42a48393088a06ac13387c3095a101c1de87c10aca03e407583251709045630784590ade32741dd8410821b022c03c860f05f2387c0a58f2c8123181c04580790c1e184c04882ff035a300c2fb823116ca119c75e81ab0a6a046447288af002603e40ae81750dc60a84071cd351e5502ce6e78e0f08710246044809101661e2c40e881b0ffe202c17585bf076a188c3ff881903363d6a059c6ad00f202cc08680e3123e261c2a48bd50122183c287894511f61dec3be896906160bac2df804b12f20454362870b0bc2113421e86df12e104564b4860f1b9e25fc69c897106e22572071c0b3074602cc086862708e6065c048850f1eba1ba407182a70572320c69a89111c9e30ec2b8872119fa246a071c079016604340cb8f5d0dd21b0c37687190da6022407181150a92092208ac6270c1e143c383896d026e38f41aa842d08560eac217845d12ea152c7b640e3816604340cb8f5d0dd21b0c044850f01c60ca43a78d2a821b065c03c860f0a1e26141d1898912d624140868625088e0d54708830c8167024404487630f921ebc3e587c7183a1eea048c08b00f21454289860f0c2604d417c8e1f04160b840d685291d6206ac048881d10361d0c3ff854902961ed45838c5906e631b2048c6ad0c1e022c03c82f91c3e14a4059810d0a2614540d6813505c235ec70d8eb101220ae408a877f12d225fc4c3814b06ae152462c41158572065c307807901160be470f85290a2614540d6813505c235ec70d81ab0416184c7ae86a10dda1ba438c86c30e0e24c42a481a3126e377418f84050eed0246045807905f206ac0d6860f1c3e082c28a85130c260242086c985074626241ef8920816702240e58089011601e430782f91c3e14a42898515035a04d41708d7b1c361f243e381991eba1ba43618be08157116c0864091923e1d9c0a581a30f6a1a8a03cc079024e02ac05987dd0e86196c038880f1d7e02440468abc816702ac0938079022a050c05987450cb620d4421884106e22112059c0790116049c05580b30356) (ReplayFast.packedGroup 6 0x18941a985d7001600542548321064611a428585cf0eae1a5410b86eb04621c2c17385e08b8305343a2800b0ec21f3c22e85c08bc739b434a42eb889618dc17545c18ef2170434a42eb85d6178c34ac44b11aa1dfa2f1c00b0ec2170637486c3093f373c3b942eb8ef2112c3bf84470c4a0d4c24186eb0e16178c19183210b9e1dac1758766889705343a2883f0ef21f3c23187750ee60d5c24f435386420c8c2df8816829b04ac3bf81950c4a114c005876106420c8c3b98637061a1ba437586c318161c2c6e78dcd0ef2173c3b5814d06e620c2095c3210eb5002e3b387730b821dfc00583990ee1002e1a9800b0e8a0c8c190844b0b9e1de409587830b821dfc31282f5032a10fc6af80e50e85112e22585c18af62152225c35300161dac3c187450efe18dc5d6400b8ee6002c225877906ae1f3c2308775093f0c843b887b1113d112e22b84248017002c42a8d650c5635c40f58d6880171dfc1a987450892065442a800b0ed61dcc1ca84850dd6302c37486e10b821de4212845b04d71dd434a87668017027c2558017093e002c10282fb0482356c0db81c504d50d4e42a88a3013e37043b583210fb219243bc87730f9e10bc2e086e50d7a119c3ba819d0896012456e83910ee20c9431583528fb31e0c42a88a3013e37043b5819d0896012456e83910ee60c84191857b0efe1dc422388d50dda1ba435e86e10b821de43ec8e1b08ba180c3ba832506a70d4c26d8d709147127c00581b8884b0c84191842490ab0c8406e88550dc61dfa44fc325091a324244ec73b0642119422b84610e8a1de43ba8771011a0d5c1928b148dc718c4371485589020c841d48364908b1f643bc483f88b21f62418c2ef1c95205e3b585bd0fbf173c3bc47d9826e38123ebcca7152a1f561a28c888fa31cec3ab824b0ec11f3e19080dc840337946d782008f9b18a429189650a411f0624c84a309d21d923d9c6311ae11e9631782c68f3f18c41d4442382aa03721e2c61f084614dc1e24653874e194a3c2cc95070a3322354c03b0e791a46312868583320cba159c105056638c2197c0990a220cba121c663048519ee1ae8364848714a412145598aa61564256467985ea25222cfc8f5049a1f02247c09b06bd088e28b807880d300a403442218c5635c210dc2e70446086c110441f8236148220ec41d083e1e7c02c8784883f015c02a87e0883b219c3d280530fdd106e2c48f508633306c57882251791096617582591a1e1aa43e642538d0a1a441294251897e06d2019c38517ca0c645d28373185200cc1288529179509460ee822b0f321a143488250863300cc1c28045184e2f9403e8a7703d23a8a03ec01d006100ce1c2837318520dfc6158033174a0e1c6178c3100fa133c0f58319001a020c0e8851d04890c661c28c3100662e941b98c2906fe30ac0f58387185e1c544fb851d063216b4280841d06c10c6629d835e80fb392401e84cf013e07ac0e84033870a1ecc5b08023070e30bc1b98c29034a0c6403e87c506be14a420d84a1179619e4616803f00ea0c74613803300061a1c3e84319870a107c613838506e630a42948bcb00ea00cc18c81a50f662d840118c3106fe30ac38a89f7070e30bc28e8be50f3208d43438685000619ec33c8e7d0836075c0ec835b0d32307c2cf853a883f0e14618837f18561c544fb8387185e0dcc6148693099a351411b800d00860d74331841f031a123c2d687ce8f670e143d98c308f8b01f41ae47b38f8a1eca3e8c79917c91f161c2837f18560e1c2468c2e8f670e141bf8c2b0e2a27dc1c38c2f06e630a43e2841d0a3a16b43d947cf870a0dfc6158373185214a41d48bcb014e08945f282350f321a14348825303ae37623e2c7c50f671ecc20a47c5870e0e1461787b308d6056c23486290f8a18342cc85f48f8b0e141b98c29070e30bc4fb87150f66046423486290d32187a3dac1d31a8600f412247b3870a0e1c1f78c2e8f3b0714123414d82520bbc0a640b5816a33f23ccc235034d1e3e41c8789107d1e3623f8dd08f0f128c24e84f281df14b406680ee8173092c04a80b88c7f0d2c31f410d85d604321fdc20f00f60fea253c4a1094e09b47b943778f0e2d0c590837716710df616382a286f70df41bd8b1e8f0f1e1c1bc8385199d1e1e658837f19411e0659f858d16851df630984c905450d9e278852282a3054457b8afd06c62bea0a8c15118820d9c61f415186f205421bac37706e91dee2bf82a08ecb355c290475b86ca123406e4715936a27b427d871503b607743bd89a48e2b1d6c4f38a1713da1c540d386850d221d9410c877d134a02b4129477d8eb6279c50b89ed0e2a069c342867b09f639f4503861b0c163b84290475b942e0c4418a87cf0eb51dee63e8a128ecb285c18887651a7e1d6e3ad8a0a8ecb285c4f689e70e2a087c18a88a48eb70dcc4da471589f608d44f343758e1e0de41ba8b3c8e1b169c6a645778a2215da156c2ad14210eae0d283aa806302b401846a588fe1d6a156c9c1070a28aa086c2ad04b215cc2df87150d3e1a94086443b88761c322aec55d0aaa12b23afc19d02c11d6e266833288ef0ae4499447588ea11dc4bb47598a6214cc64e474f8b8e10b22e7c13d1b49172e2e585cf09590206040836087d3001c1f445818996160425647418e820de41bb89c68e8326dc1bf8a188e7f))))) (q (q (q (ReplayFast.packedGroup 6 0x103a0c5c9a9070a267200ec01d03071aec3b089c282f71d3c1f682ac803b00744d98a01003a0e144fd40fb86b63caa03ac0051c010076153801d1d3a061c30a80fb054201d207dc01d1d3a12f430e86190c22062c30480fb04a607ac0d981b7000a00240e88d971d1d03ee00e8e9d030e0a9c30a82a300eb169c674401d9d3a12f463e82a70316061c0bd86150ee206ec15187770ee6348400e827504fe01d405f80fb136227ac0c189a081f71d3c07d82ac83070a9c30a80ad06421e4a03ac2a7005618540c382a318fa18440c1807513e900761538e9d0ee61d3c15683c100561ddc30a81870ee206ec1518c7d0c22060c512801d140a09c44fc807581a63834171820b00321a9426b401d863a26ac01789f30376062c30c8247034a11fc0bd847d045e02fc4e589e91462007405680750f3208d434387ab0f520ebc0014773854e1dc474e8c7d0ee61df44d5876b03be1f8a3bec28113a626b41c289d88ef326ac50e833f14411dce0c382a70c2a1dc40dd82a30ee51dde1538615030e1dc40dd82a31d3a03dc3b9c32119d11dc674e84bd0ee203dc6e481eb13ca0a044e647719d3a1d3c1568773050209d413f87770ee2277407d89de8eef12f430c818b139a27440f584cf045e06dc1228775800a07423b9ce9d097a18640c589e50ee207ac26789db036e09f40028a051d5e07423b5ca030ed6276a3b8c4bd03d634823b5c11713551da63b480270042267a3b4c9d3003e269a00ac4cf00291d9e15589388ecb221415a880e8ec311ec23f85b308251d7e2d982c68eaf041c0ff474f8e9e286c1c389b88e9f0e041c189c88e8b184c29e4097832e025a2b4ce250da614921e8c281022e03ba1d8c0cd07a20ec2282c387180102e646f80b889af061c0c58046878712ec2b4404380862a4a09ec13d0ba638ec1e182e08107020c282821284a7135c2678e9c8113066c04441a7843a094c0d3474390761f7442583f7109905b6288816c8e83238c48a8917121a15dc48d473b92d223ec49c857712f11b1641a883b108615dc42346b9816e14822acc0b5008a18f205bc6130c0e16d204bc097020e01541c780b689cf0bfc0b140118d720042272c4cf0976168c67d86ef0a0612b224ac4e7092a1392268c4d10d89002e00585588e6f002c3e0455d801615722e5c00b0b95160600585808e67002c3b2468d80161a32394c00b1bad19f6005867c8b87002c2e14579801615e238dc00b1b511bde00587288dcb002c6ed4139801604e2099c00b0265151600585448db3002c71b451b8016146a369c00b1aad16be00585ae8d8f002c68d46bd801633b2088c00b022115ae005856a8033002c00c44ad801612b20c0c373070a2ed2059c181016502e621e80b886eb0e441ba40918b8e024211fc23f09fd1a8628b879c8d2b07a439946498e822832323c741137518de3a08a22886f002c6b543a583c60e92219c433086d155e0cc871a89ff13fc2ab45f985ea3d92148c3450521134e26989728be30ae4350416182c2339406e45e98c5a37122f3c0e500a6047a2f2c19f08c6057a2f1c5e70bf217921c7c32b0d861b641c785ff1ded169626781f11a9d166e2cd85a50c3d174610f8ea6887f264c428843f1321170628b877c8a4f18bc2d98526898f002c2e685d10e510eae26383aa85df0bbc49144ab822616243dc44a995ce2fdc1c28c10894b1294544834518e9129619f833d1519127e1a28c3c88b718bc6b8444b8c5e1482212c5110ded0e763f88bbb068a2eca1caca81067a2a121a9c33f0696313a191c62f09e235c2190c62f09e216d218fc34b17b90bae2bf82a2851b172417d8c0284df31fc5998c9906e62c82070c39501c109ae54a8a9f067a2aaa100c62b0a4107fe0cc8ef88387088c2904195856a0aec490414d8a22229a05bc647016d04ae31883a70a4902e61ab87368167060c30f40178afe0a7a00ac1eb03a5004626381c2801704ac3bf80150e8a0654008839100161d8422484850dd21b0c00b849f0ef1005e095877f002a1d140ca80110722112424286eb181605343c183210646173c212845b04d61daa00ac773064205343c186490ef200540ce8011072204ac005876103fe1dac2e482fd026a02e423380171b9e300c3ba86c70da602ca0ffc00b0ec20c840a687830c921de4008839102561dfc070c43311c102e617e81350ebd005e3b8814d002e1e0a008c77102561dfc0a6878306421dcc1cc80110e8a19243bc8357197e324400bc467064a1dd2008c12b0efe1dc418f83210ee60e64005876101321444239814d0f060c3c25580170022129419181950892121437486c3071e373c19587790eee173c212845b01721bec1378775024a07543b483250cc22edc1468c2a802b00543b940b986420c8c3a740b3878e10bc19083230a8617a42f883e1085a038474240158e760bac3bf835303361f3c217800b0ec202e400a80b30ef100560a6878306a6066c217800b002a12a419083230b9e33ac10b876b0e8a023411882e71b6502e639d83530336002c3b0832106461d5c3e8808f0172080432381ff0d861dac6e787de85d71f3c0a68783113a1dca0a6c14d0e8a0e7422582eb0f9e170422e87750a9a1d9a2e0c7730ef20e7400585e30ec1112e225877f029a1d14217843510890e76225863686a70e743b942eb8f9e1704175844b0efe) (q (ReplayFast.packedGroup 6 0x1a22373c3af031a34fc21146d584561c1a351c589082517f65898b1d068a28f2114cd71045218c42918d5d07510f5e1eb81ee87b707bc1ed8cd08b9b247c3b388188b0b173425643238f1a16142564229864607a4114432384420c8c3514089833602242fe8e808d8b24544ae895b086a157a351c05d043235c4318830906060b3c36281fb1bfa06ec11d8eb71a6a1abc057cd350f7a02bc35146c583ce0b0c07e8185054a18146b846a3925e25744af8f3d101d00c6018822b0d45087e18f821f0e0d1a966968d9b15ad18d600580b6838318d40e0822b0d8a335a0e0cb211682070452340ef963e291459f8cbb01de2c9a351c6a30d4a294c0e08b828d8b2efc65881c115651ad65948b21067e291a018c6a3158628cc0e08abc803f29fc61e8c49188e2bdc00f80308d5f0f4c1158a9a8d4b2b0c1158b988d472ad41158b468d13027c02e82191d6e0c222f7c5ef04e11a1e55e8ac506d62afa33fcab904562dba31acbbf04562b4a30ecaf7043a2f3a30ccbd1043a2c02268c4d1066d16c62d88b8114a20cfc5c345b18b620d2c19e8a4a8b6329241a28b768b0f161c2c184ac81df1b9c07786b486931404138433980162592113c5a10b6209c202ec21900ba089c19c8d1f000e1abc2438213041e140c29d83110a710ce6113821900ba1abc19c8029036a126c71482128673089c02e86a31191089e10c805d01ee089a17bcb1f1e462912113c2270d5e14a430e42298a4635c46b2879e844f017410c87351ae218ac344805d0c2a3b2c17b405d8432017435780830c3a086402e86af0cfe12f40dc8007041e0c4410985030942121c00281f50c6a372465a8229044e2c7c5228ac504fa24541a4833f166e2c9c19c851f0c3119fe10c805d0d5e020c33f802903e606e431a84bf02d2187429e86868cff19fc351c6890e621c42344c229044e2c7c522834b167d19fe10c805d0d5e020c34481f30cfd1a2610c805d0d5e020c37781e70cff187410c85530d45017610c81d704661a243b886d5097a32d40f581f50372372438886c50c6a001400d8d45005e1dcc19f8e7d0cfe190402e805b0d4a2aea36acd710c5e1b5431a8dfd1a691b566b886310a46079c6b283a88d13086411482270daa18d458f877f097a32d40dc8dc9148a00145628d4504fa1a24593477f8452089c10c8b1f0daa18d459f8d710aa618bc3518687069612fc74f8a448dab089c11481f503ce07cc58f8b3f0daa0d2c522477d91d6092c3db47798cfa17da3bbc0e112b51dce63d822b16151dc663b822b16111dae53e8c35067e30da3b4ca3915ee0cfc57c47618c7a104a3a7c17d02720fea383ccad191a2a6419e8aa2804329a45ed8be317be008425a8f32863f1c1c3a7831f14c91d3e19e833f14cd1cc6398822b161e0d2c5844731990a0d2c63b45799cde203a252c4a50af231ba1e9c3d316051bbe36a87110d8a1bbc1158c85038231da38bcb4b022e2f3a388ca8f045628ea377cb0f03822c2236ac229044e291459f8ad103822c7a362cacb04562ec235dc0b70a79154e315852102d2022c3698553016d1a9611580ad151d1a1e11382290d0e2d0c13f89208d0f08a411387808c6b18d41148227160918463088f708c6b2bd41158c388c3f11b423885cb19a51876588822b16191866201827085ef0bdc4204615910a093c3de457998f20d2c54544e38af20c7217bc2f712c1070601784c503ca008425a81c109c6092c6a343df81d60f7a308c2b90aa1182612981d48b5f034c00c44f78c0a184c29243ab89ee0eaa2d6c6c51081165612688e287ab093447b43638622131c13840cb9842032c5b6428996560a2460883631801098e1318dc285bf3b1416f401d84e2007454e43c989660f6c75243b18a5a0ec2128c02904a107be0f783c917220f545be43c987920f2c5c241ef83de2e5a159c6270b2a33dc159456180fe0632214c35f06ba14042144531983230041a5833d14ea1464604452f95da2b8c1a5833d146e146457240438ac214bc298851d0a3e09c200ec01d0085139600e84e489a30074268459b803a166a134c01d04d10f1600e83c48a7300742d643fb803a0fea29bc01d18e5135e00e853688ff0074377447d803a1c5a035c01d00d511ee00e8730868f00741a343ed803a3b021e8c01d1cf10f0600e8538875f007471140d9803a03621a6c01d1b9500d600e80348657007436a431d803a16ba171c01d19f50ab600e8d0c84e3007430f418d803a06320d2c24d0f85062e44a88791132220c0708896830f007402183368307086465a417b807207c46c5401d803a31f474e40ef8c6a26ba00ec17b030603bc74d89a3140600743a782ad0c1211ec23f861507c60fbc20989ff139e162c2da852d13f61a941a6833f13f903be74d83c702f6060c3a782ad0c1218540c583e307de1da451785b50d4a03bc0f189f30b1600740c389d313ae2754296833f0e21061e0f1858b13de078c25c83d113e103be0bd86150306182451785b50d4a3a6c2c581a50e9e0ab41f7876907c6061c1e3801d08fe1fa43f387e50ef20cac4ea8a1f141212e407741a59d361d3c15683ef0ed20f8c0c583c702f6060c00e847b08fe045c3b58e9d13a6275c352852d034a27520c5c18b134d069619f8dd50e21061e0bd81830c2a0c840c181870c2a34d415181eb1d3905ee23d847f02f6) (ReplayFast.packedGroup 6 0x60e108832b060503f607181f9043200c40608179092e0e9c28f81a304e1038e0718e430a460e9c73582190106008407e884903f601143dc8b5281fb0864041803100423a8405d80bd0e9e06342098401085a3cac33a84a904de16344b583571301038e10c8083196a07ac1078849059e0a7407140af8b661dea010c21900420f8a013cd231c561012010c0210306009a02ec4f1058500fe0048536804f009c02e802103d61c94294875a804f00840fa805d04320084278808b0826009c2c48da2804f0084278841307ea017411984eb03ae009c0f580fd007e34d414c80af1e8631441158af88347104c2c482c281df340c184405d80ba086401084f1011613bc6e480ef0c62067c292848d0eb634740af40ef804e2d344b7839f0831017601084f1004e0864378805d07221064246875b0a5203bc0d14419804e106401084f10aa207ac10c86f112de104c1fb863d0ef9017610c805c8853086407b40278432009c1f1c0f70041099625682650db10f4625d847f0ac50ec649088030fb6200435f880486732574420843312b50c9e16781650852141a16bc31104e2093e156858480bb022c02e86810a4905a6283858080d718340b440278042009c0f58d64804f093c06083a700d6008427882190de207ac10c8413082a0fd431e83c70af23cac04181a30c3a3b9c3c883e3156219fc25c8027064e1acc36783b118c208ac57f406b80420864277806b1cce3512035c24f00420864378806b05331da41158c49150e0cfc628406b8432093c06083a7004213c420986f103d601aa127c1830041092e209806b8c7a34d2010c02100d608ee10c873480d7008411d8523072207cc0f4802904322b5c35d808b0a42181403585510c6225bc010804900d6332c20c871b1c5a1df211dc2190476008403581f303d2148c1d384130c7a092c04180e28497086411d808b00ba1a2411d80210a460e9c20a84130432022c2908603017602f4735806500c604cc3638d39010a18541ad423b8042019410c81f315ae1aea114c807102a1fd42128810843b08a4709821d11fd08a64c18e4b128508767bb8e1312d900e601c8608838304cc0af41a38c3a18641c08383160900c6281803082d3141c2c340218432008429181690c56148404585150a260ce41d44169804201ac10c81c10c5e1cdc2908169037200145a683370345084e36985130c1e06cc0dc81fb000a001c0738213049d070610c808b00d60084290863112de1544291839108323c54375870b0382092c3fd88fe83831ebc7af87ca81df1d8c308841881c30a64138403185ae0842010c06b04321abc75b80210366126401f86b8804305cc73586af10920d1c035805d043213fc010855303f60c0c018860f02d21b4c66f82e48063017429181730d5e3adc11483d1109233bc1d385210a7a18143dc402182e61abc02e85231d6e01ac11481a307a233bc1d381e70062008417e846708be24544ab80eb101a208c40f87f701c22082010c1e70a46086411481a309fe17f40eb86af1d6e026c0b98849074e029c02e83030382184c30781690116198c3698d5505ca162c2958d2d02ca125413784050e06103c25986fd078e153c2858021043a03ba0e0c21900ba0c0c0f381730452068c27f85210a7a180c0e0859105c908a610c81731cd61abc42483471d6e148c1d3819d00d60174194823b153a0cdc67785210a7a128425184d5085e08a43108d29091e1a144c3826f123e15244c246858dea09bc388854912d623f4342881a8e23245c47186850ffd1bd647f881d0d0a25b20e0c1c10ddf2584373c9150a92257a27fc21902e639ac3578849068e3adc0ce806b00ba083c5e684ff059e1284290853d0c0a1c7c41346d582e6212420987b9082a10141f38cee8d5f017410c86af0eba1a2235cc1a31191062631786b882f305e40c480be8d5f01ac02e821903ae03044248173074e1a24309860f02d2022c28a85130b160c2418085d703721b4c2a9800b000a001c29581e7057a2a7424381a30bfa0b940e0849502ca12cc38184050dfa103c1e3854e8d131484340c62b0611083e1078211000e185624d81b8847737240a9823a8b9f173c16b84d08bfb17f456d8b3e8bfb08741158be2876f0edc20245ef8bde06e400280091d260cda2f7c499093a3aac19b45cf800a00346f381b888fb33bc18443d1813600ac0ad86d901aa0ee621480dc862b00ac340430790923adc0ce82fd03120fea114c5ed0bdd087e4f081731d6e06745e684a108f901ae10f806b0e4a3574033421f80d608a46ae861500d61c940358045043d0b562c3827085a7183416982a0849f0c0c13082de848f00f40e9423b8932061a0d1c6d502ef17f41dc834b034504be00284d080d7093c6b8862f0c0a145c114806b060e08a4127806f047608a412785231ae218bc035862b0c620c5402e8219017a104c08982d5031901ae28b831500ba08646b18029025e091c6b2817700d5093e3578d710c5e181428b8229049e0c1e123818506f9093e11486890d5e35c4315824f0c620c5402e8219047618541e885291ada037408986e7060e11c423683e30b9d1b9e0ac86e687a3145c6b886310c5e180c18a86d519760f442098c7109561ad42ec86f48d5f1a246b8862f04521aba127c893049e1f2a16ac2d506051abe16284890d5e1852344cd710c56))) (q (ReplayFast.packedGroup 6 0x14e2045c09f0116075c09786130a2a145c0bd80fd074e06840628c0d06f903f60bd8849025e184c04f808b03ae03f41be417b84360e9c0bd421b813e075c714808b025e1464289825082f704bc0eb808b013e0e2416385c0825f075c097809f02f614ec1d3808b0436136405081bc8437027c0bd83a7025e075c04581870a76362c022800d04a105ee060812f013e022c12e817b1aba15ec26c821a84bb075c097809f011609741d38ee11c5214ec128425d89ee075c04f808b07120df2097c653025e03f6022809f0116075c42f80e301fa0372129c447118d09461af81bc843714a40dec0e301b904be0eb809f0ca6061c045409f8116075c097809f037a125c045857f0626027c195812f09d213b427141bd8afe0c4c19584e909da18bc71484e30016170c36981b50a2e132428c84871a06196c6aa830108ce1104207409f825e13a4276808b0c5e094c1d3851d08f608dc10d85cb037a027c75b846d01b906f6045812f04a61474128862f03ae13a42bf84ed05ae0c4c6c5800f0379094610d808b025e15fc2d988490545086e045862f025e094c28e847b09d213b42bf81d71c520b5c10d817b1c2e357210dc08b04a604bc31781d709d215fc276851d05ae165c1898d65037b16cc29b8f72825f022c3178313000206f420f869703ae06c40978371117106f60eb8734811706f410d808b025606f4000829c843709740eb81bd0912000416288b9053a086c1d38a6b04a22faa12ec1bd000209740458653053b075c3f688b111722314461821b09ba0aca12ec1d7037a122400081d711720b1446284dd17d906f612983a70722075c00087ed116222e446182af020a086c6458db70caa17ec34f825d037606f46b288a484a7075c29184ed1e3509467708be706762fa211fc47f1cb504860838121071e19520b4c60d02d108ee0dd81cf045b13ec1294229918a22a446388bb0732157a10dcf0f0fd9084e68e842280b7016c4074211805a20e20f6c96112da24f44be842511fd07a640782291031072e0ca81cb056e206a0e5c92105761ffa0adc51709910006000815b0a4506d600585f481c712ac2094083836606c424c877480b70aec4af403186be0d9200dc313095a161c1e08f72800307a46ae805b0106006c145862f0b16000401082190a421c9c0da81cb01c600c40d88005000e0e840f6866309be1bfc2548cf3059e0b4c6dc8ac883d3016c0418001043218bc6b88de880b7020c00084ed043206ca00dc0830b1600040108219014e056c0da81e9036606c424c84af097e001400d802b03a60cdc6b28de9034600c4393831b03da137c38286410d6e016c0f08b9f17420f245a241e982b6072e0da80010432020c31780210a420dc454e8005036106d6041862f00020864128852111ae02da0c3c2c70ec1060e0d981b10936001c1af40fd86b60d7424d800703690386189821107f6140c0704083830635740ad8e430002020c10c884901fa06cc0d88499000a07441be40fd858234d407e418381062124294815b1c86000410c83a7036606c424c8005066e1ee406e415b800210a2041c0010475011e023872880030004041821b0a52056a041c0210105056e010815b15de0dac573415b804208b41b68c1081072b8c1168c00800300040108bf317e20e14570402d85e20bcc4274001805a0d9c10c802d0866084c0f382bd074e0e4431784f10b16075c73586970a7a1cdc0008303061204d40ce818700420dc410c8309033a0c0c09a80a710923adc11f80310e4e0b7c18d80e3092a1a940b283150e0a072c320863f0e722b8a000c5130c5e1cdc00586971a0610bc2898e6b1aca0a9c0538021109205cc04180310e4e038c0c1819d1d6e119c1a3815b030e123c0f68371000210fc49783e31965060e01080e3006208641808d6f05ca17bc0b2831b03960a7431f81e881071a5c681842f1c8639ac17380210432020c0c18487060e173c0098d3306e211f4048833888fb10fc497880f1d7e32ca21fc823131e24940758b50842718bc278853d1ae21cdc35d8513097e002c1094433805a13c410c88d708373a8435d4419901220943fc85771051087e765821e87c7245440780eb12ad0c664cc899512a223844844299931624044a5823391c22642115c85b087d083e63884ab1d7507a6571822518010006738800081c712d42588c0080630084397402d841e00c40f481d70456079c72180c1074e05cc424821905860a94209841501e60a641fe802d097e164429a8232805b03041d38391014e00841f9802d1d6e11743e284a9059e038c169c021044a374a167cbc706e62b52016c0210e4e068c25983c705ce086434483090c0e2a74048802d053a0ce40108531044a14ba14eca610c7e2f0a14cc4150826390c3dc8c7119de3c2434440f380563a1c07986d91d6d08ce31587328457083c721803103d203041d381731092086407e81fb008a34d420984150f7202d42028c7105a60f9c681847c841f07a406083a70062086437881eb041d07a6018821911ae32d40f48523074e083e12580fc83db130426284c3066e2e820d1c021063103f601080ef97822fbc1128ade806300c404f86a10a2e359410c81eb1ac63adc34440e395de0dac571403181fa148c1d38e431cd6038c10c803108261054161811303060b3c20d81ed008a1ee436a8c7101dd) (q (ReplayFast.packedGroup 6 0x120415382c30a7a13c42d585a106ce183c28b8c03051a3aec1c882e705fe10bc46884850dda1a6c0d68733043a10242a281e90e82095c14280e50b590876207846b077a1502107c42108d907b6177891080730b0c15f8039000607cc11881f50a521a5c0b984810c5e02fc0d0c12b01b902fe0b9819d0e2602fc207405d8f1219e201cc2bf00ba00e206cc48112423a641d8407d80ca15ac08880d9080900e6161862f1ae2086c15f862f09020a9c29e87370072102405f819d00e211c475f885716ae2e4c5ca8a4f158201f4107834b16fd02fe00180bf035606b436c83bd0e6500e606083910902103c0f681e900721d042fc81a1033a16b20d0c0c105ce0e440f688d50dd61c2c37486c3088e189419985130d2e05cc0eb84810006000405380bf09a6123c11781ab035a013406e826504aa04ac22e868f03420874341831f02ee1e641ce421b83e60afa107c961088e203c47889550d2225820e2c5c30b52300a035c38506da2a9a026c06b009901fe03f8216837f33441ed8ca303dd068649f891512b6256412c892e829b0c144578230825f03942d8412b9be611b2082c2310a52037207ec4470892213a035c4a906d60dcc571404d8952374c5774039890207b40f486250bba341c21c4003800203f4775803901fa000c315812f009a0c4c03583a70a3a1a8c33e827081c307146b2404d81fa04bc026800100d60e441d382ce811718ac070406b800618ac02680010a4a046c5f584f9092610c42328d6f00d606fa01cc0fd00023bac07e80030c56013401c812f0a460e9c721852115222a74209820f082901ae4168b4e8073000c3158d7101fa000c2918001011601341d38391020a18ac09581bb13c613ec34b803900d504ae07e8003025e148c000808b009a0e9c1c881050c5607ec031822881fb000c026808b00022194064c4f10c5639ac72187370d760cac0054003800635940458001029a000c07e8d65037615ec026808b00021fb4064839104ba04aa064c003019235942d280c08193000c6b2808b000203240a6c1c510c9032607e80030af6013404580010a460e4426c8105053a35946ae8001043e032418484a482571f8443988711e7a2182082c8670fde0b0446540fd81160004082845b0007053407e804d0002000c1d38493034204ac10d82510662104422a8f630fda229445d8751117e20bc4608475061e0264288838d020e06443384251862618c40d083a70c7a162467e84070df6133c60682cd0a7e13bc2e586d304e104ae00183a701fa0134000826704a22fac08d812a84a300047b1421b9a8a3b846cc4003800203f4461800309f21fb40cc88c5118e229445d866b1e2a111c374832f0d860ca46e6885f0ea1000e07e804d0116000405382670fda086c1c8825d0005086e00080fd029a136c3f680c10092086c12982510566230a128c8b5073e22ca06dc23501b5053600080fd0a460e441d38251008a0b4c3f688c31172231c45288bb03321894245814d0dd222fc36184ab1b9a0d5406e42d381fa148c1d38391009a022c00080a704ce000c167c25d0fd90b0646683f711650a76024821a84bb230c45883f71189094e466839f11b9094607e804d0a460e9c3b08523009a0e4409781fb009203f41d380010437086c3f642298d2e39ac20f84d10b1d03f607e84f1025d03f607e862f009a04bc29183a7008a390c29e87370d76144c2ae840f03ce33f40ffc5350dbd079e46c84050a661b7a0bdc5351ee503f6045800101fa0416278886481fb0134097841b03f501de191827080d7107c1b8404d809a079c09740518c5e1cda026c04d00a207e407e804d00a213c403b862b00d619f4070c8db180501ae02682a700a207e403b84f10586030428e8391062618ac26d8001118a19f4138856d00d608e478088c280d7013428e80770c5601440fc8d65033a0bf407081731d6e1474189862b09de19f4138858900d61f1422f83eb02bd01de026805103f201dc07ec3a70181032604988a880ef014402684f109de13ac26d82a7000203241c8851f0a3a23143f688c3033201dc780856d05ae3b5a064c051009a07e406040518ebe01366b2800102f6014418980c90c5604bc15e8523074e03f411c841f1186229445c88c5105e22ec1b886270892013207ec62b00021a5c721841f020a0dc407e4105833a05cc00e40fd800222e2064c05102f63594000812f057a03041c883a70fda231433588c303323c5437486c31172229446388bb1b9a111c197814d0ea20ca42dd88be80ef03f4129822880a30b0c0bd8d6500a201dc31580c90c5600041808311083e22e41b885ef0b9e05cc36e407780a205ec03b82c2819339ac34b8e430e6e0cac0da4077833a18ac00088b90e6e107c03b40939d52231a028c523074e014400088c280ef1fcc1b840519aca05ec16180010c5e1fb40cc841f114a22e446388bb06e2111c312804d86520cba001c85d0e8e1d243f0886110ea21c44348867061e0414312847303323c4c04c8511084a111c2ee81ff0dd21bac436832f009a014436186610d820cfc1968f771b9a0494064886f06aa01dc1ac80030c6618e43228093028204a46d085d310c5024e31d80931c9e0e2c2ba85090ce503f607e88aa843722c44628e2d118505ee0f9812f8116000443240fd919a232c32588ce818b145c222409f8b86) (ReplayFast.packedGroup 6 0x8bc0148769051e0e140488bce813f2574407895f07ee24ba03ec62b0a42390c34b81fb154a00ba032c027009218ac01280391a6a07dc29082231789012601280391a6a3cb40018027035600940248413082a0194060851f1092125c27784eb046201f40b482d7060a067475b87f3076e1b6203ec04900ca0304001823105ce009401c80271a6a07ac20984150a3e0e440bc8173092e13bc27584db03ae0004053823704e201dc3c6856d080600a4039830500c604ec12b8e87064e10bc03e895d10321da41478037070a1c5c048cc3d01b62e9a03ec2391a6a036424287430dda1a6c14280e51e02206a039ceb71a721f12032c02703ee012634b8e43004e009401c8003009207ec0b988491a6a011420a84130f7210141f3816519de0454031c22f1d2101262918e431cd6009c0128003017a02ec0248d5d040e13640314049807200940018d35022a009400180271cd61a5c29183910092019405e80bb1a6a104c20a822f00fa063407f8111080202141aa807302760b9469682f91d0e08e41f9842f01222064425891f130a261c23b89388123121437686e90cb21b0c71887f51b9a2042039c52307221a5c1828d39023214843108073123e26144c38939021a2512039cd351b6e207403987fe80fb04cc09c830480e7206c403810d1015018e03e8412804b009c01c862f09e203246b88039004e13c43a283210c5e14f439b85130aba00940fd804503ce103a012c0270072000c2788745064214f4289862f0e6e15741b386971cd6150c28c80bd0176103c03e86df002614cc01285cd00ca03e41c880630686046406e4063885e11c4234867705f2386c173835500c6207449e82ab1245018e31284830dd21bac361870b0bc216fc4768dcd1281009601380390e8a14f428c83210a2618bc39b855d081e1b7c2998025068604647954025800600e401384f10e8a14f41b38513064218bc39b855d0a32018c0ea840f027e39ac05d80bd00fa01cc36f852b0a66019400980f9080a03fc01284710cee0be44ae8971123e24e44a2832512f5009605e8049072202440e0834310ae04646328b011756311462a8c4d0196319c2588317004a0eaa048c42f08e219dc17c82e7012220744ba83df124502462ee880b0ffe1b2c4094029975e2f4c62880db17dd009e0148489004e02442ce84ed09d2027c24b81790639027e0138c7d012318ac01c852100d7144c28a8634806b12f4369402980d600d4014853b092e05e4013862b0072024413885c701f50246209853b097a1602035c0350052125c0bc809f004d00d663e8029804e18ac29085150a261a5c72180390c6a00a4424802f153a00343318f2a805f104c20a87b9080a0f9468140298072009c31580030a42144c28a86350a461a5c7218e6b017a00bc17d82ff005200d2017ce551805009e0358489005e0244060806b0a76147c24b8039097a13cc26684cb1e5621240bc835b1a12009a035c003005e0244060851f092e05e40b984e909da167429c823700d635741038ecb03d202cc37b84d7077101ae0178091092e05e4060851f0b3a0d8c1348d4303f213b42748539046e169c01c8d21009a09bc035887b050209d4343803316c501ae1d281d9146a01ac52c41f9805e13b404884e9092e05e429c823700723caa0f4c0030412357205fc715017e0e041c189c4817f289c1c289bc812331f4017c003012200e405f81730d2e00bc11882e1041a14a409f84891e5504fe721862f0e6e16d404cc55d03fd00be05f81730006024468c8039014e08bc0e6813f0912026444283d3077600dc77e834b179e2e9c0178c48827f390c31787370b6a0ab42ae81e8817f00e405f8105091102fe0018039017e0452082ce431caa041205fc0910d2e000c01c822f1b06126c24e80bf0277004c09d84e0820b18bc2da4091812200e40018489020a04567968230820b041401c809109120c1476581cd013201b2082c0390122360c24d84891c5202fe1af8f2a80db224443f88811126043443e402f805e13142e8403794fe0e1454340359c52165c0368413006a00dc715813e804f104c03b860d004d026652b842a812300e431785210a2a144c72185b51ae21a5c001855d097e06dc6be86df1b06001c2998173029a0d7c70d846919dd00e608a82bf000602fc3158e5d0a4200e417d828d04b614d40f981731a9500e600180bf057e18ac01c85231cd6390c34b85211ae20e44195851503e606b436982c30b5606d42f982ff085e35bc10e840901222234114810504a607e4097809883f32404119898a8213088c1444099907a214c04c883710b20e4c08440bf817e04561d380c10a4607e473a4105841e249205fc003057e045405f82c309e208c434b81f30a5205cc0958104817f045415f82c30c5e13c40f980be822b086c0608391109205cc15f80390006045416183050c5e13c42d0853d1a320ab434b822f05ca05941288409080a11c454e8e3b001a0d8406e41158006086c424817302f20afc0eb8039014e067417c8ecb1d6e0d1c161809b09e214f433184d3153a04544ae870702ee0c7c1b881a7830208d40d3420f924e0e4c10f40b38c3e083c05942539296253449688ef0aee253a128c73b12b908a620c8822813320dc04c8852843f249c48788e70aee24a2084c511021107a669686de8073000c01c82bf0c56)))) (q (q (ReplayFast.packedGroup 6 0xe042ec8abd159a2b6414088e882cb059452041698156035e01780350061011e673871319c6011a03cc02f006200d406b80211dd500d6246812e805f00d401886310a4a341403c802e806b00c43c38631006a1492018c03102cf00046954155881e1344202413b8bd6166a087c2db021d00c60aa84f102760c4c00b82eb0afe042c04b85130a3a30540038030812f18bc04b85368277055427880c10275046e165811b03c6076452e833b14b504fe010813e82cb02b4591833f16350566576834b146d0556125813a829b297c11a8a68827f2d645a48225156d04ee00083a90b7100de01b8a388273311c24f8a7e825f04bc09c8383070a319a09ccb0507022c02099c27905062d72097cc49188a0e1c57b40038006221202ac0550fc504ae26b83be823f0834256411b823607640f18a58823729b40ef8b9e818303043d6410f8a061752022c045021d045600083a8821f18f4199833509aa0a8a082cdc7095903fe26787b481fb3dcc6a140c181821ffc157890c81f7362c00784a681e7168c2cc831d08fe0f0a071c96105ea2102070c96112ba10d44ad40df8e1e0dd41bd8ca906fe2c6a04ec17d0139036e0ac81550319036624c8d74807306fc0f783d9007102f605e835a81af123406540d3870a3062065c0cb15c614145fe40cb81960e041c18aee8197305c1c28aea81830ad41548806817b13f41a440bb81ca047a059c4fd0a02089a057c765122902ae0e587e31e7e2242053c31305a901fe09a807e80b7016c44240a5800201ba04ec17502b9025e317836281270e6c04b409180421c9a016c02d0125022e010841e80c7042c6c8403f837608b2019c45f07d50096010811a803f02940c6401d8b3e2222001c7bd049a23c2000c2ed0006000400e803f003e15fc0318313065618bc0458d710d2e148428a81b505f6027417f823905ce148c1c8884900160a942f9804503a210bc6b7800d0cc6024424286e90dd609bc3618c0b014e05dc2d8870706e600cc13d8024814f210449f8915101e027e0948e14813b3c5c39e40638116000400f803f0c5e007400186971ae21484031810f0e7a2122031c57f054a13241d0800d007a3adc0a6817300c60b82045c0010116043c39f88488117007c000803f015d02166c580051829019635e82a0807f000400f803f003a18bc29085130a1e000c6b88697010a05cc0b383910e6e095c05380650592098412f8733035e12fc36c80b7051a3adc15380f5013a14a411882e7011502760b986d91d6e0682045c39106aa1a4c04580fd013a05dc1c38706813b21442298992811708e40458091923e212c40c812f12b9022e24286ed0dd21a6c3618025050a01cc0bb8707063e008c10180e5102209243fa4073901e0394420406580e608c410b800700260192039c7210626022c0048013001e034c0db866309a2074425f807281171c84189826d1d1e127405b81b71a420a4c002800709a2198c039c6fb085a103c1f9842f045e0134039818b02ee1c1c0d3831e807f059c000801f0afe18bc00e83130a3a0d8c01f8c14810b059c00f862f0e6e000400e8003017602f463e8d710a42363c06b8d83020a127414a826d05a20b641184073809a01cc0bb8707070a06041b981dd192901ce14c88f1127e1ddc4aa406582d606da01cc3cd07ae3292017c02f15de34ec574402f805e2fe41c28c12805f0dfc1bc8c00803f0074000801f030e009e25e8d58803f007c01380011c8621241518045003a000c209885f0ab234640de835b06ba1284014c00d03a1009e00e80011d46061a00fc2c7003b007c0f98003004e000400f82bd007233840d581ad02e61a5c209841501e60074117852901163b4c758812b07e60ff4390809d0dc900760138001003e0af401c841501e6104c00181ad0a460e4434b80e1046200bc1fe80651d620fcc217801d010a0be40398d39063209bc0488549005102464cd8997121623844a940859d62247c40c8987109626142a480e500fb2e6c5638385170900760138001003e0af401c841501e6104c01783fd000606b4070823100ca3ac41f9842f065205cc34b8e43054e0c4c03e819d00e60074310868480fb0b9c217852307221a5c11c83050256121413083550dd21ccc3618621004a1bd42af884d0bf2206a032c003035a18ac290873300f202ac024c119009900be001823105ce009c000801f057a00e420a80f308260fd4291884907221a5c72182a703ae029c01780e310be01244af86c512c100e642480271c8600040c7801e805324ac49388e711c2244a013c1f5003f0004070801f005213c4317853d0e6e1aec289855d004e103a014c01f0002038420980278d2a18f200fc0011092007c278877b019214f4289813e803f00040608413082a18f40228c71004e21242c487b902e61bec1f38cef19fa037c42f81c703920fd41c8800301c2075c0538559005206ac00c86d90dca02141aa8039003e08ac5808c67070a311200fc28f0e0e0f4c2d88385003d00e601c891500931c1c2d8817700460e141c38a95194e0a446444039807223c44b0895512ba098c42040398e0e16c40bb8281070e190a014c0c1092e13bc28f82d6804f000c1468558804b245c6e688e28003019401c80270006012431580250002029c0608179109234d41c8807d0a3a19f413884130116100c04f81eb03ae) (q (ReplayFast.packedGroup 6 0x16f421e8a1511c215b416b893e80632454008895d0c62000c02382230a4a06bc0e184eb09de136c4af87bd00f205040c9808d009e258433e8d030ef200c4173808900e6051a044c5430cd21c6432f8592809f000c023822300222574318852507222554478801f0172256a008c04712be1ef403c848103360e8c027884103b22584008892f028a2452027c9150f7a0234224804712be0e8c2ab880e808f000c1b38115000614f448a895506ce011c4b0848d081a102c00f895712b2256c08c844d0a9a0d5c1d68cc70d4e330a023c003019214f41b385ab1c923aea018c125025224fc17d8030803f245400187bd11e2025400f804f081a210422987bd011a175c0718073029e199436180710a7a0d9c287839112aa0e341aa8e49008d013e3de800300f2007c40781970e8a23c448a85d70c621164710840d0722102c4aa895712b2013c2a680eb020e1ab4044811d054e0c843ac86de8113113432a86570d861b443858dcd07c20dac2f1401f91e20c3c3de876f0eda24542eb863112be1bbc0448137033e1164710839112aa1444407865f00962564203856512ae11340758a2d1dde01f416180d71cc2044c00f40898f7a210404684530bae2454071895f0cbe01cc0a786690cda1c6439582b0809f116417c813c8023175c373808905ce013c48a80110d59022603c80890b7e24fc17c804f00222452044c95d0f7a066c2238e0a80231f4c1308079000600440d5811a809f175c4af8003044624543de895d0dde066c32f804f05ce1ab409a834d0ad20e4409389590b12148427784eb05ad013e3de895d0336175c4af808912ae013c07083dc809f1ef44ae819b12be188c00181370ade11742b48391024e25641d9842702860d542ff8e3d12a9004600186050c622a44153895d0c5e257c407862b0c06000c4b085f9108204d417c8e1f1bea07f402783910021013e2918e2509d612b2008c0010006075c32f880f0be23c54374868b0d861ef44aa896111e2013c0b680110c99076602f8166832306440c9878a80d301a40fd41d5823e148a0e1c631038504460c282a1048d01de08880768397183c64e8aa08393362c00b414d8392053463441c98392317c1e78c448393318c1e58c428377186c3058521023e13ec0dd831318fa39d400b41c7897a071663e81b48383377c35841b59ab2005a0d4c1f1014906660f58084826704cc13b8b70831718f430080b482973cdc100410980661052074cf4b1e29017e315814b000200cc1d480e909e2017c08c810881d304ec074819918fa062a0ccc00100660ea46f0808483170bfc00b81c50f0e396c0b0c2ff02bf000401983a91c3a300a09dcc9b023f07d40da40f18b861a5a066c4451a86148205fc11f02c5011e1b4818b16fe0dbc5bc4033806611940b18213006611946c4849102bd00ce6c484910c5a119401985f70b8a0582019c46505fe032c01280bf019a1d6c31680f119d6011c01940f1819a1d6c316846501e2354409d8ded06b503c634c8270819b11943ad83f107ce33ac31686990be5013e08381c70c4a066424586ed0db6390438c865907f215c40e08ed103521d5c6ee8e810286013c25989af019a03c20e3c053057617720e0c1070d9106fe14f8535095906f600087a0836b07ac0fb8016835f123408a40438b4e010a05bc0b7000505260c9808d029106066988180834f0094026410f8782043c138407780ee10120c0cc19155e076c5de402d805a06020d0ca9d06e106060c088a8814f029c1b98784831f176c383416582ca1eba0c5c38106d62e220c3c02111890606228821082f3008445e4173946e0784564416b849a23f20b4c1a50f5105962ca887c8237097c08d40438976010a0acc173163505366318c4a8273128c2c18f728263146c12240778c0a01da03dc07b0ff9047e6fd815e8237337400c40d5840e035208bc15915c5042e19e8a7881ab10dc120404781aa011a082c02b1bdd03a623384e680bb03a402e878e81d307b43c740d7800e397a03bc60d0c26185c03b40cf91c623f415c87f4818f03a41da8c8f068a32ba05bc325003902be415808d0f41029e597836b163901ee03d828104ea2d7a03dcb7504e63092018c34d023e00c203cc021117100d603d856080630d34082402f8e0e05dc1c383850fad005e01781fb006200d401786310a4201e405b806b081a03040ff801680f302ac01a406382720d4c1ca402f805e167401a80790a3a018a03cc035006200bc278840d081613a4386863100021b34292888d01be02bc165811b003a21f41b283770a9a046422b889280c713c40608313002e0bac0858096805f00bc0318035806a00c2031cd350c7a104201ac0350b71011e1ff83c4805f00c43188001005e147403c821901ae05a427784eb0cbe06ac69a876305160c4c022806308c6067c098804701ba032c17c82ff042608dc29b83d10bca029c1f384f5029a05e435a8165096e0e042ec850d16322bcc384852d019e09d40634063806200bc06b807902d234d402280010ec6197c27584ef0a3a18c4246875b019614a411b87250462018c6818701022e053617b80ad155a0e0c54c411782f205941c08abd147a2b3456c8117046a1fd2031cd3506260f4418280631a6605ac17b808d015a2acc529814d050220ca0b5c16b02f30e141c38173815a2a520b5c6b502ca) (ReplayFast.packedGroup 6 0x116250849b0089011e01f80d2808b047c2794025804a2dba009c0130485010e08f870c804b2d9c1c28ab880471594355807100f900862a6807c802300040128f53008a00843158047004614ec0268011008501360a38145099e17243794011891a00441ad80dc808f0084315808a80470084315802501861482010c023004205e42068043822a0112010c023008a0e4401088c710ca1e8c02188c30c4a066c221830d0dda196403c80471162322c3f6404780421e8c432805703361894022839108860c3437486e10c5e009423d85b7008e136c27684e9098e0d442e588b70652230421d812d082e21ac45f4047804a112a021c0210f46231c0228079089a0c94052848d02b1008e01087ed0042231401188c70a8e1e8c432804507220aec02980a50086230c07484dd00f1010e0238547078e01141c88079064a113426e8c9f00862a5a011c17900423b74011882f02e2231c3f6802110ca1e8c02988c50c4601141c8807909ba33e445f8407118639fc454402380422194010841d00f2050476e8179008a0e440c384dd008e188c3aa87530f461fb439688bf080e230c6db8d7701d205bc08081030a92008c043864e808f00844634045804a011429382c7008b3d4c3668523196a00ee25e81b4806b073c06940198076011c01a82a7010a1a5c69a8019008a02d417c820b1c3d01161538035008a34d200cc2a7010a026401a803b008e34d467e8e43152206ac00c825f0ab100ee01a8099054e0214000803b009a390c0e1807300ce2a4469a406780ce01a2039c3710cbd013601a8412807735b401d4047808e026415380851c862a440268001054e01a2026c035054e011c0428eeb004200043b180991c8636f434a808f022e197a023cd35006b18bc04c8085054e390c02881890a42144c2ae8047006a2a4402680d703560192026c2a7010a390c04c80351522011c02881890c5e1484289855d0a461a5c0d7816315520be43bd87210a6a02fc0cf8072806b011c0288085054e0624000862f0a42144c2ae8523013200cc0d686df035614cc01a81fb0a32332c03b86510396037201ac085054e062401980510c5e1484289855d1ae21b7c2998e4313c623642028035033e103a01ac0850c5e14842898d7101ce00f446c804702860ebc01a8137010208c406d80dc808f021431785211ae20a9c0c48099009a12fc74f81b9008e07ea026c051010a0a9c0c4862f0a42144c72180990066026c0df811b0ef637240dc809d000e0d3c026409b854e021425f818881330a9c0428033015618bc7218051031235c429080c10a26024604c8f72810b047c055809b09da18bc09d811f014a0a9c00b84cf006602f42bf809108f6172c04280c9021e1dec117809c819315fc27684cf023e09140888e51012d02162bf84cf023e0744079803d0109024627682a7023e029400b851701220e82042c57f09da18bc267811f08f6172c0878245010902f608f80c08137047c05282a7024a005a048c005036d020e0c087c6808f0014073401b839e011c00d403b823e000401d8068809b0c0c06a8ec6809305ac448403f807e0742019c04d006637ac024405f831a1be2026c04d023e0802026c04d00660094065404d88be184c30380bd034e00ce02f809b006634aa024c049009a03240418467021101962d78064807700ec0fd4083809a1a3468140498c5601340fa814b0a420bfc0128ebb08be0122026c1611d9a058407b815f01060134314816105fa00840d881b3000e126c10a8091027e068c6a482c701dd0136041815f009a17b401080ca809b058404180210be6117c0d881b3000e126c1b0804c818703c407e408382c203dc43280d30442020a04dc119033a030c04d80df08be19ea0a7c2930475051e25d814f0959051625d851f028a051c279418f823e39520c6c18f032206344e38381137d06460c689b6831f06bc323818d831a18dc1c28648831b063c0c681af070a283a0c7c387031b28640d7838314510606447824d11f505b60b6856482ff18c4290417389b6034a05dc059056a02ea04fc2e9013d05b6315816c82e320bc0c987a2808706ec021410f8376043a04bc1bb012d04ae0dd812a82db06ec11f4073837601ca027c1bb009d036e0dd80da816706ec05940bd837602f20aac1bb0a6d053e0dd847e828f06ec1f6414583760b8a0a1c1bb031904f629184f1014a148c36684f10b6604e660a8005039104d60dd823d09c900d60dd8035042d04960f580f6823b031c0c784a481fb06ec29c40d58c1a093a009c00700260352016c05d01fa00b2069c1d7014a034c092811d070a0602092c0d3024a07940ed8bb8824b034c54b81dd14b1047608e80d3024a077451a41259486047656780d3823a2bb408e812501a634ba08ec1251a5e078408e8ba2824f28dc53a838514d904965398a6d14ea04761c28172823714d42b186d30a7904660198114820f0ae40b840fd840a0b740bf81c081f7064433387dc81e7133c07e40c58da6145c09c80c481c707d416340e183ea1d7a05cc8ff112609343e5408983ea3762008c62d002101ce2be8154809f12ec079404781f6350a018c2b50bcd007e00580608007000400140118b8e22b2001c04712be000c11188f1061e00444ae86310386149426d84ef09d625541c884790a2200c4420803312c21bbc311801f12b6))) (q (ReplayFast.packedGroup 6 0x21dc00080830092002c007817f02b6000c014805709ba0262007c199001721dc004808311e60004024801101a6029401680530576002c47f85e9046223e473d80e306ae2a0a005c877005a05cc00580010092188c3968073058e18f2005c0830c62033443b80d300020b1401c4009811200040088009001e00cc17c8015049a02e405e809f021a028c00c8009002a00440078001049a027c01980b905f202f42df830f018200b40058511014d0056008800f00120be400a4019858e062a00ac033015e000416380cf009202e4476802d0a92188c0868053032e23ac3ca818b00e5003e0048001001e093400c883500920234001805709ba020400a80d302b6290a00cc009001e093441a8009001e093400088fd0012003c173800101720b1c00e80730ae2006400d871c803b093400e88eb0a920adc67e801b04ae1a74143401d856e15cc00d871d1e31006e32e824d00621fd200cc2b71e31003e0088019001e0bec04e400f81420004007809e802b0204100400f8006002426e8001032a005405d865d0e3a164c2a5805b060a0b1c00780be8033000404f8009005a005407286230a92002415b800309ba01640914015810e02d2005c6230ae2017c083400980120044415803305f200043f182c7112622041858001112206f443b874d0e9601b4443818b0a220e5c025888a801300240a0800111220b9c00580830c4e02943f180ab11a6039478e8893004a10bc3808027002d002e00088910012002c00788930c4615240a087e3018602ac0728e63080e222a007c00108c2023a005c14100022244008801d0a9603b400582fb110204a403b801d016e0f840de86d70cde0522005c0010045002600082c6800b018c00140018c5e04f4000807b0012167427680510a3a03f42e5801100d231f400b800b021e010c002822f1936013c43e400b8a3a0b5c68a81111ca20552004c13d0002147463e84ed00a218bc2d9859d05ae006c00b40018016390c31780090b6a0a9c00281bd08b604f41c8800f006621dc3f1888710fa02e404a819700422224204800300020484445400f8c5e148400480050a261a5c008845b027a0e4402887e310fa030c415800f1126007c3e68083051a10bc44080790909003e002845b10fa002c00481bd027a0e440108e7f111210340c0400b9c8618bc00485b50d2e116c005862f0a42002472185b5027a02941538005037a1a5c1c8840907de000c44680610e0e05dc0638019015a02c405485d911361fac09088a0801700ac08280f91cc2034415f803f0549002622d862f0a42144c028855d001607fc72185ab014a3dcc0e78016800b18bc004845b008e001472980110012116c34b862f008e148428980d3008200f400a814f001e022430080511b1e00d2007c00f001a001402680f5046201fc39140358006031c03a827b0b6100b6050824d0fe9005631780090a42144c028845b006a390c0c4806b01210026317813d0a3a16cc03d84ed00a2167463e801705ae06dc0028009002a025c3bd807d005a078c182805d013500e663e8038806b014422d80348003000402a40878002021a061c00101f502e600080b8816f000405b4073800201ca00ec0010039030600081a4817f00042cf40bd80021eea05ac0010f2d02be00087a6814f00043df40a380021eda050c0010f15027e00087c8813b00043e5409b951228ec1c28a8e808f1a5c02340838002020a013cd030d2e03c4013407580ea30c4613834514ed02660538aae80df024c000806f000622143de880f00a6049a049c00300cb032c0d781d4808b31f4022405b822a00da022c167000201bc08f8ccb0c621484331875a806f148c63e803701c200e608f8138806f31f425e811f0d9a03840da401984d6177c1a587d480070004049800300e21ef4049801900b601bc442880f00a600da00cc0030c5e35c4001851701fa006408a8e1c8033024c00185170c620114205840d12ae1ecc27484ed008603f42ce80c30b9604ac11b8019029a12340a840198a2e00646b3846f014600e401583e900c90116001809300b6145c3d980450dc6028479440938006047c22d852300ce0452047c0ab025d022e3548601002d01563d08055110901f603e829e804303ac010408980020592043c82b049a1e6a021c0e10086133c044408588f603fa040c087010237840cc402d810a00b2044c18f002d021e04385b3010218ac29285150111021e63e80168103020408f80a501c2005a040c07b004f047c013407d805a0a8203dc51d018501d603a810b14f501d619f834b18650136026807480f3345c04f404f809e01ea03bc077111e0004415844f11121e8444280af080e1f8c4458093110d01de224882a80bf1c6402f404f809e04ca039c3d502d100be1a0848d005d01c616380698b66116a014c5170a2a00a43314067823e070a027c27f04fa01f2016c29703d6071c267804103d6074c14d829700ce04940ba81850352044c6c5804f02fa12f472c80c51a2a030c117815d005a1dac48a4067899e01040f5829703a6044c09785b907de1942027c1eb099e01040e9829b1b160a5c0c28c9b01ee01a40c284bd009e01040338d8a809f326c267804103a60a6c6c58297030a01c428b804e80e303dc034c13300f608bc68a404f899e013c0b640679ab212ec09a8555026101360a981570285) (q (ReplayFast.packedGroup 3 0xa400280070f4a1482003c0030002001403881988003000c0028001000e0d7c05982c68003000c0db849b06be003460a818300260004052805b02fe068403740058a52000c02280170052001425e84cf046e016c318808503890016290863100b5000e02d811f012605fc0328067008a00bc205888c800300041638003008a073400b40038072390c0048001000608040a585150ab6003a001c0030016001412680391c8600240008893008a0044045811c802303642c88f72801f12fc0bd8566800b0294002800100750016000809f037a022415b80d30c021a54002400b815e002c01c80e10017002c24081668017) (ReplayFast.packedGroup 0 0x80dd035e00da000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23010 : (runProg 6 (evenMask 217) (s23010,get4 s23010 0) p23010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h98 h100 h102 h103 h108 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,(R Z6488 u118 118),Z1046,Z1046⟩,⟨(R u108 Z2219 108),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5247 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1304,Z6820,Z1304,Z1304⟩,⟨Z2454,(R Z7716 u118 118),Z2454,Z2454⟩,Z3506⟩,⟨⟨(R u15 Z513 15),(R Z5469 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6978 u70 70),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u113 Z2743 113),Z3794⟩,⟨⟨(R u79 Z749 79),(R (R Z5745 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1941 38),(R Z7134 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3056 127),(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5016 u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,Z6600,Z1084,Z1084⟩,⟨Z2331,Z7574,Z2331,Z2331⟩,Z3264⟩,⟨⟨(R u79 Z340 79),Z5302,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,Z6853,Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z7753 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3575⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7000 u70 70) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 (R (R Z2907 u88 88) u118 118) 120),Z3868⟩,⟨⟨(R u79 Z793 79),Z5980,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2043 38),(R Z7311 u88 88),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u108 Z3107 108),(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R Z6727 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2359 38),(R Z7645 u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3357⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5368 u32 32) u96 96),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6897 u70 70),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2594,(R Z7801 u118 118),Z2594,Z2594⟩,Z3672⟩,⟨⟨Z671,(R (R (R Z5655 u32 32) u96 96) u103 103),Z671,Z671⟩,⟨Z1824,(R Z7035 u70 70),Z1824,Z1824⟩,Z2961,(R (R (R Z4079 u32 32) u76 76) u96 96)⟩,⟨⟨Z940,(R Z6088 u70 70),Z940,Z940⟩,⟨Z2131,(R Z7399 u88 88),Z2131,Z2131⟩,(R u63 Z3140 63),(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨Z167,Z5195,Z167,Z167⟩,⟨Z1274,(R Z6779 u88 88),Z1274,Z1274⟩,⟨Z2386,(R Z7676 u118 118),Z2386,Z2386⟩,Z3445⟩,⟨⟨Z459,Z5417,Z459,Z459⟩,⟨Z1496,(R (R Z6948 u70 70) u88 88),Z1496,Z1496⟩,(R Z2669 u56 56),Z3733⟩,⟨⟨(R Z721 u70 70),(R (R (R Z5716 u32 32) u96 96) u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1922 u102 102),(R Z7097 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3012,(R (R Z4328 u32 32) u96 96)⟩,⟨⟨Z980,(R Z6254 u98 98),Z980,Z980⟩,⟨(R Z2162 u44 44),(R Z7466 u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3200,(R Z4921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4987 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,(R Z6536 u98 98),Z1053,Z1053⟩,⟨(R u108 Z2271 108),(R (R Z7537 u88 88) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u38 Z256 38),(R (R Z5261 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1314 u18 18),(R Z6829 u98 98),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2478,(R Z7737 u98 98),Z2478,Z2478⟩,Z3525⟩,⟨⟨(R u15 Z531 15),Z5504,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6982 u70 70) u98 98),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u38 Z2770 38),Z3810⟩,⟨⟨(R u79 Z754 79),(R (R Z5752 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1948 38),Z7148,(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u127 Z3063 127),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5043 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1091,(R Z6695 u118 118),Z1091,Z1091⟩,⟨Z2344,(R Z7589 u98 98),Z2344,Z2344⟩,(R u127 Z3291 127)⟩,⟨⟨Z356,(R (R (R Z5329 u32 32) u90 90) u96 96),Z356,Z356⟩,⟨Z1396,Z6866,Z1396,Z1396⟩,⟨(R u113 Z2535 113),(R (R Z7764 u98 98) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3593⟩,⟨⟨(R u15 Z621 15),(R Z5573 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z7008 u70 70),Z1765,Z1765⟩,(R u120 (R (R Z2911 u88 88) u118 118) 120),Z3876⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6024 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z7335,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,Z3112,Z4807⟩⟩,⟨⟨⟨Z141,(R (R Z5143 u32 32) u96 96),Z141,Z141⟩,⟨Z1183,(R Z6738 u98 98),Z1183,Z1183⟩,⟨(R u38 Z2363 38),(R (R Z7650 u98 98) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3393⟩,⟨⟨(R u1 Z411 1),(R (R Z5374 u100 100) u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,(R (R Z6918 u70 70) u88 88),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R Z7815 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3684⟩,⟨⟨Z693,(R (R Z5662 u32 32) u96 96),Z693,Z693⟩,⟨Z1831,(R Z7068 u88 88),Z1831,Z1831⟩,Z2978,Z4191⟩,⟨⟨Z952,(R (R Z6096 u70 70) u118 118),Z952,Z952⟩,⟨Z2141,(R Z7410 u88 88),Z2141,Z2141⟩,(R u127 Z3154 127),(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5200 u103 103),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6791 u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2395 u102 102),Z7684,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3454⟩,⟨⟨Z473,(R Z5430 u90 90),Z473,Z473⟩,⟨Z1506,(R (R Z6952 u70 70) u88 88),Z1506,Z1506⟩,(R u120 Z2678 120),Z3758⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5728 u32 32) u96 96) u103 103),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1929 38),Z7110,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R Z3016 u90 90),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u82 Z999 82),Z6348,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2169,(R Z7503 u88 88),Z2169,Z2169⟩,Z3209,(R Z4931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5004 u32 32) u76 76) u96 96) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1071 u81 81),(R Z6556 u98 98),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7544 u88 88) u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u38 Z267 38),(R (R Z5266 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1366,(R Z6839 u98 98),Z1366,Z1366⟩,⟨(R u108 Z2498 108),(R Z7741 u98 98),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3546⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6990 u70 70) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2826 63),Z3848⟩,⟨⟨(R u15 Z759 15),(R Z5779 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2030,Z7162,Z2030,Z2030⟩,(R Z3094 u44 44),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5081,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z6712 u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2349,(R Z7594 u98 98),Z2349,Z2349⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z367,(R (R Z5341 u32 32) u96 96),Z367,Z367⟩,⟨Z1403,Z6882,Z1403,Z1403⟩,⟨(R u49 Z2542 49),(R (R Z7768 u98 98) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3620⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,(R (R Z7014 u70 70) u118 118),Z1789,Z1789⟩,(R u113 Z2943 113),Z3881⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z6052 u70 70),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2107,(R Z7351 u118 118),Z2107,Z2107⟩,(R u108 Z3116 108),(R (R Z4816 u90 90) u100 100)⟩⟩,⟨⟨⟨Z156,(R Z5153 u100 100),Z156,Z156⟩,⟨(R (R Z1204 u32 32) u56 56),Z6745,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2367,(R Z7658 u118 118),Z2367,Z2367⟩,Z3418⟩,⟨⟨(R u65 Z434 65),(R Z5393 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,(R (R Z6930 u70 70) u118 118),Z1479,Z1479⟩,⟨(R u113 Z2632 113),Z7839,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3708⟩,⟨⟨Z697,Z5703,Z697,Z697⟩,⟨(R Z1843 u44 44),(R (R Z7085 u88 88) u98 98),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2989,(R Z4260 u90 90)⟩,⟨⟨(R Z966 u81 81),Z6128,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2145,Z7430,Z2145,Z2145⟩,(R u127 Z3165 127),(R Z4866 u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5204,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1289,(R Z6799 u88 88),Z1289,Z1289⟩,⟨(R Z2400 u102 102),(R Z7689 u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3460⟩,⟨⟨Z484,(R (R (R Z5454 u32 32) u96 96) u100 100),Z484,Z484⟩,⟨Z1517,(R (R Z6958 u70 70) u88 88),Z1517,Z1517⟩,(R u120 Z2691 120),Z3762⟩,⟨⟨(R u15 Z741 15),(R (R Z5734 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1933 38),Z7117,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3024 63),(R (R (R Z4516 u32 32) u96 96) u100 100)⟩,⟨⟨Z1006,(R Z6380 u88 88),Z1006,Z1006⟩,⟨(R u108 Z2178 108),(R (R Z7512 u88 88) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3222,(R (R Z4944 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z5008 u32 32) u76 76) u96 96),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1076,(R (R Z6563 u98 98) u118 118),Z1076,Z1076⟩,⟨Z2319,(R (R Z7564 u88 88) u118 118),Z2319,Z2319⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z320 15),(R Z5273 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1377,(R (R Z6846 u98 98) u118 118),Z1377,Z1377⟩,⟨(R u113 Z2525 113),(R Z7747 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3564⟩,⟨⟨Z586,(R (R (R Z5535 u32 32) u90 90) u96 96),Z586,Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6995 u70 70) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2847 127),Z3860⟩,⟨⟨(R u15 Z765 15),Z5864,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2035,(R Z7170 u118 118),Z2035,Z2035⟩,Z3099,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R Z6719 u70 70),Z1155,Z1155⟩,⟨(R u38 Z2353 38),(R Z7641 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3323⟩,⟨⟨Z377,(R (R (R Z5363 u32 32) u96 96) u100 100),Z377,Z377⟩,⟨Z1410,(R Z6889 u70 70),Z1410,Z1410⟩,⟨(R u49 Z2549 49),Z7793,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3649⟩,⟨⟨(R u79 Z656 79),(R (R Z5604 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1817 u103 103),(R Z7021 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2953 113),(R Z3976 u76 76)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z6064 u70 70) u98 98),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2115,(R Z7359 u98 98),Z2115,Z2115⟩,(R u63 Z3125 63),Z4836⟩⟩,⟨⟨⟨Z161,Z5179,Z161,Z161⟩,⟨Z1236,(R Z6769 u98 98),Z1236,Z1236⟩,⟨Z2378,Z7666,Z2378,Z2378⟩,Z3434⟩,⟨⟨(R u65 Z447 65),Z5407,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R (R Z6936 u70 70) u98 98),Z1490,Z1490⟩,(R u113 Z2636 113),Z3716⟩,⟨⟨Z713,(R (R (R Z5711 u32 32) u96 96) u100 100),Z713,Z713⟩,⟨(R u38 Z1874 38),(R (R Z7093 u88 88) u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3002,(R Z4276 u100 100)⟩,⟨⟨Z975,(R Z6164 u118 118),Z975,Z975⟩,⟨Z2155,(R Z7450 u98 98),Z2155,Z2155⟩,Z3194,Z4888⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5212 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,Z6809,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7702,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5459 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1534,(R Z6973 u70 70),Z1534,Z1534⟩,(R u49 Z2707 49),Z3767⟩,⟨⟨(R u79 Z745 79),(R (R Z5739 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1937 38),(R Z7129 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3045 127),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨Z1016,Z6448,Z1016,Z1016⟩,⟨(R Z2212 u44 44),(R (R Z7524 u88 88) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3232 63),(R Z4962 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4971 u76 76) u90 90) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,Z6492,Z1048,Z1048⟩,⟨(R u108 Z2223 108),(R (R Z7530 u88 88) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z239 65),(R Z5248 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z6821,Z1307,Z1307⟩,⟨(R Z2475 u44 44),(R Z7728 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3517⟩,⟨⟨(R u15 Z517 15),(R Z5484 u103 103),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6979 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u113 Z2744 113),Z3797⟩,⟨⟨(R u79 Z750 79),(R (R Z5746 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1942 38),(R (R Z7135 u98 98) u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3057 127),(R (R Z4552 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5017 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1085,(R Z6647 u118 118),Z1085,Z1085⟩,⟨Z2338,Z7577,Z2338,Z2338⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z343 79),Z5312,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z6854 u118 118),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z7755 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3579⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7005 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 (R (R Z2908 u88 88) u118 118) 120),Z3873⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5984,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z2045 38),(R (R Z7318 u88 88) u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3108,(R (R Z4788 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5140 u32 32) u96 96) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),(R Z6728 u70 70),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2360,(R Z7646 u98 98),Z2360,Z2360⟩,Z3359⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5369 u32 32) u96 96),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6898 u70 70),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7804,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3680⟩,⟨⟨Z677,(R (R Z5658 u32 32) u96 96),Z677,Z677⟩,⟨Z1825,(R (R Z7036 u70 70) u118 118),Z1825,Z1825⟩,Z2965,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩,⟨⟨Z941,(R Z6092 u70 70),Z941,Z941⟩,⟨Z2133,(R (R Z7401 u88 88) u98 98),Z2133,Z2133⟩,(R u127 Z3151 127),(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,Z5196,Z173,Z173⟩,⟨Z1277,(R Z6783 u98 98),Z1277,Z1277⟩,⟨Z2387,Z7677,Z2387,Z2387⟩,Z3446⟩,⟨⟨Z465,(R (R (R Z5420 u32 32) u90 90) u96 96),Z465,Z465⟩,⟨Z1497,(R (R (R Z6949 u70 70) u88 88) u98 98),Z1497,Z1497⟩,(R Z2670 u56 56),Z3735⟩,⟨⟨(R Z722 u70 70),(R (R (R Z5725 u32 32) u96 96) u103 103),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u38 Z1925 38),(R Z7105 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R Z3013 u90 90),(R (R (R Z4377 u32 32) u90 90) u96 96)⟩,⟨⟨Z987,(R Z6286 u118 118),Z987,Z987⟩,⟨(R u108 Z2163 108),(R Z7486 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3201,(R (R (R Z4926 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,(R Z6538 u98 98),Z1057,Z1057⟩,⟨(R u108 Z2274 108),(R Z7539 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3252 127)⟩,⟨⟨Z261,(R (R Z5262 u32 32) u96 96),Z261,Z261⟩,⟨Z1341,Z6830,Z1341,Z1341⟩,⟨(R Z2479 u44 44),(R Z7738 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3536⟩,⟨⟨(R u79 Z550 79),Z5505,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6983 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u38 Z2773 38),Z3823⟩,⟨⟨(R u79 Z755 79),(R (R Z5764 u100 100) u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1950 38),(R Z7150 u118 118),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z3071,(R (R (R Z4740 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5062 u32 32) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1092,(R Z6696 u118 118),Z1092,Z1092⟩,⟨Z2345,(R Z7590 u98 98),Z2345,Z2345⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z359,(R (R Z5330 u90 90) u100 100),Z359,Z359⟩,⟨Z1397,Z6878,Z1397,Z1397⟩,⟨(R u113 Z2537 113),(R Z7765 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3594⟩,⟨⟨(R u15 Z622 15),(R Z5577 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,(R Z7009 u70 70),Z1770,Z1770⟩,Z2912,Z3878⟩,⟨⟨(R u82 Z902 82),Z6028,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2083,Z7339,Z2083,Z2083⟩,(R u108 Z3113 108),Z4808⟩⟩,⟨⟨⟨Z146,(R (R Z5144 u32 32) u96 96),Z146,Z146⟩,⟨Z1185,Z6739,Z1185,Z1185⟩,⟨Z2364,(R Z7651 u98 98),Z2364,Z2364⟩,Z3394⟩,⟨⟨(R u1 Z414 1),(R Z5378 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R Z6921 u70 70),Z1470,Z1470⟩,⟨(R u113 Z2622 113),(R Z7817 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3686⟩,⟨⟨Z694,(R Z5668 u100 100),Z694,Z694⟩,⟨Z1834,(R Z7072 u98 98),Z1834,Z1834⟩,Z2981,(R (R Z4209 u32 32) u96 96)⟩,⟨⟨Z960,(R Z6100 u70 70),Z960,Z960⟩,⟨Z2142,(R Z7413 u98 98),Z2142,Z2142⟩,(R u127 Z3162 127),(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5201,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6794 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2396 u102 102),(R Z7685 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3455⟩,⟨⟨Z475,(R (R Z5432 u32 32) u96 96),Z475,Z475⟩,⟨Z1507,(R (R Z6955 u70 70) u88 88),Z1507,Z1507⟩,(R u120 Z2680 120),Z3759⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5730 u32 32) u96 96) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1930 38),Z7111,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R Z3017 u90 90),(R (R Z4472 u32 32) u96 96)⟩,⟨⟨(R u82 Z1000 82),(R Z6352 u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2172,(R Z7505 u88 88),Z2172,Z2172⟩,Z3210,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u81 81),(R Z6558 u98 98),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7550 u88 88) u118 118),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z268,(R (R Z5267 u32 32) u96 96),Z268,Z268⟩,⟨Z1369,(R Z6841 u98 98),Z1369,Z1369⟩,⟨Z2504,(R Z7744 u98 98),Z2504,Z2504⟩,Z3547⟩,⟨⟨(R u79 Z557 79),(R Z5528 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6992 u70 70) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 (R u120 Z2834 120) 127),Z3854⟩,⟨⟨(R u15 Z760 15),(R Z5785 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2031 38),Z7167,(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R Z3095 u44 44),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5088 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R Z6713 u70 70),Z1129,Z1129⟩,⟨(R u38 Z2350 38),Z7602,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3317⟩,⟨⟨Z369,(R Z5342 u100 100),Z369,Z369⟩,⟨Z1404,(R Z6883 u118 118),Z1404,Z1404⟩,⟨(R u49 Z2543 49),Z7769,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3632⟩,⟨⟨(R u79 Z646 79),(R (R Z5601 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7015 u70 70),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u113 Z2946 113),Z3882⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z6056 u70 70),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2110,(R Z7353 u98 98),Z2110,Z2110⟩,(R u108 Z3117 108),(R (R Z4818 u90 90) u103 103)⟩⟩,⟨⟨⟨Z158,(R Z5168 u103 103),Z158,Z158⟩,⟨(R Z1205 u56 56),(R Z6746 u118 118),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u38 Z2368 38),Z7660,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3420⟩,⟨⟨(R u65 Z440 65),(R Z5396 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,(R Z6931 u70 70),Z1480,Z1480⟩,⟨(R u113 Z2633 113),(R Z7849 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3710⟩,⟨⟨Z703,Z5704,Z703,Z703⟩,⟨(R Z1844 u44 44),(R Z7087 u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2992,(R (R Z4269 u32 32) u96 96)⟩,⟨⟨(R Z967 u81 81),(R Z6132 u98 98),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2146,(R Z7432 u118 118),Z2146,Z2146⟩,(R u127 Z3166 127),(R Z4879 u103 103)⟩⟩,⟨⟨⟨Z194,Z5206,Z194,Z194⟩,⟨Z1291,(R Z6803 u88 88),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7693 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3463⟩,⟨⟨Z492,(R (R (R Z5456 u32 32) u96 96) u103 103),Z492,Z492⟩,⟨Z1518,(R (R Z6961 u70 70) u98 98),Z1518,Z1518⟩,(R Z2697 u100 100),Z3763⟩,⟨⟨(R u79 Z742 79),(R (R Z5736 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1934 38),Z7120,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u63 Z3025 63),(R (R (R Z4524 u32 32) u96 96) u103 103)⟩,⟨⟨(R u82 Z1010 82),(R Z6400 u88 88),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2187 u98 98),(R (R Z7520 u88 88) u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R Z3224 u118 118),(R (R Z4952 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5010 u32 32) u76 76) u96 96),Z35,Z35⟩,⟨Z1078,(R (R Z6564 u98 98) u118 118),Z1078,Z1078⟩,⟨Z2326,(R (R Z7566 u88 88) u118 118),Z2326,Z2326⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z328 79),(R Z5291 u103 103),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R Z6847 u98 98),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R Z7750 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3566⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5536 u32 32) u90 90) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6997 u70 70) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2850 127),Z3861⟩,⟨⟨(R u15 Z767 15),Z5865,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2037,(R Z7172 u118 118),Z2037,Z2037⟩,(R u108 Z3100 108),(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5116 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z6720 u70 70),Z1167,Z1167⟩,⟨Z2354,Z7642,Z2354,Z2354⟩,Z3325⟩,⟨⟨Z386,(R (R (R Z5365 u32 32) u96 96) u103 103),Z386,Z386⟩,⟨Z1414,(R Z6890 u70 70),Z1414,Z1414⟩,⟨(R u113 Z2569 113),(R Z7794 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3651⟩,⟨⟨(R u79 Z658 79),(R (R Z5606 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1819,(R Z7031 u70 70),Z1819,Z1819⟩,(R u113 Z2955 113),(R (R Z4008 u32 32) u96 96)⟩,⟨⟨Z917,(R Z6075 u70 70),Z917,Z917⟩,⟨Z2121,Z7367,Z2121,Z2121⟩,(R u63 Z3126 63),(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,Z5186,Z164,Z164⟩,⟨Z1259,Z6770,Z1259,Z1259⟩,⟨Z2380,(R Z7671 u118 118),Z2380,Z2380⟩,Z3436⟩,⟨⟨(R u65 Z449 65),Z5411,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z6943 u70 70),Z1491,Z1491⟩,Z2647,Z3719⟩,⟨⟨Z716,(R (R (R Z5712 u32 32) u96 96) u100 100),Z716,Z716⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z7094 u88 88),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,Z3003,(R Z4284 u103 103)⟩,⟨⟨Z976,Z6168,Z976,Z976⟩,⟨Z2156,(R (R Z7451 u98 98) u118 118),Z2156,Z2156⟩,Z3195,(R (R Z4907 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5222 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,Z6815,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7703 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3500⟩,⟨⟨(R Z510 u90 90),(R (R Z5460 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1535,(R Z6974 u70 70),Z1535,Z1535⟩,(R u49 Z2719 49),Z3773⟩,⟨⟨(R u79 Z746 79),(R (R Z5741 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1938 38),(R Z7130 u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z3049 127),(R (R Z4537 u32 32) u96 96)⟩,⟨⟨(R Z1021 u88 88),(R Z6456 u98 98),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z7525 u88 88) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3233 63),(R Z4964 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4975 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,Z6532,Z1051,Z1051⟩,⟨Z2241,(R Z7532 u88 88),Z2241,Z2241⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z244 u70 70),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1309 u18 18),Z6826,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2476 u44 44),(R Z7730 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3519⟩,⟨⟨(R u15 Z518 15),(R Z5486 u103 103),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6980 u70 70) u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2745 113),Z3799⟩,⟨⟨(R u79 Z751 79),(R (R Z5748 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1943 38),(R Z7136 u98 98),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3061 127),(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5032 u76 76) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1086,Z6672,Z1086,Z1086⟩,⟨Z2342,Z7587,Z2342,Z2342⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z349 u103 103),(R (R Z5316 u32 32) u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1393,Z6855,Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R Z7758 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3589⟩,⟨⟨Z618,(R (R Z5547 u90 90) u100 100),Z618,Z618⟩,⟨(R u38 Z1723 38),(R Z7006 u70 70),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u120 (R (R Z2909 u88 88) u118 118) 120),Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5990 u98 98),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2048,(R Z7322 u98 98),Z2048,Z2048⟩,(R u108 Z3109 108),(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5141 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),(R (R Z6729 u70 70) u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2361,(R Z7648 u98 98),Z2361,Z2361⟩,Z3372⟩,⟨⟨(R Z404 u88 88),(R (R Z5371 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6899 u70 70) u118 118),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7813 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3682⟩,⟨⟨Z688,(R (R Z5659 u32 32) u96 96),Z688,Z688⟩,⟨Z1828,(R Z7054 u88 88),Z1828,Z1828⟩,Z2976,(R (R Z4148 u32 32) u96 96)⟩,⟨⟨Z948,(R (R Z6094 u70 70) u118 118),Z948,Z948⟩,⟨Z2134,(R Z7408 u88 88),Z2134,Z2134⟩,(R u127 Z3152 127),(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R Z5197 u32 32) u96 96),Z179,Z179⟩,⟨Z1280,Z6784,Z1280,Z1280⟩,⟨Z2390,Z7682,Z2390,Z2390⟩,Z3451⟩,⟨⟨Z471,(R Z5424 u90 90),Z471,Z471⟩,⟨Z1499,(R (R Z6950 u70 70) u88 88),Z1499,Z1499⟩,(R Z2672 u56 56),Z3737⟩,⟨⟨(R Z723 u70 70),(R (R (R Z5726 u32 32) u96 96) u103 103),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u38 Z1927 38),Z7107,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z3014 u90 90),(R (R (R Z4379 u32 32) u90 90) u96 96)⟩,⟨⟨Z989,Z6292,Z989,Z989⟩,⟨(R u108 Z2165 108),(R (R Z7491 u88 88) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3202,(R (R Z4927 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4992 u76 76) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1058,(R Z6543 u98 98),Z1058,Z1058⟩,⟨(R u108 Z2280 108),(R Z7542 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u38 Z262 38),(R (R Z5263 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1355,Z6836,Z1355,Z1355⟩,⟨(R u108 Z2491 108),(R (R Z7739 u98 98) u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3540⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6984 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2775 u56 56),Z3830⟩,⟨⟨(R u79 Z757 79),(R (R Z5767 u100 100) u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,Z7151,Z2001,Z2001⟩,Z3086,(R (R Z4741 u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5074 u90 90),Z88,Z88⟩,⟨Z1096,Z6698,Z1096,Z1096⟩,⟨Z2347,(R Z7591 u98 98),Z2347,Z2347⟩,(R u127 Z3293 127)⟩,⟨⟨Z365,(R Z5333 u90 90),Z365,Z365⟩,⟨Z1398,(R Z6879 u118 118),Z1398,Z1398⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7766 u98 98) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3595⟩,⟨⟨(R u15 Z634 15),Z5594,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1771,(R Z7012 u70 70),Z1771,Z1771⟩,(R u49 Z2920 49),Z3879⟩,⟨⟨(R u82 Z903 82),(R Z6032 u70 70),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2084,Z7340,Z2084,Z2084⟩,(R u108 Z3114 108),(R Z4813 u90 90)⟩⟩,⟨⟨⟨Z150,(R (R Z5146 u32 32) u96 96),Z150,Z150⟩,⟨Z1188,Z6740,Z1188,Z1188⟩,⟨(R u38 Z2365 38),Z7656,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3395⟩,⟨⟨(R u1 Z415 1),(R Z5380 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R (R Z6922 u70 70) u98 98),Z1471,Z1471⟩,⟨(R u113 Z2623 113),(R Z7828 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3688⟩,⟨⟨Z695,(R Z5683 u103 103),Z695,Z695⟩,⟨Z1837,Z7074,Z1837,Z1837⟩,Z2984,(R (R Z4211 u32 32) u96 96)⟩,⟨⟨(R Z964 u81 81),Z6108,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2143,Z7415,Z2143,Z2143⟩,(R u127 Z3163 127),(R (R Z4860 u100 100) u103 103)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5202,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6796 u88 88) u98 98),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2398 u102 102),(R Z7687 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3456⟩,⟨⟨Z478,(R (R Z5443 u32 32) u96 96),Z478,Z478⟩,⟨Z1508,(R (R Z6956 u70 70) u88 88),Z1508,Z1508⟩,(R u120 Z2684 120),Z3760⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5731 u32 32) u96 96) u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1931 38),Z7114,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3018,(R (R (R Z4513 u32 32) u96 96) u100 100)⟩,⟨⟨Z1004,(R (R Z6362 u88 88) u98 98),Z1004,Z1004⟩,⟨(R u108 Z2174 108),(R Z7509 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3213,(R (R (R Z4941 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u81 81),(R Z6560 u98 98),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7556 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5269 u100 100) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R Z6844 u98 98),Z1370,Z1370⟩,⟨(R u49 Z2509 49),(R Z7745 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553⟩,⟨⟨Z567,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6993 u70 70) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 (R u120 Z2837 120) 127),Z3858⟩,⟨⟨(R u15 Z762 15),(R Z5833 u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2032 38),(R Z7168 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R Z3096 u44 44),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5091 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R Z6715 u70 70),Z1130,Z1130⟩,⟨Z2351,(R Z7633 u98 98),Z2351,Z2351⟩,Z3320⟩,⟨⟨Z372,Z5348,Z372,Z372⟩,⟨Z1408,(R Z6885 u70 70),Z1408,Z1408⟩,⟨(R u49 Z2544 49),Z7779,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3633⟩,⟨⟨(R u79 Z647 79),(R (R Z5602 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7018 u70 70),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u113 Z2947 113),Z3883⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z6062 u70 70) u98 98),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2112,(R Z7354 u98 98),Z2112,Z2112⟩,Z3119,(R Z4819 u90 90)⟩⟩,⟨⟨⟨Z159,Z5176,Z159,Z159⟩,⟨(R (R Z1208 u32 32) u56 56),Z6747,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2375,Z7663,Z2375,Z2375⟩,Z3432⟩,⟨⟨(R u65 Z441 65),Z5401,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1481,(R (R Z6932 u70 70) u88 88),Z1481,Z1481⟩,⟨(R u113 Z2634 113),Z7850,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3713⟩,⟨⟨Z707,(R (R (R (R Z5709 u32 32) u96 96) u100 100) u103 103),Z707,Z707⟩,⟨Z1871,(R Z7089 u88 88),Z1871,Z1871⟩,Z2994,(R (R Z4271 u32 32) u96 96)⟩,⟨⟨(R Z969 u81 81),Z6136,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2153,(R Z7442 u118 118),Z2153,Z2153⟩,Z3175,(R Z4881 u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5207,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,(R (R Z6804 u88 88) u118 118),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7694 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3465⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5457 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1519,(R Z6971 u70 70),Z1519,Z1519⟩,Z2700,Z3764⟩,⟨⟨(R u79 Z743 79),(R (R Z5737 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1935 38),Z7127,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u63 Z3031 63),(R (R Z4528 u32 32) u96 96)⟩,⟨⟨(R u82 Z1011 82),Z6408,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2189,(R (R Z7522 u88 88) u98 98),Z2189,Z2189⟩,(R Z3225 u118 118),(R (R (R Z4955 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z6568 u98 98),Z1079,Z1079⟩,⟨Z2329,Z7567,Z2329,Z2329⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z331 79),Z5296,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z6849,Z1388,Z1388⟩,⟨(R u113 Z2527 113),(R Z7751 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3569⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5537 u32 32) u90 90) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6998 u70 70) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2891 120),Z3863⟩,⟨⟨(R u79 Z786 79),(R Z5956 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2039,(R Z7308 u88 88),Z2039,Z2039⟩,(R u108 Z3105 108),Z4766⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5123,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z6721 u70 70) u98 98),Z1168,Z1168⟩,⟨(R u38 Z2356 38),(R Z7643 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3328⟩,⟨⟨Z397,(R (R Z5366 u32 32) u96 96),Z397,Z397⟩,⟨Z1429,(R (R Z6891 u70 70) u98 98),Z1429,Z1429⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7795,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3654⟩,⟨⟨(R u79 Z660 79),(R (R Z5607 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,(R (R Z7032 u70 70) u118 118),Z1821,Z1821⟩,(R u113 Z2956 113),(R Z4060 u76 76)⟩,⟨⟨Z922,(R Z6086 u70 70),Z922,Z922⟩,⟨Z2125,(R Z7395 u118 118),Z2125,Z2125⟩,(R u63 Z3127 63),(R (R (R Z4849 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨Z165,Z5193,Z165,Z165⟩,⟨Z1260,Z6772,Z1260,Z1260⟩,⟨Z2381,Z7672,Z2381,Z2381⟩,Z3437⟩,⟨⟨(R u65 Z450 65),Z5413,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,(R (R Z6944 u70 70) u118 118),Z1494,Z1494⟩,Z2667,Z3721⟩,⟨⟨(R Z718 u70 70),(R (R (R Z5713 u32 32) u96 96) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1919 u102 102) u103 103),Z7095,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3005,Z4292⟩,⟨⟨Z977,Z6244,Z977,Z977⟩,⟨(R Z2158 u44 44),Z7458,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3198,(R (R (R Z4910 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1300,Z6818,Z1300,Z1300⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7708,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3501⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5462 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1536,(R Z6975 u70 70),Z1536,Z1536⟩,(R u113 Z2738 113),Z3774⟩,⟨⟨(R u79 Z747 79),(R (R Z5742 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1939 38),(R Z7131 u98 98),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3050 127),(R (R Z4539 u32 32) u96 96)⟩,⟨⟨Z1023,Z6460,Z1023,Z1023⟩,⟨(R u108 Z2217 108),(R (R Z7527 u88 88) u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3237 63),(R Z4965 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1052,(R Z6534 u98 98),Z1052,Z1052⟩,⟨(R u108 Z2269 108),(R Z7536 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u38 Z251 38),(R (R (R Z5260 u32 32) u96 96) u103 103),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1310 u18 18),(R Z6827 u118 118),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2477 u44 44),(R Z7734 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3524⟩,⟨⟨(R u15 Z519 15),Z5492,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1550 u96 96),(R Z6981 u70 70),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R Z2750 u118 118),Z3800⟩,⟨⟨(R u79 Z753 79),(R (R Z5749 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1944 38),Z7142,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z3062 127),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5040 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1090,(R Z6694 u118 118),Z1090,Z1090⟩,⟨Z2343,(R Z7588 u98 98),Z2343,Z2343⟩,(R u63 Z3270 63)⟩,⟨⟨Z353,Z5326,Z353,Z353⟩,⟨Z1394,(R Z6861 u118 118),Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R Z7763 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨(R u15 Z619 15),(R (R Z5562 u90 90) u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1736,(R (R Z7007 u70 70) u118 118),Z1736,Z1736⟩,(R u120 (R Z2910 u88 88) 120),Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5992 u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u120 Z2076 120),(R Z7333 u98 98),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u108 Z3111 108),(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5142 u32 32) u96 96),Z139,Z139⟩,⟨(R Z1180 u88 88),(R Z6730 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2362 38),(R Z7649 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3392⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5372 u32 32) u96 96),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6900 u70 70),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z7814,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3683⟩,⟨⟨Z692,(R (R Z5661 u32 32) u96 96),Z692,Z692⟩,⟨Z1830,(R Z7066 u118 118),Z1830,Z1830⟩,Z2977,Z4189⟩,⟨⟨Z951,(R (R Z6095 u70 70) u118 118),Z951,Z951⟩,⟨Z2136,(R (R Z7409 u88 88) u118 118),Z2136,Z2136⟩,(R u127 Z3153 127),(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5198 u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6790,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2393,(R Z7683 u118 118),Z2393,Z2393⟩,Z3452⟩,⟨⟨Z472,(R Z5427 u90 90),Z472,Z472⟩,⟨Z1500,(R (R Z6951 u70 70) u88 88),Z1500,Z1500⟩,(R Z2673 u56 56),Z3756⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5727 u32 32) u96 96) u103 103),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1928 38),(R Z7108 u98 98),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3015 u90 90),(R (R (R Z4380 u32 32) u90 90) u96 96)⟩,⟨⟨(R u82 Z998 82),(R Z6310 u98 98),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u108 Z2166 108),(R (R Z7502 u88 88) u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3203,(R (R Z4929 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u81 81),(R Z6555 u98 98),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7543 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u38 Z263 38),(R (R Z5264 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1364,(R Z6837 u118 118),Z1364,Z1364⟩,⟨Z2495,(R Z7740 u98 98),Z2495,Z2495⟩,Z3545⟩,⟨⟨(R u79 Z555 79),(R Z5517 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6989 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2806,Z3847⟩,⟨⟨Z758,(R Z5770 u100 100),Z758,Z758⟩,⟨Z2002,Z7159,Z2002,Z2002⟩,(R Z3092 u44 44),(R (R Z4743 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5077 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1107 82),(R Z6704 u118 118),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2348,(R Z7593 u98 98),Z2348,Z2348⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z366,(R Z5339 u90 90),Z366,Z366⟩,⟨Z1402,(R Z6881 u118 118),Z1402,Z1402⟩,⟨Z2541,(R Z7767 u98 98),Z2541,Z2541⟩,Z3613⟩,⟨⟨Z643,(R (R (R Z5598 u32 32) u96 96) u100 100),Z643,Z643⟩,⟨Z1772,(R Z7013 u70 70),Z1772,Z1772⟩,(R u113 Z2940 113),Z3880⟩,⟨⟨(R u82 Z909 82),(R Z6038 u70 70),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z2096,(R Z7341 u118 118),Z2096,Z2096⟩,Z3115,(R (R (R Z4815 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z152,(R (R Z5147 u32 32) u96 96),Z152,Z152⟩,⟨Z1194,Z6744,Z1194,Z1194⟩,⟨(R u38 Z2366 38),Z7657,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3412⟩,⟨⟨(R u1 Z426 1),(R Z5381 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R Z6929 u70 70),Z1478,Z1478⟩,⟨(R u113 Z2624 113),(R Z7832 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3697⟩,⟨⟨Z696,Z5694,Z696,Z696⟩,⟨(R Z1840 u44 44),(R Z7083 u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2986,Z4256⟩,⟨⟨(R Z965 u81 81),Z6124,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2144,(R Z7424 u98 98),Z2144,Z2144⟩,(R u127 Z3164 127),(R Z4864 u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5203,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1287 u81 81),(R Z6797 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2399 u102 102),(R Z7688 u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3458⟩,⟨⟨Z483,Z5450,Z483,Z483⟩,⟨Z1510,(R (R (R Z6957 u70 70) u88 88) u118 118),Z1510,Z1510⟩,(R u120 Z2686 120),Z3761⟩,⟨⟨(R u15 Z735 15),(R (R Z5733 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1932 38),(R Z7116 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u63 Z3019 63),(R (R (R Z4515 u32 32) u96 96) u100 100)⟩,⟨⟨Z1005,(R (R Z6364 u88 88) u98 98),Z1005,Z1005⟩,⟨(R u108 Z2175 108),(R (R Z7510 u88 88) u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3219,(R (R Z4942 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u81 81),(R (R Z6562 u98 98) u118 118),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2318,(R (R Z7562 u88 88) u118 118),Z2318,Z2318⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z309 15),(R Z5272 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,(R Z6845 u98 98),Z1375,Z1375⟩,⟨(R u49 Z2524 49),(R (R Z7746 u98 98) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3561⟩,⟨⟨Z579,(R (R (R (R Z5534 u32 32) u90 90) u96 96) u103 103),Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6994 u70 70) u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 (R u120 Z2841 120) 127),Z3859⟩,⟨⟨(R u15 Z763 15),(R Z5834 u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2034 38),Z7169,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R Z3097 u44 44),Z4753⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5098,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,(R (R Z6717 u70 70) u88 88),Z1153,Z1153⟩,⟨Z2352,Z7634,Z2352,Z2352⟩,Z3321⟩,⟨⟨Z375,(R (R Z5352 u32 32) u96 96),Z375,Z375⟩,⟨Z1409,(R (R Z6887 u70 70) u88 88),Z1409,Z1409⟩,⟨(R u49 Z2546 49),Z7791,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3639⟩,⟨⟨(R u79 Z648 79),(R (R Z5603 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7020 u70 70) u118 118),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u113 Z2952 113),Z3885⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z6063 u70 70) u98 98),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2113,(R Z7355 u98 98),Z2113,Z2113⟩,Z3124,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨Z160,Z5177,Z160,Z160⟩,⟨Z1235,Z6767,Z1235,Z1235⟩,⟨Z2377,(R Z7665 u118 118),Z2377,Z2377⟩,Z3433⟩,⟨⟨(R u65 Z446 65),Z5402,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,(R Z6935 u70 70),Z1482,Z1482⟩,⟨(R u113 Z2635 113),(R Z7852 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3715⟩,⟨⟨Z709,(R (R (R Z5710 u32 32) u96 96) u100 100),Z709,Z709⟩,⟨(R u38 Z1873 38),(R Z7091 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2997,(R (R Z4272 u32 32) u96 96)⟩,⟨⟨Z970,Z6148,Z970,Z970⟩,⟨Z2154,(R Z7444 u98 98),Z2154,Z2154⟩,Z3177,Z4887⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5211 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1294,(R Z6808 u98 98),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7695 u98 98) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3467⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5458 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1520,(R (R Z6972 u70 70) u98 98),Z1520,Z1520⟩,(R u49 Z2706 49),Z3765⟩,⟨⟨(R u79 Z744 79),(R (R Z5738 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1936 38),(R Z7128 u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u63 Z3037 63),(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R u82 Z1012 82),(R Z6412 u98 98),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2211 u44 44),(R (R Z7523 u88 88) u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3227 u118 118),(R (R Z4956 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5013 u76 76) u100 100) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1080,Z6580,Z1080,Z1080⟩,⟨Z2330,(R Z7568 u98 98),Z2330,Z2330⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z334 79),Z5297,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,Z6852,Z1389,Z1389⟩,⟨(R u113 Z2528 113),(R (R Z7752 u98 98) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3572⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5538 u32 32) u90 90) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2902 120),Z3866⟩,⟨⟨(R u79 Z788 79),Z5960,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2041 38),(R (R Z7310 u88 88) u98 98),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3106,Z4768⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5127 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R Z6722 u70 70),Z1171,Z1171⟩,⟨Z2358,(R Z7644 u98 98),Z2358,Z2358⟩,Z3352⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5367 u32 32) u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6893 u70 70),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7799,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3656⟩,⟨⟨Z669,(R (R (R Z5653 u32 32) u96 96) u100 100),Z669,Z669⟩,⟨Z1822,(R (R Z7034 u70 70) u118 118),Z1822,Z1822⟩,(R u113 Z2958 113),(R (R (R Z4077 u32 32) u76 76) u96 96)⟩,⟨⟨Z935,(R Z6087 u70 70),Z935,Z935⟩,⟨Z2130,(R Z7397 u118 118),Z2130,Z2130⟩,(R u63 Z3128 63),(R (R (R Z4851 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨Z166,(R Z5194 u90 90),Z166,Z166⟩,⟨Z1273,(R Z6777 u118 118),Z1273,Z1273⟩,⟨Z2384,Z7674,Z2384,Z2384⟩,Z3439⟩,⟨⟨(R u65 Z452 65),Z5414,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R (R Z6947 u70 70) u88 88),Z1495,Z1495⟩,(R Z2668 u56 56),Z3722⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5715 u32 32) u96 96) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7096,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3008,Z4312⟩,⟨⟨Z978,Z6252,Z978,Z978⟩,⟨(R Z2159 u44 44),(R Z7459 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3199,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5236 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1301,(R Z6819 u98 98),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7710 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505⟩,⟨⟨Z512,(R (R Z5463 u32 32) u96 96),Z512,Z512⟩,⟨Z1546,(R Z6976 u70 70),Z1546,Z1546⟩,(R u113 Z2739 113),Z3793⟩,⟨⟨(R u79 Z748 79),(R (R Z5743 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1940 38),(R Z7133 u98 98),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3051 127),(R (R Z4540 u32 32) u96 96)⟩,⟨⟨Z1025,Z6472,Z1025,Z1025⟩,⟨(R u108 Z2218 108),(R (R Z7528 u88 88) u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3241 63),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23010 ok23010)
